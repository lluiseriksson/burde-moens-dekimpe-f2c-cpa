"""Parse real certificate JSONs and real LaTeX cells in paper/main.tex for exact parity."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    tex = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
    cert = json.loads((ROOT / "certs/verification_cert.json").read_text(encoding="utf-8"))
    mp = json.loads((ROOT / "certs/mpmath_crosscheck.json").read_text(encoding="utf-8"))
    la = json.loads((ROOT / "certs/lean_audit.json").read_text(encoding="utf-8"))

    # 1. Payload SHA-256 matches verbatim
    canon = json.dumps(cert["payload"], sort_keys=True, separators=(",", ":")).encode("utf-8")
    assert hashlib.sha256(canon).hexdigest() == cert["payload_sha256"]
    assert cert["payload_sha256"] in tex, "payload_sha256 missing from main.tex"

    # 2. Lean audit metadata matches verbatim (source lines, theorem count, zero-axiom count, table rows)
    assert f"{la['source_lines']} lines" in tex, "Lean line count mismatch"
    assert f"{la['theorem_count']} theorems" in tex, "Lean theorem count mismatch"
    assert f"{la['zero_axiom_theorems']} theorems using no axioms" in tex, "Lean zero-axiom count mismatch"

    tbl_match = re.search(r"\\label\{tab:lean\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, re.S)
    assert tbl_match, "tab:lean not found"
    parsed_rows = {}
    for line in tbl_match.group(1).splitlines():
        line = line.strip()
        if not line or not line.endswith("\\"):
            continue
        cells = [c.strip() for c in line[:-2].split("&")]
        assert len(cells) == 2
        name = cells[0].replace(r"\texttt{", "").rstrip("}").replace(r"\_", "_")
        ax_raw = cells[1]
        if ax_raw == "(none)":
            axs = []
        else:
            axs = [a.replace(r"\texttt{", "").rstrip("}").strip() for a in ax_raw.split(",")]
        parsed_rows[f"ChainBracketSystem.{name}"] = axs

    expected_rows = {t["name"]: t["axioms"] for t in la["theorems"]}
    assert parsed_rows == expected_rows, f"Lean table mismatch:\n{parsed_rows}\nvs\n{expected_rows}"

    # 3. Exact numeric parity for Witt dims, F_{2,6} triple count, char2 triple counts, mpmath ratio
    witt = [cert["payload"]["free_lie_char0_and_char3"]["witt_dims_1_to_9"][str(i)] for i in range(1, 10)]
    assert ", ".join(str(x) for x in witt) in tex
    dims10 = ", ".join(str(x) for x in mp["first_10_dim_F2c"])
    assert f"[{dims10}]" in tex
    assert mp["z_30_50d"][:20] in tex
    assert "0.017966" in tex
    assert cert["payload"]["base_case_f23"]["caseB_derived_products"]["e1_e5"] == ["0", "0", "0", "0", "0"]
    assert cert["payload"]["base_case_f23"]["caseB_derived_products"]["e2_e5"] == ["0", "0", "0", "0", "0"]
    hc = cert["payload"]["higher_class_phase_checks"]["quotient_dim_counts"]
    dims_str = ",".join(str(hc[k]["dim"]) for k in ("p=5,r=1,c=6", "p=5,r=2,c=26", "p=7,r=1,c=8", "p=7,r=2,c=50", "p=11,r=1,c=12"))
    assert f"|S_{{p,r}}| = {dims_str}" in tex
    assert "12{,}167" in tex
    assert cert["payload"]["char2_bracket_cpa"]["2"]["non_central"] is False
    assert cert["payload"]["char2_bracket_cpa"]["3"]["non_central"] is True

    # 4. Coproduct pair counts
    cop = [cert["payload"]["lemma2_coproduct"][str(k)]["pairs_checked"] for k in range(2, 7)]
    assert ",".join(str(x) for x in cop) in tex

    # 5. No hardcoded commit SHAs (40-char hex) outside payload_sha256
    hex40 = set(re.findall(r"\b[0-9a-f]{40}\b", tex))
    assert not hex40, f"Unexpected 40-char hex string in main.tex: {hex40}"

    print(f"TEX_PARITY_OK | {len(parsed_rows)}/{len(expected_rows)} Lean rows | SHA={cert['payload_sha256'][:16]}...")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
