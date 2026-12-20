"""Pytest suite (run with -W error) for Burde-Moens-Dekimpe (2017) Conjecture 4.9 (g=2)."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path

from scripts.verify_zero_float import (
    add_mod,
    br_mod,
    build_lyndon_basis,
    check_char2_bracket_cpa,
    check_coproduct_formula,
    check_f23_base_case,
    check_f26_gf5_exhaustive,
    check_jacobson_formula,
    check_theorem1_associative,
    sym_poly,
    witt_dim,
)

ROOT = Path(__file__).resolve().parent.parent


def test_zero_float_ast_audit() -> None:
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_calls = 0
    complex_calls = 0
    float_consts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_consts += 1
        elif isinstance(node, ast.Name) and node.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Name) and node.id == "complex":
            complex_calls += 1
    assert (float_consts, float_calls, complex_calls) == (0, 0, 0)


def test_theorem1_exact_associative() -> None:
    res = check_theorem1_associative()
    assert all(res["identities_k_1_to_7"].values())
    assert res["exact_QQ_nullities"]["m=3,k=4"]["nullity"] == 7
    assert res["exact_QQ_nullities"]["m=4,k=3"]["nullity"] == 7


def test_coproduct_and_jacobson() -> None:
    cop = check_coproduct_formula()
    assert all(v["ok"] for v in cop.values())
    jac = check_jacobson_formula()
    assert all(v["all_match"] for v in jac.values())


def test_f23_and_f26_gf5() -> None:
    f23 = check_f23_base_case()
    assert "2*a2" in f23["caseA_eqs"] or any("a2**2 - a2" in e for e in f23["caseA_eqs"])
    assert any("1 - 2*a" in e for e in f23["caseB_eqs"])
    f26 = check_f26_gf5_exhaustive()
    assert f26["dim_F26"] == 23
    assert f26["basis_r1"]["triples_checked"] == 23 ** 3
    assert f26["basis_r2"]["triples_checked"] == 23 ** 3
    assert f26["basis_r1"]["non_central"] is True
    assert f26["basis_r2"]["non_central"] is True


def test_char2_and_cert_replay() -> None:
    c2 = check_char2_bracket_cpa()
    assert c2["5"]["dim"] == 14
    cert_path = ROOT / "certs" / "verification_cert.json"
    if cert_path.exists():
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        canon = json.dumps(cert["payload"], sort_keys=True, separators=(",", ":")).encode("utf-8")
        assert hashlib.sha256(canon).hexdigest() == cert["payload_sha256"]


def test_witt_dims_match_bmd2017() -> None:
    cum = []
    s = 0
    for c in range(1, 11):
        s += witt_dim(c)
        cum.append(s)
    assert cum == [2, 3, 5, 8, 14, 23, 41, 71, 127, 226]
