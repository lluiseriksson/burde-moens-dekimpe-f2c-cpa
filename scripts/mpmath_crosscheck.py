"""High-precision numerical cross-check (50 decimal digits, mpmath) of the
dimension sequence and asymptotic central ratio z(F_{2,c}) = I_c / sum_{m=1}^c I_m,
and the Jacobson / binomial cross-checks. NOTE: Numerical cross-check only;
exact algebraic proofs are analytic and verified in verify_zero_float.py and Lean 4.
"""
from __future__ import annotations

import json
from math import comb
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 50


def witt_dim(k: int) -> int:
    s = 0
    for d in range(1, k + 1):
        if k % d == 0:
            s += int(sp.mobius(d)) * (1 << (k // d))
    return s // k


def main() -> int:
    rows = []
    cum = 0
    for c in range(1, 31):
        ic = witt_dim(c)
        cum += ic
        z_exact = mp.mpf(ic) / mp.mpf(cum)
        if c >= 3:
            assert z_exact > mp.mpf(1) / mp.mpf(3)
        rows.append({
            "c": c,
            "I_c": ic,
            "dim_F2c": cum,
            "z_c_50d": mp.nstr(z_exact, 50),
            "gt_one_third": bool(z_exact > mp.mpf(1) / mp.mpf(3)),
        })

    # Cross-check exact sum of binomial coefficients in coproduct formula: sum_{d=0}^k C(k,d) = 2^k
    coprod_sums = {}
    for k in range(2, 16):
        s = sum(mp.mpf(comb(k, d)) for d in range(k + 1))
        target = mp.power(2, k)
        err = abs(s - target)
        assert err == 0
        coprod_sums[str(k)] = mp.nstr(err, 10)

    out = {
        "dps": 50,
        "z_limit_target": "0.5",
        "z_30_50d": rows[-1]["z_c_50d"],
        "z_30_minus_half": mp.nstr(abs(mp.mpf(rows[-1]["z_c_50d"]) - mp.mpf("0.5")), 15),
        "first_10_dim_F2c": [r["dim_F2c"] for r in rows[:10]],
        "coproduct_binomial_sum_err": coprod_sums,
    }
    Path("certs/mpmath_crosscheck.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"MPMATH_CROSSCHECK_OK | dps=50 | z(F_2,30)={rows[-1]['z_c_50d'][:20]}... | err_to_half={out['z_30_minus_half']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
