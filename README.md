# Centrality and Modular Phase Transition of CPA-Structures on $F_{2,c}(K)$

Unconditional resolution of the two-generated ($g = 2$) case of Burde, Moens, and Dekimpe's Conjecture 4.9 (*J. Algebra* 526 (2019), 12 to 29; arXiv:1711.01964) across all field characteristics:

- **Characteristic $0$ and $3$:** Every CPA-structure on $F_{2,c}(K)$ is central for all $c \ge 3$ (and satisfies $\mathfrak{g} \cdot [\mathfrak{g}, \mathfrak{g}] = 0$).
- **Characteristic $p \ge 5$:** Every CPA-structure on $F_{2,c}(K)$ is central for all $3 \le c \le p$. At $c = p + 1$, the bound is sharp: the quotient of all CPA-structures on $F_{2,p+1}(K)$ modulo the central ones has exact dimension $p - 3$, spanned explicitly by $x_1 \cdot x_1 = -P_{p-r,r}$, $x_1 \cdot x_2 = P_{p-r-1,r+1}$, $x_2 \cdot x_2 = -P_{p-r-2,r+2}$ ($1 \le r \le p - 3$).
- **Characteristic $2$:** For every $c \ge 3$, $x \cdot y = [x, y]$ is a non-central CPA-structure on $F_{2,c}(K)$.

## Verification Layers

1. **Zero-float exact verification:** `scripts/verify_zero_float.py` -> `certs/verification_cert.json` (AST `(0, 0, 0)`).
2. **High-precision numerical cross-check (50 digits):** `scripts/mpmath_crosscheck.py` -> `certs/mpmath_crosscheck.json`.
3. **Unit tests:** `PYTHONPATH=. pytest -v -W error tests/test_cpa_f2c.py`.
4. **Pure-`Init` Lean 4.36.0 formalization:** `lean/ChainBracketSystem.lean` (505 lines, 18 theorems, `warningAsError = true`, `leanchecker --fresh` OK) -> `certs/lean_audit.json`.
5. **TeX-to-certificate parity & SHA-256 manifest:** `scripts/check_tex_parity.py` and `sha256sum -c SHA256SUMS`.

## Author & License

Lluis Eriksson (`editor@airr.science`), AIRR Science. Released under the MIT License.
AI Disclosure: drafted and verified with assistance from Google Antigravity (`gemini-helium-high`).
