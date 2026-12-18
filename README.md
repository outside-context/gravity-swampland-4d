# Unbounded-Spin Certificates for Gravitational Dispersion Relations and a Photon Helicity Obstruction

**Paper:** [paper/main.pdf](paper/main.pdf) (30 pp.) · **Verifiers:** Exact-Rational Python 3 + Zero-Dep Lean `v4.36.0` (134 audited decls, `0 sorry`) · **License:** MIT

This archive establishes an uncut, remainder-free all-spin gravitational scalar positivity bound for every dimension $`D \ge 5`$, proves an exact $`B = 0`$ high-spin helicity obstruction for Einstein–Maxwell photon functionals (auditing HMRV Table 2), and provides exact-rational cone-certified 4D flat-space dispersion identities. All finite algebraic and Bernstein certificates are independently verified in exact `fractions.Fraction` arithmetic and a zero-dependency Lean `v4.36.0` package.

> **Scope Note on Archive Name (`gravity-swampland-4d-v6`):** The cleanest remainder-free theorem in this paper is the uncut all-$`D \ge 5`$ scalar bound (Theorem 3.1), whereas the 4D flat-space results (Theorems 4.4 and 5.1) are cone-certified dispersion identities retaining an explicit uncontrolled excluded-tail remainder $`E_{\mathrm{IR}}(p_{\min})`$.

![All-D>=5 uncut Region II closure and Pure 4D Einstein cone region](assets/overview.png)
**Figure 1** ([paper/main.pdf](paper/main.pdf)): (a) All-$`D \ge 5`$ uncut Region II closure via exact degree-15 rational smearing ($`g_2 M^2 / (8\pi G_N) > -31.3296`$, 900 boxes strictly below threshold $`b_0 = 27`$); (b) certified pure 4D Einstein $`(R^3, R^4)`$ cone region on the $`E_{\mathrm{IR}} = 0`$ slice.

## Main Results

| Result | Summary | Reference |
|---|---|---|
| **All-$`D \ge 5`$ uncut scalar bound** | Without spin cutoff, IR cutoff, or excluded-tail remainder, an explicit degree-15 rational smearing proves $`g_2 M^2 / (8\pi G_N) > -31.3296`$ for all $`D \ge 5`$, all even spins $`J \in 2\mathbb{N}`$, and all $`m \ge M`$ (under tree-level Hypotheses A1–A4; $`1.75\times`$ CHMRSD's finite-LP $`-17.89`$). | Thm. 3.1 |
| **Einstein–Maxwell $`B = 0`$ obstruction** | Any compactly supported two-kernel photon functional nonnegative across all spins in both helicity channels must satisfy $`B_1(t) \ge 0 \ge B_2(t)`$ on $`(0,1)`$, forcing $`B = \int_0^r \tilde{\phi}_0(p)p^4\,dp = 0`$ and $`\int_0^r \tilde{\phi}_0(p)p^6\,dp \ge 0`$. | Thm. 4.1, Cor. 4.2 |
| **HMRV Table 2 audit** | All five printed witnesses in HMRV Table 2 have $`\lvert B \rvert \in [2.29\times 10^{-6}, 1.36\times 10^{-4}]`$ ($`11\times`$–$`690\times`$ above 4-decimal rounding), turning negative on $`\ell \le 40`$ under the printed sign or outside $`B_{\max} = 40`$ under the flipped sign (without invalidating HMRV's separate higher-order exclusion plots). | §4.2 |
| **4D cone-certified dispersion identities** | Certifies positivity for 4D Einstein–Maxwell ($`F^4, F^2 W`$), pure 4D Einstein ($`R^3, R^4, D^4 R^4`$), and flat-space scalar scattering on mass–spin cones $`b = (2J+1)/m \le b_{\max}(p_{\min})`$ for $`\ln(M/p_{\min}) \gtrsim 6.6\text{--}10.8`$, retaining $`E_{\mathrm{IR}}(p_{\min})`$ explicitly. | Thms. 4.4, 5.1, Rem. 5.3 |

The universal all-$`D \ge 5`$ uncut gravitational scalar bound and exact Einstein–Maxwell obstruction read:

```math
\frac{g_2 M^2}{8\pi G_N} > -31.3296 \quad (\forall\, D \ge 5,\; J \in 2\mathbb{N},\; m \ge M), \qquad B = \int_0^r \tilde{\phi}_0(p)\,p^4\,dp = 0.
```

See [THEOREM_MAP.json](THEOREM_MAP.json) for the full theorem-to-certificate index and Appendix B of [paper/main.pdf](paper/main.pdf) for compositional interfaces.

## Quick Start / Reproduce

Requires Python 3 (standard library only; zero third-party packages) and `elan` / Lean `v4.36.0` (zero external Lean dependencies).

```bash
# 1. Verify bundle checksums
sha256sum -c SHA256SUMS.txt

# 2. Run zero-dependency exact-rational verifier & 38-case adversarial corruption suite
python3 -B -O verify.py
python3 -B -O test_verify_negative.py

# 3. Build zero-dependency Lean v4.36.0 algebraic certificate package & axiom audit
cd lean && lake build
```

Expected outcome (recorded in [BUILD_RECEIPT.log](BUILD_RECEIPT.log)): `verify.py` certifies all 8 exact-rational JSON certificates and JSON-to-Lean literal sync; `test_verify_negative.py` rejects `38/38` corruption attacks; `lake build` passes the compile-time axiom gate on 134 designated declarations (`1,715` public declarations) with `0 sorry` and `0 native_decide`.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figs/fig{1..3}_*.pdf` — 30-page manuscript, 3 vector PDF figures, and `paper/generate_figs.py`.
- `assets/overview.png` — Preview rendering of Figure 1 (`paper/figs/fig1_d5_and_einstein4d.pdf`).
- `lean/` — Zero-dependency Lean `v4.36.0` package `EftGrav4D` (15 `.lean` files, 10,198 LOC, `AxiomAudit.lean`).
- `certs/` — All 8 exact-rational JSON certificates (all-$`D \ge 5`$, 4D Einstein–Maxwell, pure 4D Einstein, 4D flat scalar).
- `verify.py`, `verifiers/`, `test_verify_negative.py` — Pure-stdlib exact-rational verifier (`-B -O`-safe) and 38-case corruption suite.
- `THEOREM_MAP.json`, `BUILD_RECEIPT.log`, `MANIFEST.json`, `SHA256SUMS.txt` — Theorem map, build receipt, inventory, and checksums.

## Verification Scope & Trust Boundary

- **Lean `v4.36.0` kernel (`EftGrav4D`, algebraic checker):** Checks `OrderedCommRing R` lemmas, exact rational bounds (Wallis, Rodrigues, Sonin–Pólya, $`K_{\mathrm{rem1}}^{(0)} = 4/3`$), integer-scaled 1D/2D Bernstein certificates, and cleared-denominator rearrangements conditional on `CompositionalInterface` records (in 4D, the cone-restricted $`E_{\mathrm{IR}} = 0`$ step). **Lean does not formalize real analysis, orthogonal-polynomial asymptotics, or physical dispersion relations.**
- **Exact-rational Python verifier (`verify.py`, `verifiers/`):** Independently reconstructs every polynomial, box supremum, cutoff constant, HMRV Table 2 audit, and declaration-level `certs/*.json` ↔ `lean/EftGrav4D/*.lean` numeric synchronization in exact `fractions.Fraction` arithmetic.
- **Classical analysis on paper (Section 2 & Appendix A):** Connects physical partial-wave kernels under Hypotheses A1–A5 to the finite algebraic certificates, with all 4D identities retaining $`E_{\mathrm{IR}}(p_{\min})`$ explicitly. See [THEOREM_MAP.json](THEOREM_MAP.json).

## Citation & Provenance

```bibtex
@misc{whetstone2026gravityswampland,
  author = {Whetstone Math},
  title  = {Unbounded-Spin Certificates for Gravitational Dispersion Relations and a Photon Helicity Obstruction},
  year   = {2026},
  month  = dec,
  note   = {Companion archive gravity-swampland-4d-v6; contact: whetstone@outside-context.dev}
}
```

**Authorship and AI Assistance:** Analytical derivations, exact-rational certificate search, Lean/Python verification code, and manuscript text were produced primarily by AI systems under human problem direction and oversight. Every mathematical claim in this archive stands solely on the explicit proofs in [paper/main.pdf](paper/main.pdf), the independent exact-rational verifier `verify.py`, and the machine-checked Lean algebraic certificates.

Released under the MIT License.
