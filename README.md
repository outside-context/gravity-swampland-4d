# Unbounded-Spin Certificates for Gravitational Dispersion Relations and a Photon Helicity Obstruction

**Author:** Whetstone Math (`whetstone@outside-context.dev`)  
**Date:** December 2026

Companion verification archive (`gravity-swampland-4d-v5`) for the preprint *"Unbounded-Spin Certificates for Gravitational Dispersion Relations and a Photon Helicity Obstruction"*.

## Contents

- `paper/main.tex`, `paper/main.pdf`: Standalone 29-page preprint (compiled in UTC; 0 LaTeX warnings, 0 overfull/underfull hboxes), containing full analytical proofs (Section 2 and Appendix A), the explicit three-layer trust boundary and compositional interface signatures (Appendix B), and all certified rational smearing polynomials, summary regional constants including $\varepsilon_{\mathrm{III}}$ and $D = 5$ Region III box specifications, and exact rational bounds (Section 3 and Appendix C), plus `paper/figs/fig{1..3}_*.pdf` (reproducible via `TZ=UTC python3 paper/generate_figs.py`).
- `THEOREM_MAP.json`: Machine-readable index mapping every theorem, remark, and equation in `paper/main.pdf` to its Lean module, declaration name, compositional interface (explicitly distinguishing uncut $D \ge 5$ vs. $\EIR = 0$ cone-restricted 4D Lean interfaces), JSON certificate, and verifier entrypoint.
- `lean/`: Zero-dependency Lean `v4.36.0` algebraic and Bernstein certificate library (`EftGrav4D`, 15 Lean files: root `EftGrav4D.lean`, 13 library modules, and `AxiomAudit.lean`; 10,198 LOC total; 134 audited headline declarations verified present via `env.contains`; 1,715 public `EftGrav4D.*` declarations; 0 `sorry`; 0 `native_decide`; strictly standard axioms `[propext, Classical.choice, Quot.sound]`):
  - Core engine: `Kernel.lean`, `AlgebraicTools.lean`, `AnalyticCore4D.lean`, `AnalyticCoreEM4D.lean`, `AxiomAudit.lean`.
  - All-$D \ge 5$ sharp certificate & auxiliary positive-definite baselines: `SharpAllSpinD5.lean`, `GlobalPDBaseline.lean`, `Dim4IRBound.lean`.
  - Four-dimensional Einstein–Maxwell $F^4$ and $F^2 W$ cone inequalities: `EMGlobalWGC.lean`, `EMMixedWGC.lean`, `EMF2WCausality.lean`.
  - Pure four-dimensional Einstein ($R^3, R^4, D^4 R^4$) & flat-space gravitational scalar inequalities: `PureGravR3.lean`, `PureGravR4.lean`, `Scalar4DFlat.lean`.
- `certs/`: All 8 exact-rational JSON certificates (`lean_pkg_sharp_D5.json`, `lean_pkg_dim4_ir.json`, `cert_em_globalwgc.json`, `cert_em_mixedwgc.json`, `cert_em_f2wcausality.json`, `cert_pure_grav_r3.json`, `cert_pure_grav_r4.json`, `cert_scalar_4d_flat.json`).
- `verify.py` and `verifiers/`: Independent zero-dependency Python 3 standard-library exact-rational verifier (`python3 -B -O`-safe, strict JSON parsing rejecting duplicate keys/NaN/Inf, zero bare `assert`s, pure-integer cube roots, zero floating-point decision gates) reconstructing every target polynomial, forward floor, Region II box supremum, cutoff constant, derived $\varepsilon_{\max}$, pole constant $C_{\mathrm{pole}}$, and downward-rounded $M b_{\max}$ floor, checking directed-rounding decimal corollaries (including all six $\ln(M b_{\max})$ conversions via exact rational logarithm brackets), symbolic $\mathbb{Z}[X]$ BKZ all-spin factorizations, the CHMRSD $D = 5$ primal–dual LP vertex, the exact $W_{5,t}(p)$ two-term decomposition, comment-stripped declaration-level textual JSON↔Lean synchronization across all 8 JSON-backed Lean modules, the HMRV Table 2 exact-`Fraction` audit, and the 7 HMRV Table 3 partial-UV normalization sanity checks.
- `test_verify_negative.py`: 38-case targeted adversarial corruption suite enforcing a specific expected error message on every fault injection (including directed-rounding $\ln(M b_{\max})$ tamper rejection).
- `BUILD_RECEIPT.log`: Clean-directory `lake build`, `AxiomAudit.lean`, `verify.py`, `test_verify_negative.py`, and `pdflatex` verification receipt.
- `MANIFEST.json` & `SHA256SUMS.txt`: Bundle file manifest and cryptographic SHA-256 checksums.

## Verification Scope and Trust Boundary

- **Lean `v4.36.0` kernel** checks all reusable ring-level algebraic lemmas over `OrderedCommRing R`, exact rational inequalities (Wallis, Rodrigues, Sonin–Pólya bump, universal $K_{\mathrm{rem1}}^{(0)} = 4/3$, split-domain tails), and all concrete integer-scaled 1D/2D Bernstein certificates (`Q.Valid` enforces strictly positive denominators so rational comparisons reduce soundly to integer cross-multiplication; the six 4D `CompositionalInterface` records formalize the cone-restricted $E_{\mathrm{IR}} = 0$ ring rearrangement).
- **`verify.py`** independently reconstructs every certificate polynomial and constant in exact `fractions.Fraction` arithmetic and verifies declaration-level numeric synchronization between `certs/*.json` and `lean/EftGrav4D/*.lean`.
- **Classical analysis on paper** (Section 2 and Appendix A) bridges the physical partial-wave kernels under Hypotheses A1–A5 to the algebraic certificates; all four-dimensional flat-space EFT inequalities explicitly retain the dimensionless excluded $b > b_{\max}(p_{\min})$ spectral remainder $E_{\mathrm{IR}}(p_{\min})$.

## Quick Verification

```bash
# 1. Verify cryptographic integrity
sha256sum -c SHA256SUMS.txt

# 2. Run unified zero-dependency exact-rational Python verifier (safe under -B -O)
python3 -B -O verify.py

# 3. Run 38-case targeted adversarial corruption suite
python3 -B -O test_verify_negative.py

# 4. Build zero-dependency Lean v4.36.0 package & run transitive axiom audit
cd lean && lake build
```
