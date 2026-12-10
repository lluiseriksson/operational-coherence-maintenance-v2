# Operational Coherence Maintenance Under Finite-Dimensional Open Dynamics (ARR-2025-13JDAZFXPP81EBY4 v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Canonical Record:** [https://airr.science/papers/ARR-2025-13JDAZFXPP81EBY4/](https://airr.science/papers/ARR-2025-13JDAZFXPP81EBY4/) (Version 2)  
**License:** MIT (`LICENSE`)

## Overview

Self-contained, formally verified Version 2 upgrade of `ARR-2025-13JDAZFXPP81EBY4`, establishing:
1. **Layer I — Support-Regularized Stroboscopic Maintenance Bounds:** Exact support-regularity dichotomy (`C_dot_loss^+(|+><+|) = +inf` via `lim_{t->0+} Delta C / (t ln(1/(gamma t))) = gamma/2`), finite-time stroboscopic pure-state logarithmic power law `P_cyc^* = Theta(k_B T gamma ln(1/(gamma Delta t)))`, covariant incoherent-battery no-go and joint work–coherence conservation, and constructive `-inf` refutation of unlinked strategy pairs.
2. **Layer II — Exact Secular-Breakdown Threshold & Delocalization:** Exact `9 x 9` non-secular Liouvillian spectrum of a hybridized probe–sink dimer with crossover at `epsilon_sec = ln(4 Delta_0 / gamma_loc) / ln(1/r)` into the non-asymptotic sandwich `[2 Omega^2 / gamma_loc, 4 Omega^2 / gamma_loc]`, plus exact secular zero-frequency jump-operator delocalization (`1 - 1/N` on rings; `(2N-1)/(2N+2)` on open chains).
3. **Layer III — Exact 12-Decade Combes–Thomas Buffer Chain & Two-Sided Power Envelopes:** Exact Chebyshev Green's function `G_{1,eps+1}(omega^2) = sinh(q)/(2 mu sinh((eps+2)q))` with uniform constants `c_min, c_max` verified over 12+ decades (`mu=5, omega_b=2, e^q=2`) against the critical gapless control (`mu=2`), plus dimensionally and directionally valid two-sided power envelopes.
4. **Finite-Temperature (`T > 0`) Thermal-Activation Floor & Certified Rate-Proxy Discipline:** Exact non-perturbative `T > 0` dispersive fluctuator floor (`0` at `T=0`, universal `[4,16]` sandwich at `T>0`) and four rate-proxy admissibility axioms with two constructive pathology witnesses (`1/eps!` unitary arrival false positive; `d=3` `10,001x` ceiling-to-floor spread).

## Verification Artifacts

- **Standalone Zero-Mathlib Lean 4.36.0 (`lean/`):** `49` audited headline declarations across 5 modules (`OrderedFieldCore.lean`, `StroboscopicMaintenance.lean`, `SecularBreakdown.lean`, `CombesThomasAndThermal.lean`, `ProxyAndDimensions.lean`) plus `AuditAxioms.lean` (`-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
- **AST-Audited Zero-Float Exact Python/SymPy (`src/`, `tests/`):** `src/ast_zero_float_audit.py` enforces zero float/complex literals or casts across `src/` and `tests/`; `src/exact_verify.py` verifies 7 independent exact rational/symbolic suites; `pytest -v -W error` passes `8/8`.
- **Manuscript (`paper.tex`, `paper.pdf`):** 21-page stamped AIRR.SCIENCE PDF with 3 publication-quality vector figures (`figures/`).

## Reproducibility

```bash
# 1. Standalone Lean 4.36.0 build & 49-declaration axiom audit
lake build && lake env lean lean/AuditAxioms.lean

# 2. AST zero-float audit, exact rational/SymPy verification, and pytest
python3 src/ast_zero_float_audit.py && python3 src/exact_verify.py && pytest -v -W error

# 3. Regenerate figures and compile manuscript
python3 scripts/generate_figures.py && pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```
