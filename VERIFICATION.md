# Verification Report — ARR-2025-13JDAZFXPP81EBY4 (Version 2)

- **Lean 4.36.0 (Zero-Mathlib):** `lake build` with `-DwarningAsError=true` succeeded with `0` warnings and `0` errors across all 6 targets (`OrderedFieldCore`, `StroboscopicMaintenance`, `SecularBreakdown`, `CombesThomasAndThermal`, `ProxyAndDimensions`, `AuditAxioms`).
- **Axiom Audit (`lean/AuditAxioms.lean`):** All `48` headline declarations depend strictly on standard kernel axioms within `[propext, Classical.choice, Quot.sound]` (`42/48` depend on zero axioms; `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
- **Zero-Float AST Audit (`src/ast_zero_float_audit.py`):** `3` Python files audited across `src/` and `tests/` with `0` violations.
- **Exact Symbolic/Rational Suite (`src/exact_verify.py` & `pytest -v -W error`):** `7/7` suites passed; `8/8` pytest cases passed with `-W error`.
- **Presentation & Citation Hygiene:** Stamped `paper.pdf` passed `check_pdf_presentation.py` (`ARR-2025-13JDAZFXPP81EBY4`) with `0` errors, `0` LaTeX warnings, and `0` legacy archive references.
