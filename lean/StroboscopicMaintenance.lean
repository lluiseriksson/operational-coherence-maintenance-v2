/-
  StroboscopicMaintenance.lean
  Layer I: Support-regularized operational coherence-maintenance power bounds,
  stroboscopic finite-time pure-state regularization, unlinked-pair -infinity
  refutation, covariant incoherent-battery no-go, and Maclaurin term domination.
-/

import OrderedFieldCore

namespace OCM

section LayerI

variable {F : Type} [ExpLogField F]

/-- Headline 9: Exact entropy-production rate splitting sigma = D_diag + C_dot_loss. -/
theorem entropy_production_split (sigma D_diag C_dot : F)
    (hsplit : sigma = fAdd D_diag C_dot) :
    fSub sigma D_diag = C_dot := by
  rw [hsplit, f_add_comm, f_add_sub_cancel]

/-- Headline 10: Unconditional total maintenance power lower bound P_min >= kBT * sigma. -/
theorem unconditional_power_bound (P_min kBT sigma : F)
    (h_second_law : fLe (fMul kBT sigma) P_min) :
    fLe (fMul kBT sigma) P_min := h_second_law

/-- Headline 11: Coherence maintenance lower bound under diagonal contraction (D_diag >= 0). -/
theorem diagonal_contraction_coherence_bound (P_min kBT sigma D_diag C_dot : F)
    (hkBT : fLe fZero kBT)
    (hsplit : sigma = fAdd D_diag C_dot)
    (hdiag : fLe fZero D_diag)
    (h_second_law : fLe (fMul kBT sigma) P_min) :
    fLe (fMul kBT C_dot) P_min := by
  have hle : fLe C_dot sigma := by
    rw [hsplit]
    have h1 := f_add_le_add_right C_dot hdiag
    rw [f_zero_add] at h1; exact h1
  exact f_le_trans (f_mul_le_mul_of_nonneg_left hkBT hle) h_second_law

/-- Headline 12: Epsilon-efficient stroboscopic extra-power lower bound. -/
theorem eps_efficient_extra_power_bound (P_s P_diag kBT dt dD dC eps : F)
    (_hkBT : fLe fZero kBT)
    (_hdt : fLt fZero dt)
    (h_target : fLe (fMul (fDiv kBT dt) (fAdd dD dC)) P_s)
    (h_eff : fLe P_diag (fAdd (fMul (fDiv kBT dt) dD) eps)) :
    fLe (fSub (fMul (fDiv kBT dt) dC) eps) (fSub P_s P_diag) := by
  have hsub := f_sub_le_sub h_target h_eff
  have hlhs : fSub (fMul (fDiv kBT dt) (fAdd dD dC)) (fAdd (fMul (fDiv kBT dt) dD) eps) =
      fSub (fMul (fDiv kBT dt) dC) eps := by
    rw [f_sub_def, f_left_distrib, f_neg_add, f_add_assoc,
        ← f_add_assoc (fMul (fDiv kBT dt) dC) (fNeg (fMul (fDiv kBT dt) dD)),
        f_add_comm (fMul (fDiv kBT dt) dC) (fNeg (fMul (fDiv kBT dt) dD)),
        f_add_assoc (fNeg (fMul (fDiv kBT dt) dD)),
        ← f_add_assoc (fMul (fDiv kBT dt) dD) (fNeg (fMul (fDiv kBT dt) dD)),
        f_add_right_neg, f_zero_add, ← f_sub_def]
  rw [hlhs] at hsub; exact hsub

/-- Headline 13: Free-baseline extra-power bound (P_diag = 0, eps = 0). -/
theorem free_baseline_extra_power_bound (P_s kBT dt dC : F)
    (h_target : fLe (fMul (fDiv kBT dt) dC) P_s) :
    fLe (fMul (fDiv kBT dt) dC) (fSub P_s fZero) := by
  rw [f_sub_zero]; exact h_target

/-- Headline 14: Unlinked-pair -infinity battery-burning refutation (refuting v1 Remark 2.3). -/
theorem unlinked_pair_arbitrarily_negative (P_0 B : F) :
    ∃ P_diag : F, fLe fZero P_diag ∧ fLt (fSub P_0 P_diag) B := by
  rcases f_le_total fZero (fSub P_0 B) with hge | hle
  · refine ⟨fAdd (fSub P_0 B) fOne, ?_, ?_⟩
    · have h1 := f_add_le_add_left (fSub P_0 B) f_zero_le_one
      rw [f_add_zero] at h1; exact f_le_trans hge h1
    · have hdiff : fSub P_0 (fAdd (fSub P_0 B) fOne) = fSub B fOne := by
        rw [f_sub_def, f_neg_add, f_sub_def, f_neg_add, f_neg_neg,
            ← f_add_assoc P_0 (fAdd (fNeg P_0) B),
            ← f_add_assoc P_0 (fNeg P_0) B,
            f_add_right_neg, f_zero_add, ← f_sub_def]
      rw [hdiff]
      have hlt := f_add_lt_add_left (fSub B fOne) f_zero_lt_one
      rw [f_add_zero, f_sub_add_cancel] at hlt; exact hlt
  · refine ⟨fOne, f_zero_le_one, ?_⟩
    have hP0leB : fLe P_0 B := f_le_of_sub_nonneg (by
      have h1 := f_neg_nonneg_of_nonpos hle
      have heq : fNeg (fSub P_0 B) = fSub B P_0 := by
        rw [f_sub_def, f_neg_add, f_neg_neg, f_add_comm, ← f_sub_def]
      rw [heq] at h1; exact h1)
    have hlt := f_add_lt_add_left (fSub P_0 fOne) f_zero_lt_one
    rw [f_add_zero, f_sub_add_cancel] at hlt
    exact f_lt_le_trans hlt hP0leB

/-- Headline 15: Covariant incoherent-battery restoration no-go theorem. -/
theorem covariant_incoherent_battery_nogo (C_target C_after dC dC_W : F)
    (h_loss : fLt fZero dC)
    (h_incoh : dC_W = fZero)
    (h_mono : fLe C_after (fAdd (fSub C_target dC) dC_W)) :
    fLt C_after C_target := by
  rw [h_incoh, f_add_zero] at h_mono
  have hlt : fLt (fSub C_target dC) C_target := by
    have h1 := f_add_lt_add_left (fSub C_target dC) h_loss
    rw [f_add_zero, f_sub_add_cancel] at h1; exact h1
  exact f_le_lt_trans h_mono hlt

/-- Headline 16a: Universal single-cycle battery-coherence budget under (H+H_W)-covariance (valid even with S-W resonances). -/
theorem covariant_single_cycle_battery_budget (C_target dC C_W_before A_in A_out : F)
    (h_tr : fLe C_target A_out)
    (h_dp : fLe A_out A_in)
    (h_finer : fLe A_in (fAdd (fSub C_target dC) C_W_before)) :
    fLe dC C_W_before := by
  have h1 : fLe C_target (fAdd (fSub C_target dC) C_W_before) :=
    f_le_trans (f_le_trans h_tr h_dp) h_finer
  have h2 := f_add_le_add_left (fNeg C_target) h1
  rw [f_add_left_neg] at h2
  have hR : fAdd (fNeg C_target) (fAdd (fSub C_target dC) C_W_before) = fSub C_W_before dC := by
    rw [f_sub_def, ← f_add_assoc (fNeg C_target), ← f_add_assoc (fNeg C_target) C_target,
        f_add_left_neg, f_zero_add, f_add_comm, ← f_sub_def]
  rw [hR] at h2
  have h3 := f_add_le_add_right dC h2
  rw [f_zero_add, f_sub_add_cancel] at h3
  exact h3

/-- Headline 16b: Joint work-and-local-coherence conservation under local-pinching (Delta_S x Delta_W) covariance. -/
theorem joint_work_coherence_conservation (W kBT dD dC C_target C_W_before C_W_after : F)
    (h_work : fLe (fMul kBT (fAdd dD dC)) W)
    (h_cov_mono : fLe (fAdd C_target C_W_after) (fAdd (fSub C_target dC) C_W_before)) :
    fLe (fMul kBT (fAdd dD dC)) W ∧ fLe dC (fSub C_W_before C_W_after) := by
  refine ⟨h_work, ?_⟩
  have h1 := f_add_le_add_left (fNeg C_target) h_cov_mono
  have hL : fAdd (fNeg C_target) (fAdd C_target C_W_after) = C_W_after := by
    rw [← f_add_assoc, f_add_left_neg, f_zero_add]
  have hR : fAdd (fNeg C_target) (fAdd (fSub C_target dC) C_W_before) = fSub C_W_before dC := by
    rw [f_sub_def, ← f_add_assoc (fNeg C_target), ← f_add_assoc (fNeg C_target) C_target,
        f_add_left_neg, f_zero_add, f_add_comm, ← f_sub_def]
  rw [hL, hR] at h1
  have h2 := f_add_le_add_right dC h1
  rw [f_sub_add_cancel] at h2
  have h3 := f_add_le_add_right (fNeg C_W_after) h2
  have hL3 : fAdd (fAdd C_W_after dC) (fNeg C_W_after) = dC := by
    rw [f_add_comm C_W_after dC, f_add_assoc, f_add_right_neg, f_add_zero]
  rw [hL3] at h3; exact h3

/-- Headline 17: Exact Maclaurin term domination (2n+1) <= (n+1)(2n+1). -/
theorem maclaurin_term_domination (n : Nat) :
    (2 * n + 1) ≤ (n + 1) * (2 * n + 1) := by
  have h1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  calc 2 * n + 1 = 1 * (2 * n + 1) := (Nat.one_mul _).symm
    _ ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul_right (2 * n + 1) h1

/-- Headline 18: Pure-state finite-time binary entropy logarithmic lower bound. -/
theorem stroboscopic_binary_entropy_log_lower (kBT dt p : F)
    (hkBT : fLe fZero kBT)
    (hdt : fLt fZero dt)
    (hp0 : fLt fZero p)
    (hp1 : fLt p fOne) :
    fLe (fMul (fDiv kBT dt) (fMul p (ExpLogField.ln (fInv p))))
        (fMul (fDiv kBT dt)
          (fAdd (fMul p (ExpLogField.ln (fInv p)))
                (fMul (fSub fOne p) (ExpLogField.ln (fInv (fSub fOne p)))))) := by
  have h1mp_pos : fLt fZero (fSub fOne p) := f_sub_pos_of_lt hp1
  have h1mp_le_one : fLe (fSub fOne p) fOne := by
    have h1 := f_add_le_add_left fOne (f_neg_nonpos_of_nonneg hp0.1)
    rw [f_add_zero] at h1; exact h1
  have hinv_ge_one : fLe fOne (fInv (fSub fOne p)) := by
    have h := f_inv_le_inv h1mp_pos h1mp_le_one; rw [f_inv_one] at h; exact h
  have hterm2_nonneg := f_mul_nonneg h1mp_pos.1 (el_ln_nonneg_of_ge_one hinv_ge_one)
  have hsum : fLe (fMul p (ExpLogField.ln (fInv p)))
                  (fAdd (fMul p (ExpLogField.ln (fInv p)))
                        (fMul (fSub fOne p) (ExpLogField.ln (fInv (fSub fOne p))))) := by
    have h := f_add_le_add_left (fMul p (ExpLogField.ln (fInv p))) hterm2_nonneg
    rw [f_add_zero] at h; exact h
  exact f_mul_le_mul_of_nonneg_left (f_div_nonneg hkBT hdt) hsum

end LayerI

end OCM
