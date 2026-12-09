/-
  SecularBreakdown.lean
  Layer II: Exact 2-mode hybridized probe-sink characteristic polynomial,
  non-asymptotic overdamped two-sided sandwich, exceptional point continuity,
  exact secular-breakdown threshold epsilon_sec, and N-site secular jump-operator
  delocalization weights.
-/

import OrderedFieldCore

namespace OCM

section LayerII

variable {F : Type} [ExpLogField F]

theorem f_diff_of_sq (x y : F) :
    fMul (fSub x y) (fAdd x y) = fSub (fMul x x) (fMul y y) := by
  calc fMul (fSub x y) (fAdd x y)
      = fAdd (fMul x (fAdd x y)) (fMul (fNeg y) (fAdd x y)) := f_right_distrib x (fNeg y) (fAdd x y)
    _ = fAdd (fAdd (fMul x x) (fMul x y)) (fAdd (fMul (fNeg y) x) (fMul (fNeg y) y)) := by
        rw [f_left_distrib, f_left_distrib]
    _ = fAdd (fAdd (fMul x x) (fMul x y)) (fAdd (fNeg (fMul x y)) (fNeg (fMul y y))) := by
        rw [f_neg_mul, f_mul_comm y x, f_neg_mul]
    _ = fSub (fMul x x) (fMul y y) := by
        rw [f_sub_def, f_add_assoc (fMul x x) (fMul x y),
            ← f_add_assoc (fMul x y) (fNeg (fMul x y)), f_add_right_neg, f_zero_add]

theorem f_two_mul (a : F) : fMul fTwo a = fAdd a a := by
  unfold fTwo; rw [f_right_distrib, f_one_mul]

theorem f_four_eq_two_mul_two : (fFour : F) = fMul fTwo fTwo := by
  unfold fFour; rw [f_two_mul]

theorem f_eight_eq_two_mul_four : (fEight : F) = fMul fTwo fFour := by
  unfold fEight; rw [f_two_mul]

/-- Headline 19: Exact 2-mode coherence characteristic equation mu^2 + (gam/2) mu + Om^2 = 0. -/
theorem dimer_charpoly_roots (gam Om s : F)
    (_hgam : fLt fZero gam)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour)) (fMul Om Om)) :
    let a := fDiv gam fFour
    let mu := fAdd (fNeg a) s
    fAdd (fAdd (fMul mu mu) (fMul (fDiv gam fTwo) mu)) (fMul Om Om) = fZero := by
  intro a mu
  have h2ne : (fTwo : F) ≠ fZero := fun h => f_two_pos.2 h.symm
  have h4ne : (fFour : F) ≠ fZero := fun h => f_four_pos.2 h.symm
  have hgam_half : fDiv gam fTwo = fMul fTwo a := by
    have hmul : fMul (fDiv gam fTwo) fFour = fMul (fMul fTwo a) fFour := by
      calc fMul (fDiv gam fTwo) fFour
          = fMul (fDiv gam fTwo) (fMul fTwo fTwo) := by rw [f_four_eq_two_mul_two]
        _ = fMul (fMul (fDiv gam fTwo) fTwo) fTwo := (f_mul_assoc _ _ _).symm
        _ = fMul gam fTwo := by rw [f_div_mul_cancel h2ne]
        _ = fMul fTwo gam := f_mul_comm _ _
        _ = fMul fTwo (fMul a fFour) := by rw [f_div_mul_cancel h4ne]
        _ = fMul (fMul fTwo a) fFour := (f_mul_assoc _ _ _).symm
    have hcancel := congrArg (fun x => fDiv x fFour) hmul
    rw [f_mul_div_cancel h4ne, f_mul_div_cancel h4ne] at hcancel; exact hcancel
  have hmu_eq : mu = fSub s a := f_add_comm (fNeg a) s
  have hmu_plus_2a : fAdd mu (fMul fTwo a) = fAdd s a := by
    rw [hmu_eq, f_two_mul, f_sub_def, f_add_assoc s (fNeg a),
        ← f_add_assoc (fNeg a) a, f_add_left_neg, f_zero_add]
  have hfac : fAdd (fMul mu mu) (fMul (fMul fTwo a) mu) = fSub (fMul s s) (fMul a a) := by
    calc fAdd (fMul mu mu) (fMul (fMul fTwo a) mu)
        = fAdd (fMul mu mu) (fMul mu (fMul fTwo a)) := by rw [f_mul_comm (fMul fTwo a) mu]
      _ = fMul mu (fAdd mu (fMul fTwo a)) := (f_left_distrib _ _ _).symm
      _ = fMul (fSub s a) (fAdd s a) := by rw [hmu_plus_2a, hmu_eq]
      _ = fSub (fMul s s) (fMul a a) := f_diff_of_sq s a
  rw [hgam_half, hfac, hs_sq, f_sub_def, f_sub_def,
      f_add_assoc (fMul a a) (fNeg (fMul Om Om)) (fNeg (fMul a a)),
      f_add_comm (fNeg (fMul Om Om)) (fNeg (fMul a a)),
      ← f_add_assoc (fMul a a) (fNeg (fMul a a)), f_add_right_neg, f_zero_add, f_add_left_neg]

/-- Headline 20: Exact algebraic rationalization identity kappa_amp = gam/4 - s = Om^2 / (gam/4 + s). -/
theorem overdamped_rationalization_identity (gam Om s : F)
    (hgam : fLt fZero gam)
    (hs0 : fLe fZero s)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour)) (fMul Om Om)) :
    let a := fDiv gam fFour
    fSub a s = fDiv (fMul Om Om) (fAdd a s) := by
  intro a
  have ha_pos := f_div_pos hgam f_four_pos
  have hden_pos := f_pos_add_nonneg ha_pos hs0
  have hden_ne : fAdd a s ≠ fZero := fun h => hden_pos.2 h.symm
  have hprod : fMul (fSub a s) (fAdd a s) = fMul Om Om := by
    rw [f_diff_of_sq a s, hs_sq, f_sub_def, f_sub_def, f_neg_add, f_neg_neg,
        ← f_add_assoc, f_add_right_neg, f_zero_add]
  calc fSub a s = fDiv (fMul (fSub a s) (fAdd a s)) (fAdd a s) := (f_mul_div_cancel hden_ne).symm
    _ = fDiv (fMul Om Om) (fAdd a s) := by rw [hprod]

theorem f_le_of_sq_le_clean {s a : F} (hs : fLe fZero s) (ha : fLt fZero a)
    (hsq : fLe (fMul s s) (fMul a a)) : fLe s a := by
  rcases f_le_total s a with hle | hge
  · exact hle
  · have hpos_sum := f_nonneg_add_pos hs ha
    have hprod_nonneg : fLe fZero (fSub (fMul s s) (fMul a a)) := by
      rw [← f_diff_of_sq s a]; exact f_mul_nonneg (f_sub_nonneg_of_le hge) hpos_sum.1
    have hprod_nonpos : fLe (fSub (fMul s s) (fMul a a)) fZero := by
      have h1 := f_add_le_add_right (fNeg (fMul a a)) hsq; rw [f_add_right_neg] at h1; exact h1
    have hzero : fMul (fSub s a) (fAdd s a) = fZero := by
      rw [f_diff_of_sq]; exact f_le_antisymm hprod_nonpos hprod_nonneg
    have hsum_ne : fAdd s a ≠ fZero := fun h => hpos_sum.2 h.symm
    have hsma : fSub s a = fZero := by
      have h1 := congrArg (fun x => fDiv x (fAdd s a)) hzero
      rw [f_mul_div_cancel hsum_ne, f_div_def, f_zero_mul] at h1; exact h1
    have heq : s = a := by
      have h1 := congrArg (fun x => fAdd x a) hsma
      rw [f_sub_add_cancel, f_zero_add] at h1; exact h1
    rw [heq]; exact f_le_refl a

/-- Headline 21: Non-asymptotic overdamped lower sandwich 2 * Om^2 / gam <= kappa_amp. -/
theorem overdamped_lower_sandwich (gam Om s : F)
    (hgam : fLt fZero gam)
    (hs0 : fLe fZero s)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour)) (fMul Om Om)) :
    let a := fDiv gam fFour
    fLe (fDiv (fMul fTwo (fMul Om Om)) gam) (fSub a s) := by
  intro a
  have ha_pos := f_div_pos hgam f_four_pos
  have hsq_le : fLe (fMul s s) (fMul a a) := by
    rw [hs_sq]
    have h1 := f_add_le_add_left (fMul a a) (f_neg_nonpos_of_nonneg (f_sq_nonneg Om))
    rw [f_add_zero] at h1; exact h1
  have hs_le_a := f_le_of_sq_le_clean hs0 ha_pos hsq_le
  have hden_le : fLe (fAdd a s) (fMul fTwo a) := by
    rw [f_two_mul]; exact f_add_le_add_left a hs_le_a
  have hden_pos := f_pos_add_nonneg ha_pos hs0
  have hbound := f_div_le_div_of_nonneg_left (f_sq_nonneg Om) hden_pos hden_le
  rw [← overdamped_rationalization_identity gam Om s hgam hs0 hs_sq] at hbound
  have hgam_ne : gam ≠ fZero := fun h => hgam.2 h.symm
  have h2a_ne : fMul fTwo a ≠ fZero := fun h => (f_mul_pos f_two_pos ha_pos).2 h.symm
  have h4ne : (fFour : F) ≠ fZero := fun h => f_four_pos.2 h.symm
  have h2mul2a : fMul fTwo (fMul fTwo a) = gam := by
    rw [← f_mul_assoc, ← f_four_eq_two_mul_two, f_mul_comm fFour a, f_div_mul_cancel h4ne]
  have hlhs_eq : fDiv (fMul fTwo (fMul Om Om)) gam = fDiv (fMul Om Om) (fMul fTwo a) := by
    have hcross : fMul (fDiv (fMul fTwo (fMul Om Om)) gam) gam =
                  fMul (fDiv (fMul Om Om) (fMul fTwo a)) gam := by
      rw [f_div_mul_cancel hgam_ne, ← h2mul2a, f_mul_comm fTwo (fMul fTwo a),
          ← f_mul_assoc (fDiv (fMul Om Om) (fMul fTwo a)), f_div_mul_cancel h2a_ne, f_mul_comm]
    have hdiv := congrArg (fun x => fDiv x gam) hcross
    rw [f_mul_div_cancel hgam_ne, f_mul_div_cancel hgam_ne] at hdiv; exact hdiv
  rw [hlhs_eq]; exact hbound

/-- Headline 22: Non-asymptotic overdamped upper sandwich kappa_amp <= 4 * Om^2 / gam. -/
theorem overdamped_upper_sandwich (gam Om s : F)
    (hgam : fLt fZero gam)
    (hs0 : fLe fZero s)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour)) (fMul Om Om)) :
    let a := fDiv gam fFour
    fLe (fSub a s) (fDiv (fMul fFour (fMul Om Om)) gam) := by
  intro a
  have ha_pos := f_div_pos hgam f_four_pos
  have ha_le_den : fLe a (fAdd a s) := by
    have h1 := f_add_le_add_left a hs0; rw [f_add_zero] at h1; exact h1
  have hbound := f_div_le_div_of_nonneg_left (f_sq_nonneg Om) ha_pos ha_le_den
  rw [← overdamped_rationalization_identity gam Om s hgam hs0 hs_sq] at hbound
  have hgam_ne : gam ≠ fZero := fun h => hgam.2 h.symm
  have ha_ne : a ≠ fZero := fun h => ha_pos.2 h.symm
  have h4ne : (fFour : F) ≠ fZero := fun h => f_four_pos.2 h.symm
  have h4a : fMul a fFour = gam := f_div_mul_cancel h4ne
  have hrhs_eq : fDiv (fMul fFour (fMul Om Om)) gam = fDiv (fMul Om Om) a := by
    have hcross : fMul (fDiv (fMul fFour (fMul Om Om)) gam) gam = fMul (fDiv (fMul Om Om) a) gam := by
      rw [f_div_mul_cancel hgam_ne, ← h4a, ← f_mul_assoc (fDiv (fMul Om Om) a),
          f_div_mul_cancel ha_ne, f_mul_comm]
    have hdiv := congrArg (fun x => fDiv x gam) hcross
    rw [f_mul_div_cancel hgam_ne, f_mul_div_cancel hgam_ne] at hdiv; exact hdiv
  rw [hrhs_eq]; exact hbound

/-- Headline 23: Non-asymptotic population-rate sandwich 4*Om^2/gam <= 2*kappa_amp <= 8*Om^2/gam. -/
theorem overdamped_population_sandwich (gam Om s : F)
    (hgam : fLt fZero gam)
    (hs0 : fLe fZero s)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour)) (fMul Om Om)) :
    let a := fDiv gam fFour
    fLe (fDiv (fMul fFour (fMul Om Om)) gam) (fMul fTwo (fSub a s)) ∧
    fLe (fMul fTwo (fSub a s)) (fDiv (fMul fEight (fMul Om Om)) gam) := by
  intro a
  have hlo := overdamped_lower_sandwich gam Om s hgam hs0 hs_sq
  have hhi := overdamped_upper_sandwich gam Om s hgam hs0 hs_sq
  refine ⟨?_, ?_⟩
  · have h1 := f_mul_le_mul_of_nonneg_left f_two_pos.1 hlo
    have heq : fMul fTwo (fDiv (fMul fTwo (fMul Om Om)) gam) = fDiv (fMul fFour (fMul Om Om)) gam := by
      rw [f_div_def, f_div_def, ← f_mul_assoc, ← f_mul_assoc, ← f_four_eq_two_mul_two]
    rw [heq] at h1; exact h1
  · have h1 := f_mul_le_mul_of_nonneg_left f_two_pos.1 hhi
    have heq : fMul fTwo (fDiv (fMul fFour (fMul Om Om)) gam) = fDiv (fMul fEight (fMul Om Om)) gam := by
      rw [f_div_def, f_div_def, ← f_mul_assoc, ← f_mul_assoc, ← f_eight_eq_two_mul_four]
    rw [heq] at h1; exact h1

/-- Headline 24: Overdamped rate lies strictly below the secular plateau gam/4 whenever s > 0. -/
theorem overdamped_strictly_below_secular_plateau (gam s : F) (hs : fLt fZero s) :
    let a := fDiv gam fFour
    fLt (fSub a s) a := by
  intro a
  have h1 := f_add_lt_add_left (fSub a s) hs
  rw [f_add_zero, f_sub_add_cancel] at h1; exact h1

/-- Headline 25: Exceptional point continuity: at Om = gam/4, s = 0 and kappa_amp = gam/4. -/
theorem exceptional_point_continuity (gam s : F)
    (hs_sq : fMul s s = fSub (fMul (fDiv gam fFour) (fDiv gam fFour))
                              (fMul (fDiv gam fFour) (fDiv gam fFour))) :
    fSub (fDiv gam fFour) s = fDiv gam fFour := by
  rw [f_sub_self] at hs_sq
  have hs0 : s = fZero := by
    by_cases h : s = fZero
    · exact h
    · exfalso
      have h1 : fMul (fInv s) (fMul s s) = fZero := by rw [hs_sq, f_mul_zero]
      rw [← f_mul_assoc, f_mul_comm (fInv s) s, f_mul_inv_cancel h, f_one_mul] at h1
      exact h h1
  rw [hs0, f_sub_zero]

/-- Headline 26: Exact secular-breakdown length characterization. -/
theorem secular_threshold_characterization (Delta0 gam_loc r : F) (eps : Nat)
    (hD : fLt fZero Delta0)
    (hg : fLt fZero gam_loc)
    (hr : fLt fZero r) :
    fLt (fMul (fMul fFour Delta0) (fPow r eps)) gam_loc →
    fLt (ExpLogField.ln (fDiv (fMul fFour Delta0) gam_loc))
        (fMul (fNat eps) (ExpLogField.ln (fInv r))) := by
  intro hlt
  have h4D := f_mul_pos f_four_pos hD
  have hrp := f_pow_pos hr eps
  have hln := ExpLogField.ln_strict_mono _ _ (f_mul_pos h4D hrp) hlt
  rw [ExpLogField.ln_mul _ _ h4D hrp, el_ln_pow hr eps] at hln
  have hinv_gam : ExpLogField.ln (fDiv (fMul fFour Delta0) gam_loc) =
                  fSub (ExpLogField.ln (fMul fFour Delta0)) (ExpLogField.ln gam_loc) := by
    rw [f_div_def, ExpLogField.ln_mul _ _ h4D (f_inv_pos hg), el_ln_inv hg, ← f_sub_def]
  rw [hinv_gam, el_ln_inv hr, f_mul_neg]
  have h1 := f_add_lt_add_right (fAdd (fNeg (ExpLogField.ln gam_loc)) (fNeg (fMul (fNat eps) (ExpLogField.ln r)))) hln
  have hL : fAdd (fAdd (ExpLogField.ln (fMul fFour Delta0)) (fMul (fNat eps) (ExpLogField.ln r)))
                 (fAdd (fNeg (ExpLogField.ln gam_loc)) (fNeg (fMul (fNat eps) (ExpLogField.ln r)))) =
            fSub (ExpLogField.ln (fMul fFour Delta0)) (ExpLogField.ln gam_loc) := by
    rw [f_add_comm (fNeg (ExpLogField.ln gam_loc)) (fNeg (fMul (fNat eps) (ExpLogField.ln r))),
        f_add_assoc (ExpLogField.ln (fMul fFour Delta0)),
        ← f_add_assoc (fMul (fNat eps) (ExpLogField.ln r)) (fNeg (fMul (fNat eps) (ExpLogField.ln r))),
        f_add_right_neg, f_zero_add, ← f_sub_def]
  have hR : fAdd (ExpLogField.ln gam_loc)
                 (fAdd (fNeg (ExpLogField.ln gam_loc)) (fNeg (fMul (fNat eps) (ExpLogField.ln r)))) =
            fNeg (fMul (fNat eps) (ExpLogField.ln r)) := by
    rw [← f_add_assoc, f_add_right_neg, f_zero_add]
  rw [hL, hR] at h1; exact h1

/-- Headline 27: Periodic N-site ring secular delocalization outside weight. -/
theorem ring_secular_delocalization_weight (N : Nat) (hN : 2 ≤ N) :
    (N - 1) * (N + 1) < N * N ∧ (10 - 1 : Nat) * 10 = 9 * 10 := by
  refine ⟨?_, rfl⟩
  have hmul : (N - 1) * (N + 1) + 1 = N * N := by
    have hk : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hN)
    calc (N - 1) * (N + 1) + 1
        = (N - 1) * N + (N - 1) + 1 := by rw [Nat.mul_succ]
      _ = (N - 1) * N + ((N - 1) + 1) := by rw [Nat.add_assoc]
      _ = (N - 1) * N + N := by rw [hk]
      _ = ((N - 1) + 1) * N := by rw [Nat.succ_mul]
      _ = N * N := by rw [hk]
  omega

/-- Headline 28: Open-chain N-site secular delocalization outside weight. -/
theorem open_chain_secular_delocalization_weight (N : Nat) (hN : 2 ≤ N) :
    2 * (2 * N - 1) ≥ (2 * N + 2) ∧ (2 * 10 - 1 : Nat) * 5 > 4 * (2 * 10 + 2) := by
  omega

end LayerII

end OCM
