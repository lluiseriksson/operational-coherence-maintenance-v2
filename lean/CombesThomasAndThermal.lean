/-
  CombesThomasAndThermal.lean
  Layer III: Exact frequency-resolved Combes-Thomas dispersion classification,
  non-tautological finite-chain Green's function prefactor bounds, Schur-complement
  two-sided exponential rate envelope, and exact non-perturbative T > 0 thermal
  fluctuator dephasing floor (contrasted with exact zero at T = 0).
-/

import OrderedFieldCore
import SecularBreakdown

namespace OCM

section LayerIII

variable {F : Type} [ExpLogField F]

theorem f_mu_sub_two_sq (mu : F) :
    fMul (fSub mu fTwo) (fSub mu fTwo) =
    fAdd (fSub (fMul mu mu) (fMul fFour mu)) fFour := by
  calc fMul (fSub mu fTwo) (fSub mu fTwo)
      = fAdd (fMul mu (fSub mu fTwo)) (fMul (fNeg fTwo) (fSub mu fTwo)) := f_right_distrib _ _ _
    _ = fAdd (fAdd (fMul mu mu) (fNeg (fMul mu fTwo)))
             (fAdd (fNeg (fMul fTwo mu)) (fMul fTwo fTwo)) := by
        rw [f_sub_def, f_left_distrib, f_left_distrib,
            f_mul_neg, f_neg_mul, f_neg_mul, f_mul_neg, f_neg_neg]
    _ = fAdd (fSub (fMul mu mu) (fMul fFour mu)) fFour := by
        rw [← f_four_eq_two_mul_two, f_mul_comm mu fTwo]
        have h4mu : fMul fFour mu = fAdd (fMul fTwo mu) (fMul fTwo mu) := by
          unfold fFour; exact f_right_distrib fTwo fTwo mu
        rw [h4mu, f_sub_def, f_neg_add, f_add_assoc (fMul mu mu),
            ← f_add_assoc (fNeg (fMul fTwo mu)) (fNeg (fMul fTwo mu)),
            ← f_add_assoc (fMul mu mu)]

theorem f_mu_add_two_sq (mu : F) :
    fMul (fAdd mu fTwo) (fAdd mu fTwo) =
    fAdd (fAdd (fMul mu mu) (fMul fFour mu)) fFour := by
  calc fMul (fAdd mu fTwo) (fAdd mu fTwo)
      = fAdd (fMul mu (fAdd mu fTwo)) (fMul fTwo (fAdd mu fTwo)) := f_right_distrib _ _ _
    _ = fAdd (fAdd (fMul mu mu) (fMul mu fTwo)) (fAdd (fMul fTwo mu) (fMul fTwo fTwo)) := by
        rw [f_left_distrib, f_left_distrib]
    _ = fAdd (fAdd (fMul mu mu) (fMul fFour mu)) fFour := by
        rw [← f_four_eq_two_mul_two, f_mul_comm mu fTwo]
        have h4mu : fMul fFour mu = fAdd (fMul fTwo mu) (fMul fTwo mu) := by
          unfold fFour; exact f_right_distrib fTwo fTwo mu
        rw [h4mu, f_add_assoc (fMul mu mu),
            ← f_add_assoc (fMul fTwo mu) (fMul fTwo mu),
            ← f_add_assoc (fMul mu mu)]

/-- Headline 29: Sub-gap dispersion positivity: wb^2 < (mu - 2)^2 implies cosh q > 1. -/
theorem dispersion_subgap_cosh_gt_one (mu wb : F)
    (hmu : fLt fZero mu)
    (hsub : fLt (fMul wb wb) (fMul (fSub mu fTwo) (fSub mu fTwo))) :
    fLt fOne (fDiv (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) (fMul fFour mu)) := by
  have h4mu := f_mul_pos f_four_pos hmu
  have h4mu_ne : fMul fFour mu ≠ fZero := fun h => h4mu.2 h.symm
  rw [f_mu_sub_two_sq] at hsub
  have hnum : fLt (fMul fFour mu) (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) := by
    have h1 := f_add_lt_add_right (fSub (fMul fFour mu) (fMul wb wb)) hsub
    have hL : fAdd (fMul wb wb) (fSub (fMul fFour mu) (fMul wb wb)) = fMul fFour mu := by
      rw [f_sub_def, f_add_comm (fMul fFour mu) (fNeg (fMul wb wb)),
          ← f_add_assoc, f_add_right_neg, f_zero_add]
    have hR : fAdd (fAdd (fSub (fMul mu mu) (fMul fFour mu)) fFour)
                   (fSub (fMul fFour mu) (fMul wb wb)) =
              fSub (fAdd (fMul mu mu) fFour) (fMul wb wb) := by
      rw [f_sub_def, f_sub_def, f_sub_def,
          f_add_assoc (fMul mu mu) (fNeg (fMul fFour mu)) fFour,
          f_add_comm (fNeg (fMul fFour mu)) fFour,
          ← f_add_assoc (fMul mu mu) fFour (fNeg (fMul fFour mu)),
          f_add_assoc (fAdd (fMul mu mu) fFour),
          ← f_add_assoc (fNeg (fMul fFour mu)) (fMul fFour mu),
          f_add_left_neg, f_zero_add]
    rw [hL, hR] at h1; exact h1
  have hdiv := f_mul_lt_mul_of_pos_right (f_inv_pos h4mu) hnum
  rw [f_mul_inv_cancel h4mu_ne] at hdiv; exact hdiv

/-- Headline 30: Criticality (mu = 2, wb = 0): spectral gap closes and cosh q = 1 exactly. -/
theorem dispersion_critical_mu2_cosh_eq_one :
    fDiv (fSub (fAdd (fMul (fTwo : F) fTwo) fFour) (fMul fZero fZero)) (fMul fFour fTwo) = fOne := by
  rw [f_mul_zero, f_sub_zero, ← f_four_eq_two_mul_two]
  have h8 : fAdd (fFour : F) fFour = fEight := rfl
  have h42 : fMul (fFour : F) fTwo = fEight := by rw [f_mul_comm, ← f_eight_eq_two_mul_four]
  rw [h8, h42, f_div_def, f_mul_inv_cancel (fun h => f_eight_pos.2 h.symm)]

/-- Headline 31: In-band dispersion: (mu - 2)^2 <= wb^2 <= (mu + 2)^2 implies -1 <= cosh q <= 1. -/
theorem dispersion_inband_cosh_le_one (mu wb : F)
    (hmu : fLt fZero mu)
    (hlo : fLe (fMul (fSub mu fTwo) (fSub mu fTwo)) (fMul wb wb))
    (hhi : fLe (fMul wb wb) (fMul (fAdd mu fTwo) (fAdd mu fTwo))) :
    fLe (fNeg fOne) (fDiv (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) (fMul fFour mu)) ∧
    fLe (fDiv (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) (fMul fFour mu)) fOne := by
  have h4mu := f_mul_pos f_four_pos hmu
  have h4mu_ne : fMul fFour mu ≠ fZero := fun h => h4mu.2 h.symm
  rw [f_mu_sub_two_sq] at hlo
  rw [f_mu_add_two_sq] at hhi
  refine ⟨?_, ?_⟩
  · have hnum : fLe (fNeg (fMul fFour mu)) (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) := by
      have h1 := f_add_le_add_right (fSub (fNeg (fMul fFour mu)) (fMul wb wb)) hhi
      have hL : fAdd (fMul wb wb) (fSub (fNeg (fMul fFour mu)) (fMul wb wb)) = fNeg (fMul fFour mu) := by
        rw [f_sub_def, f_add_comm (fNeg (fMul fFour mu)) (fNeg (fMul wb wb)),
            ← f_add_assoc, f_add_right_neg, f_zero_add]
      have hR : fAdd (fAdd (fAdd (fMul mu mu) (fMul fFour mu)) fFour)
                     (fSub (fNeg (fMul fFour mu)) (fMul wb wb)) =
                fSub (fAdd (fMul mu mu) fFour) (fMul wb wb) := by
        rw [f_sub_def, f_sub_def,
            f_add_assoc (fMul mu mu) (fMul fFour mu) fFour,
            f_add_comm (fMul fFour mu) fFour,
            ← f_add_assoc (fMul mu mu) fFour (fMul fFour mu),
            f_add_assoc (fAdd (fMul mu mu) fFour),
            ← f_add_assoc (fMul fFour mu) (fNeg (fMul fFour mu)),
            f_add_right_neg, f_zero_add]
      rw [hL, hR] at h1; exact h1
    have hdiv := f_div_le_div_of_pos_right h4mu hnum
    have hm1 : fDiv (fNeg (fMul fFour mu)) (fMul fFour mu) = fNeg fOne := by
      rw [f_div_def, f_neg_mul, f_mul_inv_cancel h4mu_ne]
    rw [hm1] at hdiv; exact hdiv
  · have hnum : fLe (fSub (fAdd (fMul mu mu) fFour) (fMul wb wb)) (fMul fFour mu) := by
      have h1 := f_add_le_add_right (fSub (fMul fFour mu) (fMul wb wb)) hlo
      have hL : fAdd (fAdd (fSub (fMul mu mu) (fMul fFour mu)) fFour)
                     (fSub (fMul fFour mu) (fMul wb wb)) =
                fSub (fAdd (fMul mu mu) fFour) (fMul wb wb) := by
        rw [f_sub_def, f_sub_def, f_sub_def,
            f_add_assoc (fMul mu mu) (fNeg (fMul fFour mu)) fFour,
            f_add_comm (fNeg (fMul fFour mu)) fFour,
            ← f_add_assoc (fMul mu mu) fFour (fNeg (fMul fFour mu)),
            f_add_assoc (fAdd (fMul mu mu) fFour),
            ← f_add_assoc (fNeg (fMul fFour mu)) (fMul fFour mu),
            f_add_left_neg, f_zero_add]
      have hR : fAdd (fMul wb wb) (fSub (fMul fFour mu) (fMul wb wb)) = fMul fFour mu := by
        rw [f_sub_def, f_add_comm (fMul fFour mu) (fNeg (fMul wb wb)),
            ← f_add_assoc, f_add_right_neg, f_zero_add]
      rw [hL, hR] at h1; exact h1
    have hdiv := f_div_le_div_of_pos_right h4mu hnum
    have h1eq : fDiv (fMul fFour mu) (fMul fFour mu) = fOne := f_mul_inv_cancel h4mu_ne
    rw [h1eq] at hdiv; exact hdiv

/-- Headline 32: Non-tautological finite-chain Green's function lower prefactor bound. -/
theorem green_prefactor_lower_bound (E : F) (eps : Nat) (hE : fLt fOne E) :
    let r := fInv E
    fLe (fMul (fSub fOne (fPow r 2)) (fPow r (eps + 1)))
        (fDiv (fSub E r) (fSub (fPow E (eps + 2)) (fPow r (eps + 2)))) := by
  intro r
  have hEpos := f_lt_trans f_zero_lt_one hE
  have hEne : E ≠ fZero := fun h => hEpos.2 h.symm
  have hrpos := f_inv_pos hEpos
  have hrlt1 : fLt r fOne := by
    have h1 := f_mul_lt_mul_of_pos_left hrpos hE
    rw [f_mul_one, f_mul_comm r E, f_mul_inv_cancel hEne] at h1; exact h1
  have hnum : fSub E r = fMul E (fSub fOne (fPow r 2)) := by
    have hr2 : fPow r 2 = fMul r r := by simp [fPow, f_one_mul]
    rw [hr2, f_sub_def, f_sub_def, f_left_distrib, f_mul_one, f_mul_neg,
        ← f_mul_assoc, f_mul_inv_cancel hEne, f_one_mul]
  have hden_lt : fLt (fPow r (eps + 2)) (fPow E (eps + 2)) := by
    have h1 := f_pow_le_one_of_le_one hrpos.1 hrlt1.1 (eps + 2)
    have hge1 : fLe fOne (fPow E (eps + 1)) := by
      have h := f_pow_le_pow f_zero_le_one hE.1 (eps + 1)
      have honepow : fPow (fOne : F) (eps + 1) = fOne := by
        clear h; induction (eps + 1) with | zero => rfl | succ k ih => simp [fPow, ih, f_mul_one]
      rw [honepow] at h; exact h
    have hm := f_mul_lt_mul_of_pos_left (f_lt_le_trans f_zero_lt_one hge1) hE
    rw [f_mul_one] at hm
    exact f_le_lt_trans h1 (f_le_lt_trans hge1 hm)
  have hden_pos := f_sub_pos_of_lt hden_lt
  have hden_le : fLe (fSub (fPow E (eps + 2)) (fPow r (eps + 2))) (fPow E (eps + 2)) := by
    have h1 := f_add_le_add_left (fPow E (eps + 2)) (f_neg_nonpos_of_nonneg (f_pow_pos hrpos (eps + 2)).1)
    rw [f_add_zero] at h1; exact h1
  have hnum_nonneg := f_sub_nonneg_of_le (f_lt_trans hrlt1 hE).1
  have hdiv_ge := f_div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
  have hlhs_eq : fDiv (fSub E r) (fPow E (eps + 2)) = fMul (fSub fOne (fPow r 2)) (fPow r (eps + 1)) := by
    rw [hnum]
    have hEp1_ne : fPow E (eps + 1) ≠ fZero := fun h => (f_pow_pos hEpos (eps + 1)).2 h.symm
    have hinv_ep2 : fInv (fPow E (eps + 2)) = fMul (fPow r (eps + 1)) r := by
      change fInv (fMul (fPow E (eps + 1)) E) = fMul (fPow r (eps + 1)) r
      rw [f_inv_mul hEp1_ne hEne]
      have hinvep1 : fInv (fPow E (eps + 1)) = fPow r (eps + 1) := by
        have hm := f_pow_mul_inv_pow hEne (eps + 1)
        have h1 := congrArg (fMul (fInv (fPow E (eps + 1)))) hm
        rw [← f_mul_assoc, f_mul_comm (fInv (fPow E (eps + 1))) (fPow E (eps + 1)),
            f_mul_inv_cancel hEp1_ne, f_one_mul, f_mul_one] at h1
        exact h1.symm
      rw [hinvep1]
    rw [f_div_def, hinv_ep2, f_mul_assoc E (fSub fOne (fPow r 2)),
        f_mul_comm (fSub fOne (fPow r 2)), ← f_mul_assoc E,
        f_mul_comm (fPow r (eps + 1)) r, ← f_mul_assoc E r,
        f_mul_inv_cancel hEne, f_one_mul, f_mul_comm]
  rw [hlhs_eq] at hdiv_ge; exact hdiv_ge

/-- Headline 33: Non-tautological finite-chain Green's function upper prefactor bound. -/
theorem green_prefactor_upper_bound (E : F) (eps : Nat) (hE : fLt fOne E) :
    let r := fInv E
    fLe (fDiv (fSub E r) (fSub (fPow E (eps + 2)) (fPow r (eps + 2))))
        (fPow r (eps + 1)) := by
  intro r
  have hEpos := f_lt_trans f_zero_lt_one hE
  have hEne : E ≠ fZero := fun h => hEpos.2 h.symm
  have hrpos := f_inv_pos hEpos
  have hrlt1 : fLt r fOne := by
    have h1 := f_mul_lt_mul_of_pos_left hrpos hE
    rw [f_mul_one, f_mul_comm r E, f_mul_inv_cancel hEne] at h1; exact h1
  have hden_lt : fLt (fPow r (eps + 2)) (fPow E (eps + 2)) := by
    have h1 := f_pow_le_one_of_le_one hrpos.1 hrlt1.1 (eps + 2)
    have hge1 : fLe fOne (fPow E (eps + 1)) := by
      have h := f_pow_le_pow f_zero_le_one hE.1 (eps + 1)
      have honepow : fPow (fOne : F) (eps + 1) = fOne := by
        clear h; induction (eps + 1) with | zero => rfl | succ k ih => simp [fPow, ih, f_mul_one]
      rw [honepow] at h; exact h
    have hm := f_mul_lt_mul_of_pos_left (f_lt_le_trans f_zero_lt_one hge1) hE
    rw [f_mul_one] at hm; exact f_le_lt_trans h1 (f_le_lt_trans hge1 hm)
  have hden_pos := f_sub_pos_of_lt hden_lt
  have hden_ne : fSub (fPow E (eps + 2)) (fPow r (eps + 2)) ≠ fZero := fun h => hden_pos.2 h.symm
  have hrhs_exp : fMul (fPow r (eps + 1)) (fSub (fPow E (eps + 2)) (fPow r (eps + 2))) =
                  fSub E (fPow r (2 * eps + 3)) := by
    rw [f_sub_def, f_left_distrib, f_mul_neg]
    have hterm1 : fMul (fPow r (eps + 1)) (fPow E (eps + 2)) = E := by
      change fMul (fPow r (eps + 1)) (fMul (fPow E (eps + 1)) E) = E
      rw [← f_mul_assoc, f_mul_comm (fPow r (eps + 1)) (fPow E (eps + 1)),
          f_pow_mul_inv_pow hEne (eps + 1), f_one_mul]
    have hterm2 : fMul (fPow r (eps + 1)) (fPow r (eps + 2)) = fPow r (2 * eps + 3) := by
      rw [← f_pow_add r (eps + 1) (eps + 2), show (eps + 1) + (eps + 2) = 2 * eps + 3 by omega]
    rw [hterm1, hterm2, ← f_sub_def]
  have hr_pow_le : fLe (fPow r (2 * eps + 3)) r := by
    have h1 := f_pow_antitone_le hrpos.1 hrlt1.1 (by omega : 1 ≤ 2 * eps + 3)
    have hr1 : fPow r 1 = r := f_one_mul r
    rw [hr1] at h1; exact h1
  have hnum_le : fLe (fSub E r) (fMul (fPow r (eps + 1)) (fSub (fPow E (eps + 2)) (fPow r (eps + 2)))) := by
    rw [hrhs_exp]; exact f_sub_le_sub (f_le_refl E) hr_pow_le
  have hdiv := f_div_le_div_of_pos_right hden_pos hnum_le
  rw [f_mul_div_cancel hden_ne] at hdiv; exact hdiv

/-- Headline 34: Exact Schur-complement two-sided exponential rate envelope. -/
theorem schur_rate_two_sided_envelope (gamma_s G_1N G_NN g_lo g_hi g_bd r : F) (eps : Nat)
    (hg : fLe fZero gamma_s)
    (hg_lo : fLe fZero g_lo)
    (hG_nn : fLe fZero G_NN)
    (hr : fLe fZero r)
    (hG1N_lo : fLe (fMul g_lo (fPow r eps)) G_1N)
    (hG1N_hi : fLe G_1N (fMul g_hi (fPow r eps)))
    (hGNN_hi : fLe G_NN g_bd) :
    let kappa := fDiv (fMul gamma_s (fMul G_1N G_1N)) (fAdd fOne (fMul (fMul gamma_s gamma_s) (fMul G_NN G_NN)))
    let c_min := fDiv (fMul gamma_s (fMul g_lo g_lo)) (fAdd fOne (fMul (fMul gamma_s gamma_s) (fMul g_bd g_bd)))
    let c_max := fMul gamma_s (fMul g_hi g_hi)
    fLe (fMul c_min (fPow r (2 * eps))) kappa ∧
    fLe kappa (fMul c_max (fPow r (2 * eps))) := by
  intro kappa c_min c_max
  have hrp_nn : fLe fZero (fPow r eps) := by
    clear hG1N_lo hG1N_hi
    induction eps with | zero => exact f_zero_le_one | succ k ih => exact f_mul_nonneg ih hr
  have hg_lo_rp_nn := f_mul_nonneg hg_lo hrp_nn
  have hG1N_nn := f_le_trans hg_lo_rp_nn hG1N_lo
  have hpow2 : fMul (fPow r eps) (fPow r eps) = fPow r (2 * eps) := by
    rw [← f_pow_add r eps eps, show eps + eps = 2 * eps by omega]
  have hsq_lo : fLe (fMul (fMul g_lo g_lo) (fPow r (2 * eps))) (fMul G_1N G_1N) := by
    have h1 := f_le_trans (f_mul_le_mul_of_nonneg_left hg_lo_rp_nn hG1N_lo)
                          (f_mul_le_mul_of_nonneg_right hG1N_nn hG1N_lo)
    have hrearr : fMul (fMul g_lo (fPow r eps)) (fMul g_lo (fPow r eps)) =
                  fMul (fMul g_lo g_lo) (fPow r (2 * eps)) := by
      rw [← hpow2, f_mul_assoc g_lo (fPow r eps), ← f_mul_assoc (fPow r eps) g_lo,
          f_mul_comm (fPow r eps) g_lo, f_mul_assoc g_lo (fPow r eps), ← f_mul_assoc g_lo g_lo]
    rw [hrearr] at h1; exact h1
  have hsq_hi : fLe (fMul G_1N G_1N) (fMul (fMul g_hi g_hi) (fPow r (2 * eps))) := by
    have hg_hi_rp_nn := f_le_trans hG1N_nn hG1N_hi
    have h1 := f_le_trans (f_mul_le_mul_of_nonneg_left hG1N_nn hG1N_hi)
                          (f_mul_le_mul_of_nonneg_right hg_hi_rp_nn hG1N_hi)
    have hrearr : fMul (fMul g_hi (fPow r eps)) (fMul g_hi (fPow r eps)) =
                  fMul (fMul g_hi g_hi) (fPow r (2 * eps)) := by
      rw [← hpow2, f_mul_assoc g_hi (fPow r eps), ← f_mul_assoc (fPow r eps) g_hi,
          f_mul_comm (fPow r eps) g_hi, f_mul_assoc g_hi (fPow r eps), ← f_mul_assoc g_hi g_hi]
    rw [hrearr] at h1; exact h1
  have hden1_pos := f_pos_add_nonneg f_zero_lt_one (f_mul_nonneg (f_sq_nonneg gamma_s) (f_sq_nonneg G_NN))
  have hGNN_sq_le : fLe (fMul G_NN G_NN) (fMul g_bd g_bd) :=
    f_le_trans (f_mul_le_mul_of_nonneg_left hG_nn hGNN_hi)
               (f_mul_le_mul_of_nonneg_right (f_le_trans hG_nn hGNN_hi) hGNN_hi)
  have hden_le := f_add_le_add_left fOne (f_mul_le_mul_of_nonneg_left (f_sq_nonneg gamma_s) hGNN_sq_le)
  have hden_bd_pos := f_lt_le_trans hden1_pos hden_le
  refine ⟨?_, ?_⟩
  · have h1 := f_div_le_div_of_pos_right hden_bd_pos (f_mul_le_mul_of_nonneg_left hg hsq_lo)
    have h2 := f_div_le_div_of_nonneg_left (f_mul_nonneg hg (f_sq_nonneg G_1N)) hden1_pos hden_le
    have hrearr : fMul c_min (fPow r (2 * eps)) =
                  fDiv (fMul gamma_s (fMul (fMul g_lo g_lo) (fPow r (2 * eps))))
                       (fAdd fOne (fMul (fMul gamma_s gamma_s) (fMul g_bd g_bd))) := by
      show fMul (fDiv (fMul gamma_s (fMul g_lo g_lo))
                      (fAdd fOne (fMul (fMul gamma_s gamma_s) (fMul g_bd g_bd)))) (fPow r (2 * eps)) = _
      rw [f_div_def, f_div_def, f_mul_assoc (fMul gamma_s (fMul g_lo g_lo)),
          f_mul_comm (fInv _) (fPow r (2 * eps)), ← f_mul_assoc (fMul gamma_s (fMul g_lo g_lo)),
          f_mul_assoc gamma_s (fMul g_lo g_lo)]
    rw [hrearr]; exact f_le_trans h1 h2
  · have h1_le_den : fLe fOne (fAdd fOne (fMul (fMul gamma_s gamma_s) (fMul G_NN G_NN))) := by
      have h := f_add_le_add_left fOne (f_mul_nonneg (f_sq_nonneg gamma_s) (f_sq_nonneg G_NN))
      rw [f_add_zero] at h; exact h
    have hstep1 := f_div_le_div_of_nonneg_left (f_mul_nonneg hg (f_sq_nonneg G_1N)) f_zero_lt_one h1_le_den
    have hdiv1 : fDiv (fMul gamma_s (fMul G_1N G_1N)) fOne = fMul gamma_s (fMul G_1N G_1N) := by
      rw [f_div_def, f_inv_one, f_mul_one]
    rw [hdiv1] at hstep1
    have hstep2 := f_mul_le_mul_of_nonneg_left hg hsq_hi
    have hrearr : fMul gamma_s (fMul (fMul g_hi g_hi) (fPow r (2 * eps))) = fMul c_max (fPow r (2 * eps)) := by
      rw [← f_mul_assoc]
    rw [hrearr] at hstep2; exact f_le_trans hstep1 hstep2

/-- Headline 35: Exact algebraic norm-squared identity for the thermal fluctuator discriminant. -/
theorem thermal_discriminant_norm_identity (a b z : F) (hz1 : fAdd fOne z ≠ fZero) :
    let dp := fDiv (fSub fOne z) (fAdd fOne z)
    fAdd (fMul (fSub (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b)))
         (fMul fFour (fMul (fMul a a) (fMul (fMul b b) (fMul dp dp)))) =
    fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
         (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
               (fMul (fAdd fOne z) (fAdd fOne z))) := by
  intro dp
  have h1mz_sq : fAdd (fMul (fSub fOne z) (fSub fOne z)) (fMul fFour z) =
                 fMul (fAdd fOne z) (fAdd fOne z) := by
    have hL : fMul (fSub fOne z) (fSub fOne z) = fSub (fAdd fOne (fMul z z)) (fMul fTwo z) := by
      calc fMul (fSub fOne z) (fSub fOne z)
          = fAdd (fMul fOne (fSub fOne z)) (fMul (fNeg z) (fSub fOne z)) := f_right_distrib _ _ _
        _ = fAdd (fAdd fOne (fNeg z)) (fAdd (fNeg z) (fMul z z)) := by
            rw [f_sub_def, f_one_mul, f_left_distrib, f_neg_mul, f_mul_one,
                f_neg_mul, f_mul_neg, f_neg_neg]
        _ = fSub (fAdd fOne (fMul z z)) (fMul fTwo z) := by
            rw [f_two_mul, f_sub_def, f_neg_add, f_add_assoc fOne (fNeg z),
                f_add_comm (fNeg z) (fMul z z), ← f_add_assoc (fNeg z) (fMul z z),
                f_add_comm (fNeg z) (fMul z z), f_add_assoc (fMul z z), ← f_add_assoc fOne]
    have hR : fMul (fAdd fOne z) (fAdd fOne z) = fAdd (fAdd fOne (fMul z z)) (fMul fTwo z) := by
      calc fMul (fAdd fOne z) (fAdd fOne z)
          = fAdd (fMul fOne (fAdd fOne z)) (fMul z (fAdd fOne z)) := f_right_distrib _ _ _
        _ = fAdd (fAdd fOne z) (fAdd z (fMul z z)) := by rw [f_one_mul, f_left_distrib, f_mul_one]
        _ = fAdd (fAdd fOne (fMul z z)) (fMul fTwo z) := by
            rw [f_two_mul, f_add_assoc fOne z, f_add_comm z (fMul z z),
                ← f_add_assoc z (fMul z z), f_add_comm z (fMul z z),
                f_add_assoc (fMul z z), ← f_add_assoc fOne]
    rw [hL, hR]
    have h42 : fAdd (fNeg (fMul fTwo z)) (fMul fFour z) = fMul fTwo z := by
      have h4z : fMul fFour z = fAdd (fMul fTwo z) (fMul fTwo z) := by
        unfold fFour; exact f_right_distrib fTwo fTwo z
      rw [h4z, ← f_add_assoc, f_add_left_neg, f_zero_add]
    rw [f_sub_def, f_add_assoc (fAdd fOne (fMul z z)), h42]
  have hsq_diff : fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                       (fMul (fSub (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b))) =
                  fMul fFour (fMul (fMul a a) (fMul b b)) := by
    let X := fMul a a
    let Y := fMul b b
    show fSub (fMul (fAdd X Y) (fAdd X Y)) (fMul (fSub X Y) (fSub X Y)) = fMul fFour (fMul X Y)
    have hdiff := f_diff_of_sq (fAdd X Y) (fSub X Y)
    have h1 : fSub (fAdd X Y) (fSub X Y) = fMul fTwo Y := by
      rw [f_two_mul, f_sub_def, f_sub_def, f_neg_add, f_neg_neg,
          f_add_comm X Y, f_add_assoc Y X, ← f_add_assoc X (fNeg X), f_add_right_neg, f_zero_add]
    have h2 : fAdd (fAdd X Y) (fSub X Y) = fMul fTwo X := by
      rw [f_two_mul, f_sub_def, f_add_assoc X Y, f_add_comm X (fNeg Y),
          ← f_add_assoc Y (fNeg Y), f_add_right_neg, f_zero_add]
    rw [← hdiff, h1, h2, f_mul_assoc fTwo Y, ← f_mul_assoc Y fTwo, f_mul_comm Y fTwo,
        f_mul_assoc fTwo Y, ← f_mul_assoc fTwo fTwo, ← f_four_eq_two_mul_two, f_mul_comm Y X]
  have hz1_sq_ne : fMul (fAdd fOne z) (fAdd fOne z) ≠ fZero := by
    intro h
    have h1 : fMul (fInv (fAdd fOne z)) (fMul (fAdd fOne z) (fAdd fOne z)) = fZero := by rw [h, f_mul_zero]
    rw [← f_mul_assoc, f_mul_comm (fInv _) _, f_mul_inv_cancel hz1, f_one_mul] at h1
    exact hz1 h1
  have hdp_sq : fMul dp dp = fDiv (fMul (fSub fOne z) (fSub fOne z)) (fMul (fAdd fOne z) (fAdd fOne z)) := by
    show fMul (fDiv (fSub fOne z) (fAdd fOne z)) (fDiv (fSub fOne z) (fAdd fOne z)) = _
    rw [f_div_def, f_div_def, f_inv_mul hz1 hz1,
        f_mul_assoc (fSub fOne z) (fInv (fAdd fOne z)),
        ← f_mul_assoc (fInv (fAdd fOne z)) (fSub fOne z), f_mul_comm (fInv (fAdd fOne z)) (fSub fOne z),
        f_mul_assoc (fSub fOne z) (fInv (fAdd fOne z)), ← f_mul_assoc (fSub fOne z) (fSub fOne z)]
  have h16eq : (fSixteen : F) = fMul fFour fFour := by
    calc (fSixteen : F) = fAdd fEight fEight := rfl
      _ = fAdd (fMul fTwo fFour) (fMul fTwo fFour) := by rw [f_eight_eq_two_mul_four]
      _ = fMul (fAdd fTwo fTwo) fFour := (f_right_distrib fTwo fTwo fFour).symm
      _ = fMul fFour fFour := rfl
  let P := fMul fFour (fMul (fMul a a) (fMul b b))
  have hdp_term : fAdd (fMul P (fMul dp dp))
                       (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                             (fMul (fAdd fOne z) (fAdd fOne z))) = P := by
    have hnum16 : fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)) = fMul P (fMul fFour z) := by
      show fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)) =
           fMul (fMul fFour (fMul (fMul a a) (fMul b b))) (fMul fFour z)
      calc fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z))
          = fMul (fMul fFour fFour) (fMul (fMul (fMul a a) (fMul b b)) z) := by
              rw [h16eq, ← f_mul_assoc (fMul a a) (fMul b b) z]
        _ = fMul fFour (fMul fFour (fMul (fMul (fMul a a) (fMul b b)) z)) := f_mul_assoc _ _ _
        _ = fMul fFour (fMul (fMul (fMul a a) (fMul b b)) (fMul fFour z)) := by
              rw [← f_mul_assoc fFour (fMul (fMul a a) (fMul b b)) z,
                  f_mul_comm fFour (fMul (fMul a a) (fMul b b)), f_mul_assoc]
        _ = fMul (fMul fFour (fMul (fMul a a) (fMul b b))) (fMul fFour z) := (f_mul_assoc _ _ _).symm
    rw [hdp_sq, hnum16, f_div_def, f_div_def, ← f_mul_assoc P, ← f_right_distrib, ← f_left_distrib,
        h1mz_sq, f_mul_assoc, f_mul_inv_cancel hz1_sq_ne, f_mul_one]
  have hP_rearr : fMul fFour (fMul (fMul a a) (fMul (fMul b b) (fMul dp dp))) = fMul P (fMul dp dp) := by
    show fMul fFour (fMul (fMul a a) (fMul (fMul b b) (fMul dp dp))) =
         fMul (fMul fFour (fMul (fMul a a) (fMul b b))) (fMul dp dp)
    rw [← f_mul_assoc (fMul a a) (fMul b b) (fMul dp dp), ← f_mul_assoc fFour]
  rw [hP_rearr]
  let A_sub := fMul (fSub (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b))
  let A_add := fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b))
  let T16 := fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                  (fMul (fAdd fOne z) (fAdd fOne z))
  show fAdd A_sub (fMul P (fMul dp dp)) = fSub A_add T16
  have hAadd : A_add = fAdd P A_sub := by
    have h := congrArg (fun x => fAdd x A_sub) hsq_diff; rw [f_sub_add_cancel] at h; exact h
  calc fAdd A_sub (fMul P (fMul dp dp))
      = fAdd (fMul P (fMul dp dp)) A_sub := f_add_comm _ _
    _ = fSub (fAdd (fAdd (fMul P (fMul dp dp)) A_sub) T16) T16 := (f_add_sub_cancel _ _).symm
    _ = fSub (fAdd (fAdd (fMul P (fMul dp dp)) T16) A_sub) T16 := by
          rw [f_add_assoc (fMul P (fMul dp dp)) A_sub T16, f_add_comm A_sub T16,
              ← f_add_assoc (fMul P (fMul dp dp)) T16 A_sub]
    _ = fSub (fAdd P A_sub) T16 := by rw [hdp_term]
    _ = fSub A_add T16 := by rw [hAadd]

theorem f_eq_of_sq_eq {x a : F} (hx : fLe fZero x) (ha : fLt fZero a)
    (hsq : fMul x x = fMul a a) : x = a := by
  have hpos := f_nonneg_add_pos hx ha
  have hprod : fMul (fSub x a) (fAdd x a) = fZero := by rw [f_diff_of_sq, hsq, f_sub_self]
  have hdiff0 : fSub x a = fZero := by
    have h1 := congrArg (fun y => fDiv y (fAdd x a)) hprod
    rw [f_mul_div_cancel (fun h0 => hpos.2 h0.symm), f_div_def, f_zero_mul] at h1; exact h1
  have h2 := congrArg (fun y => fAdd y a) hdiff0
  rw [f_sub_add_cancel, f_zero_add] at h2; exact h2

/-- Headline 36: Exact zero dephasing at T = 0 (z = 0). -/
theorem thermal_floor_zero_at_T0_clean (a b re_sqrt_D : F)
    (ha : fLt fZero a)
    (hr0 : fLe fZero re_sqrt_D)
    (hre : fMul fTwo (fMul re_sqrt_D re_sqrt_D) =
           fAdd (fAdd (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b))) :
    fSub a re_sqrt_D = fZero := by
  have h2ne : (fTwo : F) ≠ fZero := fun h => f_two_pos.2 h.symm
  have hrhs : fAdd (fAdd (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b)) = fMul fTwo (fMul a a) := by
    rw [f_two_mul, f_sub_def, f_add_assoc (fMul a a) (fMul b b),
        f_add_comm (fMul a a) (fNeg (fMul b b)), ← f_add_assoc (fMul b b) (fNeg (fMul b b)),
        f_add_right_neg, f_zero_add]
  rw [hrhs] at hre
  have hsq_eq : fMul re_sqrt_D re_sqrt_D = fMul a a := by
    have h1 := congrArg (fun x => fDiv x fTwo) hre
    rw [f_mul_comm fTwo (fMul re_sqrt_D re_sqrt_D), f_mul_comm fTwo (fMul a a),
        f_mul_div_cancel h2ne, f_mul_div_cancel h2ne] at h1; exact h1
  rw [f_eq_of_sq_eq hr0 ha hsq_eq, f_sub_self]

theorem thermal_gap_product_identity (a b z abs_D re_sqrt_D : F)
    (hD_sq : fMul abs_D abs_D =
             fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                  (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                        (fMul (fAdd fOne z) (fAdd fOne z))))
    (hre : fMul fTwo (fMul re_sqrt_D re_sqrt_D) =
           fAdd abs_D (fSub (fMul a a) (fMul b b))) :
    fMul (fSub (fMul a a) (fMul re_sqrt_D re_sqrt_D))
         (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) =
    fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
         (fMul (fAdd fOne z) (fAdd fOne z)) := by
  have h2ne : (fTwo : F) ≠ fZero := fun h => f_two_pos.2 h.symm
  have h2gap : fMul fTwo (fSub (fMul a a) (fMul re_sqrt_D re_sqrt_D)) =
               fSub (fAdd (fMul a a) (fMul b b)) abs_D := by
    rw [f_sub_def, f_left_distrib, f_mul_neg, hre, f_two_mul, f_sub_def, f_neg_add, f_neg_add, f_neg_neg,
        f_add_comm (fNeg abs_D), ← f_add_assoc (fAdd (fMul a a) (fMul a a)),
        ← f_add_assoc (fAdd (fMul a a) (fMul a a)) (fNeg (fMul a a)),
        f_add_assoc (fMul a a) (fMul a a) (fNeg (fMul a a)),
        f_add_right_neg, f_add_zero, ← f_sub_def]
  have hmul := congrArg (fun x => fMul x (fAdd (fAdd (fMul a a) (fMul b b)) abs_D)) h2gap
  rw [f_diff_of_sq, hD_sq] at hmul
  have hR : fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                 (fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                       (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                             (fMul (fAdd fOne z) (fAdd fOne z)))) =
            fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                 (fMul (fAdd fOne z) (fAdd fOne z)) := by
    rw [f_sub_def, f_sub_def, f_neg_add, f_neg_neg, ← f_add_assoc, f_add_right_neg, f_zero_add]
  rw [hR] at hmul
  have h16eq : (fSixteen : F) = fMul fTwo fEight := by unfold fSixteen; rw [f_two_mul]
  rw [h16eq] at hmul
  have hdiv := congrArg (fun x => fDiv x fTwo) hmul
  have hL : fDiv (fMul (fMul fTwo (fSub (fMul a a) (fMul re_sqrt_D re_sqrt_D)))
                       (fAdd (fAdd (fMul a a) (fMul b b)) abs_D)) fTwo =
            fMul (fSub (fMul a a) (fMul re_sqrt_D re_sqrt_D))
                 (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) := by
    rw [f_mul_assoc fTwo, f_mul_comm fTwo, f_mul_div_cancel h2ne]
  have hR2 : fDiv (fDiv (fMul (fMul fTwo fEight) (fMul (fMul a a) (fMul (fMul b b) z)))
                        (fMul (fAdd fOne z) (fAdd fOne z))) fTwo =
             fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                  (fMul (fAdd fOne z) (fAdd fOne z)) := by
    rw [f_div_def, f_div_def, f_mul_assoc fTwo fEight,
        f_mul_assoc fTwo (fMul fEight _), f_mul_comm fTwo,
        f_mul_assoc _ fTwo (fInv fTwo), f_mul_inv_cancel h2ne, f_mul_one, ← f_div_def]
  rw [hL, hR2] at hdiv; exact hdiv

/-- Headline 37: Exact non-perturbative T > 0 thermal dephasing lower floor. -/
theorem thermal_floor_nonperturbative_lower (a b z abs_D re_sqrt_D : F)
    (ha : fLt fZero a)
    (hb : fLt fZero b)
    (hz : fLt fZero z)
    (hD0 : fLe fZero abs_D)
    (hD_le : fLe abs_D (fAdd (fMul a a) (fMul b b)))
    (hr0 : fLe fZero re_sqrt_D)
    (hD_sq : fMul abs_D abs_D =
             fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                  (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                        (fMul (fAdd fOne z) (fAdd fOne z))))
    (hre : fMul fTwo (fMul re_sqrt_D re_sqrt_D) =
           fAdd abs_D (fSub (fMul a a) (fMul b b))) :
    fLe (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
              (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
        (fSub a re_sqrt_D) := by
  have ha2 := f_mul_pos ha ha
  have hb2 := f_mul_pos hb hb
  have hab2 := f_pos_add_pos ha2 hb2
  have h1pz := f_pos_add_pos f_zero_lt_one hz
  have h1pz2 := f_mul_pos h1pz h1pz
  have hr_sq_le : fLe (fMul re_sqrt_D re_sqrt_D) (fMul a a) := by
    have h1 := f_add_le_add_right (fSub (fMul a a) (fMul b b)) hD_le
    have hR : fAdd (fAdd (fMul a a) (fMul b b)) (fSub (fMul a a) (fMul b b)) = fMul fTwo (fMul a a) := by
      rw [f_two_mul, f_sub_def, f_add_assoc (fMul a a) (fMul b b),
          f_add_comm (fMul a a) (fNeg (fMul b b)), ← f_add_assoc (fMul b b) (fNeg (fMul b b)),
          f_add_right_neg, f_zero_add]
    rw [← hre, hR] at h1
    have hdiv := f_div_le_div_of_pos_right f_two_pos h1
    have h2ne : (fTwo : F) ≠ fZero := fun h => f_two_pos.2 h.symm
    rw [f_mul_comm fTwo (fMul re_sqrt_D re_sqrt_D), f_mul_comm fTwo (fMul a a),
        f_mul_div_cancel h2ne, f_mul_div_cancel h2ne] at hdiv; exact hdiv
  have hr_le_a := f_le_of_sq_le_clean hr0 ha hr_sq_le
  have hprod := thermal_gap_product_identity a b z abs_D re_sqrt_D hD_sq hre
  rw [← f_diff_of_sq a re_sqrt_D] at hprod
  have hapr_pos := f_pos_add_nonneg ha hr0
  have hapr_le : fLe (fAdd a re_sqrt_D) (fMul fTwo a) := by
    rw [f_two_mul]; exact f_add_le_add_left a hr_le_a
  have hsumD_pos := f_pos_add_nonneg hab2 hD0
  have hsumD_le : fLe (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) (fMul fTwo (fAdd (fMul a a) (fMul b b))) := by
    rw [f_two_mul]; exact f_add_le_add_left _ hD_le
  have hden_pos := f_mul_pos hapr_pos hsumD_pos
  have hden_le : fLe (fMul (fAdd a re_sqrt_D) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D))
                     (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))) := by
    have h1 := f_le_trans (f_mul_le_mul_of_nonneg_left hapr_pos.1 hsumD_le)
                          (f_mul_le_mul_of_nonneg_right (f_mul_pos f_two_pos hab2).1 hapr_le)
    have hrearr : fMul (fMul fTwo a) (fMul fTwo (fAdd (fMul a a) (fMul b b))) =
                  fMul fFour (fMul a (fAdd (fMul a a) (fMul b b))) := by
      rw [f_mul_assoc fTwo a, ← f_mul_assoc a fTwo, f_mul_comm a fTwo,
          f_mul_assoc fTwo a, ← f_mul_assoc fTwo fTwo, ← f_four_eq_two_mul_two]
    rw [hrearr] at h1; exact h1
  have hden_ne : fMul (fAdd a re_sqrt_D) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) ≠ fZero :=
    fun h => hden_pos.2 h.symm
  have hrhs_nn := f_div_nonneg (f_mul_nonneg f_eight_pos.1 (f_mul_nonneg ha2.1 (f_mul_nonneg hb2.1 hz.1))) h1pz2
  have hdiv_ge := f_div_le_div_of_nonneg_left hrhs_nn hden_pos hden_le
  have hrhs_eq : fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                            (fMul (fAdd fOne z) (fAdd fOne z)))
                      (fMul (fAdd a re_sqrt_D) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D)) =
                 fSub a re_sqrt_D := by
    rw [← hprod, f_mul_assoc (fSub a re_sqrt_D), f_mul_div_cancel hden_ne]
  rw [hrhs_eq] at hdiv_ge
  have hab2_ne : fAdd (fMul a a) (fMul b b) ≠ fZero := fun h => hab2.2 h.symm
  have hbig_ne : fMul fFour (fMul a (fAdd (fMul a a) (fMul b b))) ≠ fZero :=
    fun h => (f_mul_pos f_four_pos (f_mul_pos ha hab2)).2 h.symm
  have h1pz2_ne : fMul (fAdd fOne z) (fAdd fOne z) ≠ fZero := fun h => h1pz2.2 h.symm
  have hlhs_eq : fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                            (fMul (fAdd fOne z) (fAdd fOne z)))
                      (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))) =
                 fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                      (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))) := by
    have hcross : fMul (fMul (fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                                         (fMul (fAdd fOne z) (fAdd fOne z)))
                                   (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))))
                             (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))))
                       (fMul (fAdd fOne z) (fAdd fOne z)) =
                  fMul (fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                                   (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                             (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))))
                       (fMul (fAdd fOne z) (fAdd fOne z)) := by
      rw [f_div_mul_cancel hbig_ne, f_div_mul_cancel h1pz2_ne]
      have hstepA : fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                               (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                         (fMul (fAdd fOne z) (fAdd fOne z)) =
                    fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b))) z := by
        rw [f_mul_assoc, f_div_mul_cancel h1pz2_ne]
      have hR1 : fMul (fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                                  (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                            (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))))
                      (fMul (fAdd fOne z) (fAdd fOne z)) =
                 fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)) := by
        calc fMul (fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                              (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                        (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))))
                  (fMul (fAdd fOne z) (fAdd fOne z))
            = fMul (fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                               (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                         (fMul (fAdd fOne z) (fAdd fOne z)))
                   (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))) := by
                rw [f_mul_assoc, f_mul_comm (fMul fFour _), ← f_mul_assoc]
          _ = fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b))) z)
                   (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b)))) := by rw [hstepA]
          _ = fMul (fMul (fDiv (fMul fTwo (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                         (fAdd (fMul a a) (fMul b b)))
                   (fMul z (fMul fFour a)) := by
                have h4a_swap : fMul fFour (fMul a (fAdd (fMul a a) (fMul b b))) =
                                fMul (fAdd (fMul a a) (fMul b b)) (fMul fFour a) := by
                  rw [← f_mul_assoc fFour a, f_mul_comm (fMul fFour a)]
                rw [f_mul_assoc _ z, h4a_swap, ← f_mul_assoc z (fAdd (fMul a a) (fMul b b)),
                    f_mul_comm z (fAdd (fMul a a) (fMul b b)),
                    f_mul_assoc (fAdd (fMul a a) (fMul b b)), ← f_mul_assoc]
          _ = fMul (fMul fTwo (fMul a (fMul b b))) (fMul z (fMul fFour a)) := by
                rw [f_div_mul_cancel hab2_ne]
          _ = fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)) := by
                rw [f_eight_eq_two_mul_four, f_mul_assoc fTwo, f_mul_comm z (fMul fFour a),
                    ← f_mul_assoc (fMul a (fMul b b)) (fMul fFour a) z,
                    f_mul_comm (fMul a (fMul b b)) (fMul fFour a),
                    f_mul_assoc fFour a (fMul a (fMul b b)),
                    ← f_mul_assoc a a (fMul b b),
                    f_mul_assoc fFour (fMul (fMul a a) (fMul b b)) z,
                    ← f_mul_assoc fTwo fFour,
                    f_mul_assoc (fMul a a) (fMul b b) z]
      rw [hR1]
    have hdiv1 := congrArg (fun x => fDiv x (fMul (fAdd fOne z) (fAdd fOne z))) hcross
    rw [f_mul_div_cancel h1pz2_ne, f_mul_div_cancel h1pz2_ne] at hdiv1
    have hdiv2 := congrArg (fun x => fDiv x (fMul fFour (fMul a (fAdd (fMul a a) (fMul b b))))) hdiv1
    rw [f_mul_div_cancel hbig_ne, f_mul_div_cancel hbig_ne] at hdiv2; exact hdiv2
  rw [hlhs_eq] at hdiv_ge; exact hdiv_ge

/-- Headline 38: Exact non-perturbative T > 0 thermal dephasing upper envelope. -/
theorem thermal_floor_nonperturbative_upper (a b z abs_D re_sqrt_D : F)
    (ha : fLt fZero a)
    (hb : fLt fZero b)
    (hz : fLt fZero z)
    (hD0 : fLe fZero abs_D)
    (hr0 : fLe fZero re_sqrt_D)
    (hD_sq : fMul abs_D abs_D =
             fSub (fMul (fAdd (fMul a a) (fMul b b)) (fAdd (fMul a a) (fMul b b)))
                  (fDiv (fMul fSixteen (fMul (fMul a a) (fMul (fMul b b) z)))
                        (fMul (fAdd fOne z) (fAdd fOne z))))
    (hre : fMul fTwo (fMul re_sqrt_D re_sqrt_D) =
           fAdd abs_D (fSub (fMul a a) (fMul b b))) :
    fLe (fSub a re_sqrt_D)
        (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
              (fDiv z (fMul (fAdd fOne z) (fAdd fOne z)))) := by
  have ha2 := f_mul_pos ha ha
  have hb2 := f_mul_pos hb hb
  have hab2 := f_pos_add_pos ha2 hb2
  have h1pz := f_pos_add_pos f_zero_lt_one hz
  have h1pz2 := f_mul_pos h1pz h1pz
  have hprod := thermal_gap_product_identity a b z abs_D re_sqrt_D hD_sq hre
  rw [← f_diff_of_sq a re_sqrt_D] at hprod
  have ha_le_apr : fLe a (fAdd a re_sqrt_D) := by
    have h := f_add_le_add_left a hr0; rw [f_add_zero] at h; exact h
  have hab2_le_sumD : fLe (fAdd (fMul a a) (fMul b b)) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) := by
    have h := f_add_le_add_left (fAdd (fMul a a) (fMul b b)) hD0; rw [f_add_zero] at h; exact h
  have hden_lo_pos := f_mul_pos ha hab2
  have hden_ge := f_le_trans (f_mul_le_mul_of_nonneg_left ha.1 hab2_le_sumD)
                             (f_mul_le_mul_of_nonneg_right (f_pos_add_nonneg hab2 hD0).1 ha_le_apr)
  have hden_pos := f_lt_le_trans hden_lo_pos hden_ge
  have hden_ne : fMul (fAdd a re_sqrt_D) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D) ≠ fZero :=
    fun h => hden_pos.2 h.symm
  have hrhs_nn := f_div_nonneg (f_mul_nonneg f_eight_pos.1 (f_mul_nonneg ha2.1 (f_mul_nonneg hb2.1 hz.1))) h1pz2
  have hdiv_le := f_div_le_div_of_nonneg_left hrhs_nn hden_lo_pos hden_ge
  have hlhs_eq : fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                            (fMul (fAdd fOne z) (fAdd fOne z)))
                      (fMul (fAdd a re_sqrt_D) (fAdd (fAdd (fMul a a) (fMul b b)) abs_D)) =
                 fSub a re_sqrt_D := by
    rw [← hprod, f_mul_assoc (fSub a re_sqrt_D), f_mul_div_cancel hden_ne]
  rw [hlhs_eq] at hdiv_le
  have hbig_ne : fMul a (fAdd (fMul a a) (fMul b b)) ≠ fZero := fun h => hden_lo_pos.2 h.symm
  have hab2_ne : fAdd (fMul a a) (fMul b b) ≠ fZero := fun h => hab2.2 h.symm
  have h1pz2_ne : fMul (fAdd fOne z) (fAdd fOne z) ≠ fZero := fun h => h1pz2.2 h.symm
  have hrhs_eq : fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                            (fMul (fAdd fOne z) (fAdd fOne z)))
                      (fMul a (fAdd (fMul a a) (fMul b b))) =
                 fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                      (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))) := by
    have hcross : fMul (fMul (fDiv (fDiv (fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)))
                                         (fMul (fAdd fOne z) (fAdd fOne z)))
                                   (fMul a (fAdd (fMul a a) (fMul b b))))
                             (fMul a (fAdd (fMul a a) (fMul b b))))
                       (fMul (fAdd fOne z) (fAdd fOne z)) =
                  fMul (fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                                   (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                             (fMul a (fAdd (fMul a a) (fMul b b))))
                       (fMul (fAdd fOne z) (fAdd fOne z)) := by
      rw [f_div_mul_cancel hbig_ne, f_div_mul_cancel h1pz2_ne]
      have hstepA : fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                               (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                         (fMul (fAdd fOne z) (fAdd fOne z)) =
                    fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b))) z := by
        rw [f_mul_assoc, f_div_mul_cancel h1pz2_ne]
      have hR1 : fMul (fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                                  (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                            (fMul a (fAdd (fMul a a) (fMul b b))))
                      (fMul (fAdd fOne z) (fAdd fOne z)) =
                 fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)) := by
        calc fMul (fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                              (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                        (fMul a (fAdd (fMul a a) (fMul b b))))
                  (fMul (fAdd fOne z) (fAdd fOne z))
            = fMul (fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                               (fDiv z (fMul (fAdd fOne z) (fAdd fOne z))))
                         (fMul (fAdd fOne z) (fAdd fOne z)))
                   (fMul a (fAdd (fMul a a) (fMul b b))) := by
                rw [f_mul_assoc, f_mul_comm (fMul a (fAdd (fMul a a) (fMul b b))), ← f_mul_assoc]
          _ = fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b))) z)
                   (fMul a (fAdd (fMul a a) (fMul b b))) := by rw [hstepA]
          _ = fMul (fMul (fDiv (fMul fEight (fMul a (fMul b b))) (fAdd (fMul a a) (fMul b b)))
                         (fAdd (fMul a a) (fMul b b)))
                   (fMul z a) := by
                rw [f_mul_assoc _ z, f_mul_comm a (fAdd (fMul a a) (fMul b b)),
                    ← f_mul_assoc z (fAdd (fMul a a) (fMul b b)),
                    f_mul_comm z (fAdd (fMul a a) (fMul b b)),
                    f_mul_assoc (fAdd (fMul a a) (fMul b b)), ← f_mul_assoc]
          _ = fMul (fMul fEight (fMul a (fMul b b))) (fMul z a) := by rw [f_div_mul_cancel hab2_ne]
          _ = fMul fEight (fMul (fMul a a) (fMul (fMul b b) z)) := by
                rw [f_mul_assoc fEight, f_mul_comm z a, f_mul_assoc a (fMul b b),
                    ← f_mul_assoc (fMul b b) a, f_mul_comm (fMul b b) a,
                    f_mul_assoc a (fMul b b), ← f_mul_assoc a a]
      rw [hR1]
    have hdiv1 := congrArg (fun x => fDiv x (fMul (fAdd fOne z) (fAdd fOne z))) hcross
    rw [f_mul_div_cancel h1pz2_ne, f_mul_div_cancel h1pz2_ne] at hdiv1
    have hdiv2 := congrArg (fun x => fDiv x (fMul a (fAdd (fMul a a) (fMul b b)))) hdiv1
    rw [f_mul_div_cancel hbig_ne, f_mul_div_cancel hbig_ne] at hdiv2; exact hdiv2
  rw [hrhs_eq] at hdiv_le; exact hdiv_le

end LayerIII

end OCM
