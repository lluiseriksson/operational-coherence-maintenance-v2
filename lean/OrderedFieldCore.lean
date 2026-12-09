/-
  OrderedFieldCore.lean
  Standalone zero-Mathlib ordered field, power, and exp/log axiomatic core
  for ARR-2025-13JDAZFXPP81EBY4 v2 (Operational Coherence Maintenance).
-/

namespace OCM

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldOps

variable {F : Type} [OrderedField F]

abbrev fZero : F := OrderedField.zero
abbrev fOne : F := OrderedField.one
abbrev fAdd (a b : F) : F := OrderedField.add a b
abbrev fNeg (a : F) : F := OrderedField.neg a
abbrev fSub (a b : F) : F := fAdd a (fNeg b)
abbrev fMul (a b : F) : F := OrderedField.mul a b
abbrev fInv (a : F) : F := OrderedField.inv a
abbrev fDiv (a b : F) : F := fMul a (fInv b)
abbrev fLe (a b : F) : Prop := OrderedField.le a b
abbrev fLt (a b : F) : Prop := fLe a b ∧ a ≠ b

def fTwo : F := fAdd fOne fOne
def fThree : F := fAdd fTwo fOne
def fFour : F := fAdd fTwo fTwo
def fEight : F := fAdd fFour fFour
def fSixteen : F := fAdd fEight fEight

def fNat : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (fNat n) fOne

def fPow (a : F) : Nat → F
  | 0 => fOne
  | n + 1 => fMul (fPow a n) a

-- Syntactic-friendly axiom aliases in f* vocabulary
theorem f_add_comm (a b : F) : fAdd a b = fAdd b a := OrderedField.add_comm a b
theorem f_add_assoc (a b c : F) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := OrderedField.add_assoc a b c
theorem f_zero_add (a : F) : fAdd fZero a = a := OrderedField.zero_add a
theorem f_add_left_neg (a : F) : fAdd (fNeg a) a = fZero := OrderedField.add_left_neg a
theorem f_mul_comm (a b : F) : fMul a b = fMul b a := OrderedField.mul_comm a b
theorem f_mul_assoc (a b c : F) : fMul (fMul a b) c = fMul a (fMul b c) := OrderedField.mul_assoc a b c
theorem f_one_mul (a : F) : fMul fOne a = a := OrderedField.one_mul a
theorem f_left_distrib (a b c : F) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := OrderedField.left_distrib a b c
theorem f_zero_ne_one : (fZero : F) ≠ fOne := OrderedField.zero_ne_one
theorem f_mul_inv_cancel {a : F} (ha : a ≠ fZero) : fMul a (fInv a) = fOne := OrderedField.mul_inv_cancel a ha
theorem f_le_refl (a : F) : fLe a a := OrderedField.le_refl a
theorem f_le_trans {a b c : F} (h1 : fLe a b) (h2 : fLe b c) : fLe a c := OrderedField.le_trans a b c h1 h2
theorem f_le_antisymm {a b : F} (h1 : fLe a b) (h2 : fLe b a) : a = b := OrderedField.le_antisymm a b h1 h2
theorem f_le_total (a b : F) : fLe a b ∨ fLe b a := OrderedField.le_total a b
theorem f_add_le_add_left {a b : F} (c : F) (h : fLe a b) : fLe (fAdd c a) (fAdd c b) := OrderedField.add_le_add_left a b c h
theorem f_mul_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) : fLe fZero (fMul a b) := OrderedField.mul_nonneg a b ha hb
theorem f_sub_def (a b : F) : fSub a b = fAdd a (fNeg b) := rfl
theorem f_div_def (a b : F) : fDiv a b = fMul a (fInv b) := rfl

theorem f_add_zero (a : F) : fAdd a fZero = a := by rw [f_add_comm, f_zero_add]
theorem f_add_right_neg (a : F) : fAdd a (fNeg a) = fZero := by rw [f_add_comm, f_add_left_neg]
theorem f_mul_one (a : F) : fMul a fOne = a := by rw [f_mul_comm, f_one_mul]

theorem f_right_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem f_add_left_cancel {a b c : F} (h : fAdd c a = fAdd c b) : a = b := by
  have h1 := congrArg (fAdd (fNeg c)) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem f_mul_zero (a : F) : fMul a fZero = fZero := by
  apply f_add_left_cancel (c := fMul a fZero)
  rw [← f_left_distrib, f_zero_add, f_add_zero]

theorem f_zero_mul (a : F) : fMul fZero a = fZero := by rw [f_mul_comm, f_mul_zero]

theorem f_neg_neg (a : F) : fNeg (fNeg a) = a := by
  apply f_add_left_cancel (c := fNeg a)
  rw [f_add_right_neg, f_add_left_neg]

theorem f_neg_zero : fNeg (fZero : F) = fZero := by
  apply f_add_left_cancel (c := (fZero : F))
  rw [f_add_right_neg, f_add_zero]

theorem f_neg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  apply f_add_left_cancel (c := fMul a b)
  rw [← f_right_distrib, f_add_right_neg, f_zero_mul, f_add_right_neg]

theorem f_mul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  rw [f_mul_comm, f_neg_mul, f_mul_comm]

theorem f_neg_add (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply f_add_left_cancel (c := fAdd a b)
  rw [f_add_right_neg, f_add_assoc, ← f_add_assoc b (fNeg a), f_add_comm b (fNeg a),
      f_add_assoc (fNeg a), f_add_right_neg, f_add_zero, f_add_right_neg]

theorem f_sub_self (a : F) : fSub a a = fZero := f_add_right_neg a

theorem f_sub_zero (a : F) : fSub a fZero = a := by
  rw [f_sub_def, f_neg_zero, f_add_zero]

theorem f_sub_add_cancel (a b : F) : fAdd (fSub a b) b = a := by
  rw [f_sub_def, f_add_assoc, f_add_left_neg, f_add_zero]

theorem f_add_sub_cancel (a b : F) : fSub (fAdd a b) b = a := by
  rw [f_sub_def, f_add_assoc, f_add_right_neg, f_add_zero]

theorem f_le_of_lt {a b : F} (h : fLt a b) : fLe a b := h.1
theorem f_lt_irrefl (a : F) : ¬ fLt a a := fun h => h.2 rfl

theorem f_lt_trans {a b c : F} (h1 : fLt a b) (h2 : fLt b c) : fLt a c :=
  ⟨f_le_trans h1.1 h2.1, fun heq => by subst heq; exact h1.2 (f_le_antisymm h1.1 h2.1)⟩

theorem f_le_lt_trans {a b c : F} (h1 : fLe a b) (h2 : fLt b c) : fLt a c :=
  ⟨f_le_trans h1 h2.1, fun heq => by subst heq; exact h2.2 (f_le_antisymm h2.1 h1)⟩

theorem f_lt_le_trans {a b c : F} (h1 : fLt a b) (h2 : fLe b c) : fLt a c :=
  ⟨f_le_trans h1.1 h2, fun heq => by subst heq; exact h1.2 (f_le_antisymm h1.1 h2)⟩

theorem f_add_le_add_right {a b : F} (c : F) (h : fLe a b) : fLe (fAdd a c) (fAdd b c) := by
  rw [f_add_comm a c, f_add_comm b c]; exact f_add_le_add_left c h

theorem f_add_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) : fLe (fAdd a c) (fAdd b d) :=
  f_le_trans (f_add_le_add_right c h1) (f_add_le_add_left b h2)

theorem f_add_lt_add_left {a b : F} (c : F) (h : fLt a b) : fLt (fAdd c a) (fAdd c b) :=
  ⟨f_add_le_add_left c h.1, fun heq => h.2 (f_add_left_cancel heq)⟩

theorem f_add_lt_add_right {a b : F} (c : F) (h : fLt a b) : fLt (fAdd a c) (fAdd b c) := by
  have h1 := f_add_lt_add_left c h
  rw [f_add_comm c a, f_add_comm c b] at h1; exact h1

theorem f_sub_nonneg_of_le {a b : F} (h : fLe a b) : fLe fZero (fSub b a) := by
  have h1 := f_add_le_add_right (fNeg a) h; rw [f_add_right_neg] at h1; exact h1

theorem f_sub_pos_of_lt {a b : F} (h : fLt a b) : fLt fZero (fSub b a) := by
  have h1 := f_add_lt_add_right (fNeg a) h; rw [f_add_right_neg] at h1; exact h1

theorem f_le_of_sub_nonneg {a b : F} (h : fLe fZero (fSub b a)) : fLe a b := by
  have h1 := f_add_le_add_right a h; rw [f_zero_add, f_sub_add_cancel] at h1; exact h1

theorem f_lt_of_sub_pos {a b : F} (h : fLt fZero (fSub b a)) : fLt a b := by
  have h1 := f_add_lt_add_right a h; rw [f_zero_add, f_sub_add_cancel] at h1; exact h1

theorem f_neg_le_neg {a b : F} (h : fLe a b) : fLe (fNeg b) (fNeg a) := by
  have h1 := f_add_le_add_left (fAdd (fNeg a) (fNeg b)) h
  have hL : fAdd (fAdd (fNeg a) (fNeg b)) a = fNeg b := by
    rw [f_add_comm (fNeg a) (fNeg b), f_add_assoc, f_add_left_neg, f_add_zero]
  have hR : fAdd (fAdd (fNeg a) (fNeg b)) b = fNeg a := by
    rw [f_add_assoc, f_add_left_neg, f_add_zero]
  rw [hL, hR] at h1; exact h1

theorem f_neg_nonpos_of_nonneg {a : F} (h : fLe fZero a) : fLe (fNeg a) fZero := by
  have h1 := f_neg_le_neg h; rw [f_neg_zero] at h1; exact h1

theorem f_neg_nonneg_of_nonpos {a : F} (h : fLe a fZero) : fLe fZero (fNeg a) := by
  have h1 := f_neg_le_neg h; rw [f_neg_zero] at h1; exact h1

theorem f_sub_le_sub {a b c d : F} (h1 : fLe a b) (h2 : fLe d c) : fLe (fSub a c) (fSub b d) :=
  f_add_le_add h1 (f_neg_le_neg h2)

/-- Headline 1: Squares are nonnegative in any ordered field. -/
theorem f_sq_nonneg (a : F) : fLe fZero (fMul a a) := by
  rcases f_le_total fZero a with h | h
  · exact f_mul_nonneg h h
  · have hneg := f_neg_nonneg_of_nonpos h
    have hm := f_mul_nonneg hneg hneg
    rw [f_neg_mul, f_mul_neg, f_neg_neg] at hm; exact hm

theorem f_zero_lt_one : fLt (fZero : F) fOne := by
  refine ⟨?_, f_zero_ne_one⟩
  have h := f_sq_nonneg (fOne : F); rw [f_mul_one] at h; exact h

theorem f_zero_le_one : fLe (fZero : F) fOne := f_zero_lt_one.1

theorem f_pos_add_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fAdd a b) := by
  have h1 := f_add_lt_add_left a hb; rw [f_add_zero] at h1; exact f_lt_trans ha h1

theorem f_pos_add_nonneg {a b : F} (ha : fLt fZero a) (hb : fLe fZero b) : fLt fZero (fAdd a b) := by
  have h1 := f_add_le_add_left a hb; rw [f_add_zero] at h1; exact f_lt_le_trans ha h1

theorem f_nonneg_add_pos {a b : F} (ha : fLe fZero a) (hb : fLt fZero b) : fLt fZero (fAdd a b) := by
  rw [f_add_comm]; exact f_pos_add_nonneg hb ha

theorem f_two_pos : fLt (fZero : F) fTwo := f_pos_add_pos f_zero_lt_one f_zero_lt_one
theorem f_three_pos : fLt (fZero : F) fThree := f_pos_add_pos f_two_pos f_zero_lt_one
theorem f_four_pos : fLt (fZero : F) fFour := f_pos_add_pos f_two_pos f_two_pos
theorem f_eight_pos : fLt (fZero : F) fEight := f_pos_add_pos f_four_pos f_four_pos
theorem f_sixteen_pos : fLt (fZero : F) fSixteen := f_pos_add_pos f_eight_pos f_eight_pos

theorem f_mul_le_mul_of_nonneg_left {a b c : F} (hc : fLe fZero c) (h : fLe a b) :
    fLe (fMul c a) (fMul c b) := by
  have hm := f_mul_nonneg hc (f_sub_nonneg_of_le h)
  rw [f_sub_def, f_left_distrib, f_mul_neg] at hm
  exact f_le_of_sub_nonneg hm

theorem f_mul_le_mul_of_nonneg_right {a b c : F} (hc : fLe fZero c) (h : fLe a b) :
    fLe (fMul a c) (fMul b c) := by
  rw [f_mul_comm a c, f_mul_comm b c]; exact f_mul_le_mul_of_nonneg_left hc h

theorem f_mul_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fMul a b) := by
  refine ⟨f_mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have ha0 : a ≠ fZero := fun h => ha.2 h.symm
  have hb0 : b ≠ fZero := fun h => hb.2 h.symm
  have h1 : fMul (fInv a) (fMul a b) = fZero := by rw [← heq, f_mul_zero]
  rw [← f_mul_assoc, f_mul_comm (fInv a) a, f_mul_inv_cancel ha0, f_one_mul] at h1
  exact hb0 h1

theorem f_mul_lt_mul_of_pos_left {a b c : F} (hc : fLt fZero c) (h : fLt a b) :
    fLt (fMul c a) (fMul c b) := by
  refine ⟨f_mul_le_mul_of_nonneg_left hc.1 h.1, ?_⟩
  intro heq
  have hc0 : c ≠ fZero := fun h0 => hc.2 h0.symm
  have h1 := congrArg (fMul (fInv c)) heq
  rw [← f_mul_assoc, ← f_mul_assoc, f_mul_comm (fInv c) c, f_mul_inv_cancel hc0, f_one_mul, f_one_mul] at h1
  exact h.2 h1

theorem f_mul_lt_mul_of_pos_right {a b c : F} (hc : fLt fZero c) (h : fLt a b) :
    fLt (fMul a c) (fMul b c) := by
  have h1 := f_mul_lt_mul_of_pos_left hc h
  rw [f_mul_comm c a, f_mul_comm c b] at h1; exact h1

/-- Headline 2: Positivity of multiplicative inverse. -/
theorem f_inv_pos {a : F} (ha : fLt fZero a) : fLt fZero (fInv a) := by
  have ha0 : a ≠ fZero := fun h => ha.2 h.symm
  rcases f_le_total fZero (fInv a) with hle | hge
  · refine ⟨hle, ?_⟩
    intro heq
    have hmul := f_mul_inv_cancel ha0
    rw [← heq, f_mul_zero] at hmul; exact f_zero_ne_one hmul
  · exfalso
    have hm := f_mul_nonneg ha.1 (f_neg_nonneg_of_nonpos hge)
    rw [f_mul_neg, f_mul_inv_cancel ha0] at hm
    have h1 := f_add_le_add_right fOne hm
    rw [f_zero_add, f_add_left_neg] at h1
    exact f_zero_lt_one.2 (f_le_antisymm f_zero_le_one h1)

/-- Headline 3: Antitonicity of multiplicative inverse on positive elements. -/
theorem f_inv_le_inv {a b : F} (ha : fLt fZero a) (h : fLe a b) : fLe (fInv b) (fInv a) := by
  have hb : fLt fZero b := f_lt_le_trans ha h
  have ha0 : a ≠ fZero := fun h0 => ha.2 h0.symm
  have hb0 : b ≠ fZero := fun h0 => hb.2 h0.symm
  have hm := f_mul_le_mul_of_nonneg_right (f_mul_pos (f_inv_pos ha) (f_inv_pos hb)).1 h
  have hL : fMul a (fMul (fInv a) (fInv b)) = fInv b := by
    rw [← f_mul_assoc, f_mul_inv_cancel ha0, f_one_mul]
  have hR : fMul b (fMul (fInv a) (fInv b)) = fInv a := by
    rw [f_mul_comm (fInv a) (fInv b), ← f_mul_assoc, f_mul_inv_cancel hb0, f_one_mul]
  rw [hL, hR] at hm; exact hm

theorem f_div_le_div_of_nonneg_left {c a b : F} (hc : fLe fZero c) (ha : fLt fZero a) (h : fLe a b) :
    fLe (fDiv c b) (fDiv c a) := f_mul_le_mul_of_nonneg_left hc (f_inv_le_inv ha h)

theorem f_div_le_div_of_pos_right {a b c : F} (hc : fLt fZero c) (h : fLe a b) :
    fLe (fDiv a c) (fDiv b c) := f_mul_le_mul_of_nonneg_right (f_inv_pos hc).1 h

theorem f_div_pos {a b : F} (ha : fLt fZero a) (hb : fLt fZero b) : fLt fZero (fDiv a b) :=
  f_mul_pos ha (f_inv_pos hb)

theorem f_div_nonneg {a b : F} (ha : fLe fZero a) (hb : fLt fZero b) : fLe fZero (fDiv a b) :=
  f_mul_nonneg ha (f_inv_pos hb).1

theorem f_div_mul_cancel {a b : F} (hb : b ≠ fZero) : fMul (fDiv a b) b = a := by
  rw [f_div_def, f_mul_assoc, f_mul_comm (fInv b) b, f_mul_inv_cancel hb, f_mul_one]

theorem f_mul_div_cancel {a b : F} (hb : b ≠ fZero) : fDiv (fMul a b) b = a := by
  rw [f_div_def, f_mul_assoc, f_mul_inv_cancel hb, f_mul_one]

theorem f_inv_one : fInv (fOne : F) = fOne := by
  have hm := f_mul_inv_cancel (fun h0 => f_zero_ne_one (F := F) h0.symm)
  rw [f_one_mul] at hm; exact hm

theorem f_inv_mul {a b : F} (ha : a ≠ fZero) (hb : b ≠ fZero) :
    fInv (fMul a b) = fMul (fInv a) (fInv b) := by
  have hab : fMul a b ≠ fZero := by
    intro h
    have h1 : fMul (fInv a) (fMul a b) = fZero := by rw [h, f_mul_zero]
    rw [← f_mul_assoc, f_mul_comm (fInv a) a, f_mul_inv_cancel ha, f_one_mul] at h1
    exact hb h1
  have hL : fMul (fMul a b) (fInv (fMul a b)) = fOne := f_mul_inv_cancel hab
  have hR : fMul (fMul a b) (fMul (fInv a) (fInv b)) = fOne := by
    rw [f_mul_assoc a b, ← f_mul_assoc b (fInv a), f_mul_comm b (fInv a),
        f_mul_assoc (fInv a) b, ← f_mul_assoc a (fInv a), f_mul_inv_cancel ha,
        f_one_mul, f_mul_inv_cancel hb]
  have hmul : fMul (fInv (fMul a b)) (fMul (fMul a b) (fInv (fMul a b))) =
              fMul (fInv (fMul a b)) (fMul (fMul a b) (fMul (fInv a) (fInv b))) := by rw [hL, hR]
  have hcancel : ∀ x : F, fMul (fInv (fMul a b)) (fMul (fMul a b) x) = x := fun x => by
    rw [← f_mul_assoc, f_mul_comm (fInv (fMul a b)) (fMul a b), f_mul_inv_cancel hab, f_one_mul]
  rw [hcancel, hcancel] at hmul; exact hmul

/-- Headline 4: AM-GM / square comparison 2ab <= a^2 + b^2. -/
theorem f_two_mul_le_sq_add_sq (a b : F) : fLe (fMul fTwo (fMul a b)) (fAdd (fMul a a) (fMul b b)) := by
  have hsq : fLe fZero (fMul (fSub a b) (fSub a b)) := f_sq_nonneg (fSub a b)
  have hexp : fMul (fSub a b) (fSub a b) = fSub (fAdd (fMul a a) (fMul b b)) (fMul fTwo (fMul a b)) := by
    calc fMul (fSub a b) (fSub a b)
        = fAdd (fMul a (fSub a b)) (fMul (fNeg b) (fSub a b)) := f_right_distrib a (fNeg b) (fSub a b)
      _ = fAdd (fAdd (fMul a a) (fMul a (fNeg b))) (fAdd (fMul (fNeg b) a) (fMul (fNeg b) (fNeg b))) := by
          rw [f_sub_def, f_left_distrib, f_left_distrib]
      _ = fAdd (fAdd (fMul a a) (fNeg (fMul a b))) (fAdd (fNeg (fMul a b)) (fMul b b)) := by
          rw [f_mul_neg, f_neg_mul, f_mul_comm b a, f_neg_mul, f_mul_neg, f_neg_neg]
      _ = fSub (fAdd (fMul a a) (fMul b b)) (fMul fTwo (fMul a b)) := by
          have h2 : fMul fTwo (fMul a b) = fAdd (fMul a b) (fMul a b) := by
            unfold fTwo; rw [f_right_distrib, f_one_mul]
          rw [h2, f_sub_def, f_neg_add, f_add_assoc (fMul a a),
              f_add_comm (fNeg (fMul a b)) (fMul b b),
              ← f_add_assoc (fNeg (fMul a b)) (fMul b b),
              f_add_comm (fNeg (fMul a b)) (fMul b b),
              f_add_assoc (fMul b b), ← f_add_assoc (fMul a a)]
  rw [hexp] at hsq; exact f_le_of_sub_nonneg hsq

/-- Headline 5: Power positivity for nonnegative exponents. -/
theorem f_pow_pos {a : F} (ha : fLt fZero a) : ∀ n : Nat, fLt fZero (fPow a n)
  | 0 => f_zero_lt_one
  | n + 1 => f_mul_pos (f_pow_pos ha n) ha

/-- Headline 6: Power monotonicity on nonnegative elements. -/
theorem f_pow_le_pow {a b : F} (ha : fLe fZero a) (h : fLe a b) : ∀ n : Nat, fLe (fPow a n) (fPow b n)
  | 0 => f_le_refl fOne
  | n + 1 => by
    have hb := f_le_trans ha h
    have ih := f_pow_le_pow ha h n
    have hpan : fLe fZero (fPow a n) := by
      clear ih h; induction n with
      | zero => exact f_zero_le_one
      | succ k hk => exact f_mul_nonneg hk ha
    exact f_le_trans (f_mul_le_mul_of_nonneg_left hpan h) (f_mul_le_mul_of_nonneg_right hb ih)

theorem f_pow_mul_inv_pow {a : F} (ha : a ≠ fZero) : ∀ n : Nat, fMul (fPow a n) (fPow (fInv a) n) = fOne
  | 0 => f_one_mul fOne
  | n + 1 => by
    have ih := f_pow_mul_inv_pow ha n
    change fMul (fMul (fPow a n) a) (fMul (fPow (fInv a) n) (fInv a)) = fOne
    rw [f_mul_assoc (fPow a n) a, ← f_mul_assoc a (fPow (fInv a) n),
        f_mul_comm a (fPow (fInv a) n), f_mul_assoc (fPow (fInv a) n) a,
        ← f_mul_assoc (fPow a n) (fPow (fInv a) n), ih, f_one_mul, f_mul_inv_cancel ha]

theorem f_pow_add (a : F) (m : Nat) : ∀ n : Nat, fPow a (m + n) = fMul (fPow a m) (fPow a n)
  | 0 => by simp [fPow, f_mul_one]
  | n + 1 => by
    change fMul (fPow a (m + n)) a = fMul (fPow a m) (fMul (fPow a n) a)
    rw [f_pow_add a m n, f_mul_assoc]

theorem f_pow_le_one_of_le_one {a : F} (ha0 : fLe fZero a) (ha1 : fLe a fOne) :
    ∀ n : Nat, fLe (fPow a n) fOne
  | 0 => f_le_refl fOne
  | n + 1 => by
    have ih := f_pow_le_one_of_le_one ha0 ha1 n
    have h1 := f_mul_le_mul_of_nonneg_right ha0 ih
    rw [f_one_mul] at h1; exact f_le_trans h1 ha1

theorem f_pow_antitone_of_le_one {a : F} (ha0 : fLe fZero a) (ha1 : fLe a fOne) (n : Nat) :
    fLe (fPow a (n + 1)) (fPow a n) := by
  have hpn : fLe fZero (fPow a n) := by
    induction n with | zero => exact f_zero_le_one | succ k hk => exact f_mul_nonneg hk ha0
  have h1 := f_mul_le_mul_of_nonneg_left hpn ha1; rw [f_mul_one] at h1; exact h1

theorem f_pow_antitone_le {a : F} (ha0 : fLe fZero a) (ha1 : fLe a fOne) {m n : Nat} (h : m ≤ n) :
    fLe (fPow a n) (fPow a m) := by
  induction h with
  | refl => exact f_le_refl _
  | @step k _ ih => exact f_le_trans (f_pow_antitone_of_le_one ha0 ha1 k) ih

theorem f_nat_pos : ∀ n : Nat, fLt (fZero : F) (fNat (n + 1))
  | 0 => by change fLt fZero (fAdd fZero fOne); rw [f_zero_add]; exact f_zero_lt_one
  | n + 1 => f_pos_add_pos (f_nat_pos n) f_zero_lt_one

end FieldOps

/-- Ordered field equipped with abstract logarithm satisfying standard analytical axioms. -/
class ExpLogField (F : Type) extends OrderedField F where
  ln : F → F
  ln_one : ln fOne = fZero
  ln_mul : ∀ a b, fLt fZero a → fLt fZero b → ln (fMul a b) = fAdd (ln a) (ln b)
  ln_le_sub_one : ∀ x, fLt fZero x → fLe (ln x) (fSub x fOne)
  ln_mono : ∀ a b, fLt fZero a → fLe a b → fLe (ln a) (ln b)
  ln_strict_mono : ∀ a b, fLt fZero a → fLt a b → fLt (ln a) (ln b)

section ExpLogLemmas

variable {F : Type} [ExpLogField F]

/-- Headline 7: Inverse logarithm identity ln(1/x) = -ln(x). -/
theorem el_ln_inv {x : F} (hx : fLt fZero x) : ExpLogField.ln (fInv x) = fNeg (ExpLogField.ln x) := by
  have hix := f_inv_pos hx
  have hx0 : x ≠ fZero := fun h => hx.2 h.symm
  apply f_add_left_cancel (c := ExpLogField.ln x)
  rw [← ExpLogField.ln_mul x (fInv x) hx hix, f_mul_inv_cancel hx0, ExpLogField.ln_one, f_add_right_neg]

/-- Headline 8: Lower bound 1 - 1/x <= ln(x) for x > 0. -/
theorem el_one_sub_inv_le_ln {x : F} (hx : fLt fZero x) :
    fLe (fSub fOne (fInv x)) (ExpLogField.ln x) := by
  have h := ExpLogField.ln_le_sub_one (fInv x) (f_inv_pos hx)
  rw [el_ln_inv hx] at h
  have hneg := f_neg_le_neg h
  rw [f_neg_neg] at hneg
  have heq : fNeg (fSub (fInv x) fOne) = fSub fOne (fInv x) := by
    rw [f_sub_def, f_neg_add, f_neg_neg, f_add_comm]
  rw [heq] at hneg; exact hneg

theorem el_ln_nonneg_of_ge_one {x : F} (hx : fLe fOne x) : fLe fZero (ExpLogField.ln x) := by
  have h := ExpLogField.ln_mono fOne x f_zero_lt_one hx; rw [ExpLogField.ln_one] at h; exact h

theorem el_ln_pos_of_gt_one {x : F} (hx : fLt fOne x) : fLt fZero (ExpLogField.ln x) := by
  have h := ExpLogField.ln_strict_mono fOne x f_zero_lt_one hx; rw [ExpLogField.ln_one] at h; exact h

theorem el_ln_pow {x : F} (hx : fLt fZero x) : ∀ n : Nat,
    ExpLogField.ln (fPow x n) = fMul (fNat n) (ExpLogField.ln x)
  | 0 => by change ExpLogField.ln fOne = fMul fZero (ExpLogField.ln x); rw [ExpLogField.ln_one, f_zero_mul]
  | n + 1 => by
    change ExpLogField.ln (fMul (fPow x n) x) = fMul (fAdd (fNat n) fOne) (ExpLogField.ln x)
    rw [ExpLogField.ln_mul (fPow x n) x (f_pow_pos hx n) hx, el_ln_pow hx n, f_right_distrib, f_one_mul]

end ExpLogLemmas

end OCM
