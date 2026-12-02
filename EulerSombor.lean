/-!
# Euler-Sombor Index of Chemical Graphs (FORM-20953)

Pure Lean 4 v4.36.0 core formalization (zero external imports, zero `sorry`,
zero `admit`, zero `native_decide`, standard axioms only).
-/

set_option linter.unusedVariables false

/-! ## Section 1: Ordered Commutative Ring and Exact Radical Arithmetic -/

class OrderedCommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_lt_one : lt zero one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ a b : R, le a b → ∀ c : R, le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)

namespace OCR

section RingOps

variable {R : Type} [O : OrderedCommRing R]

scoped instance : Zero R := ⟨O.zero⟩
scoped instance : One R := ⟨O.one⟩
scoped instance : Add R := ⟨O.add⟩
scoped instance : Neg R := ⟨O.neg⟩
scoped instance : Sub R := ⟨fun a b => O.add a (O.neg b)⟩
scoped instance : Mul R := ⟨O.mul⟩
scoped instance : LE R := ⟨O.le⟩
scoped instance : LT R := ⟨O.lt⟩

def ofNat : Nat → R
  | 0 => 0
  | n + 1 => ofNat n + 1

def ofInt (z : Int) : R :=
  if 0 ≤ z then ofNat z.toNat else -(ofNat (-z).toNat)

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := O.add_assoc a b c
theorem add_comm (a b : R) : a + b = b + a := O.add_comm a b
theorem zero_add (a : R) : 0 + a = a := O.zero_add a
theorem neg_add_cancel (a : R) : -a + a = 0 := O.neg_add_cancel a
theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := O.mul_assoc a b c
theorem mul_comm (a b : R) : a * b = b * a := O.mul_comm a b
theorem one_mul (a : R) : 1 * a = a := O.one_mul a
theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := O.left_distrib a b c

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]
theorem add_neg_cancel (a : R) : a + (-a) = 0 := by rw [add_comm, neg_add_cancel]
theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h1 : a * 0 + a * 0 = a * 0 := by rw [← left_distrib, add_zero]
  have h2 := congrArg (fun x => x + (-(a * 0))) h1
  change (a * 0 + a * 0) + (-(a * 0)) = a * 0 + (-(a * 0)) at h2
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  have h2 := congrArg (fun x => x + (-(a * b))) h
  change ((-a) * b + a * b) + (-(a * b)) = 0 + (-(a * b)) at h2
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : -(-a) + (-a) = 0 := neg_add_cancel (-a)
  have h2 := congrArg (fun x => x + a) h
  change (-(-a) + (-a)) + a = 0 + a at h2
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
  exact h2

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (fun x => -(a + b) + x) h
  change -(a + b) + ((a + b) + ((-a) + (-b))) = -(a + b) + 0 at h2
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_zero : -(0 : R) = 0 := by
  have h := neg_add_cancel (0 : R)
  rw [add_zero] at h
  exact h

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (O.lt_iff_le_not_le a b).mp h |>.1
theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := (O.lt_iff_le_not_le a b).mp h |>.2

theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  (O.lt_iff_le_not_le a b).mpr ⟨hle, fun hba => hne (O.le_antisymm a b hle hba)⟩

theorem lt_trans {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  (O.lt_iff_le_not_le a c).mpr
    ⟨O.le_trans a b c (le_of_lt hab) (le_of_lt hbc),
     fun hca => not_le_of_lt hab (O.le_trans b c a (le_of_lt hbc) hca)⟩

theorem lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c :=
  (O.lt_iff_le_not_le a c).mpr
    ⟨O.le_trans a b c (le_of_lt hab) hbc,
     fun hca => not_le_of_lt hab (O.le_trans b c a hbc hca)⟩

theorem lt_of_le_of_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c :=
  (O.lt_iff_le_not_le a c).mpr
    ⟨O.le_trans a b c hab (le_of_lt hbc),
     fun hca => not_le_of_lt hbc (O.le_trans c a b hca hab)⟩

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact O.add_le_add_left a b h c

theorem add_le_add {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  O.le_trans (a + c) (b + c) (b + d) (add_le_add_right hab c) (O.add_le_add_left c d hcd b)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  change O.lt (O.add c a) (O.add c b)
  rw [O.lt_iff_le_not_le]
  refine ⟨O.add_le_add_left a b (le_of_lt h) c, fun hle => ?_⟩
  have h1 : (-c) + (c + b) ≤ (-c) + (c + a) := O.add_le_add_left (c + b) (c + a) hle (-c)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact not_le_of_lt h h1

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (hab : a ≤ b) (hcd : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right hab c) (add_lt_add_left hcd b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (hab : a < b) (hcd : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right hab c) (O.add_le_add_left c d hcd b)

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := add_le_add_right h (-a)
  rw [add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 : 0 + a ≤ (b + (-a)) + a := add_le_add_right h a
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by
  have h1 : a + (-a) < b + (-a) := add_lt_add_right h (-a)
  rw [add_neg_cancel] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : 0 < b - a) : a < b := by
  have h1 : 0 + a < (b + (-a)) + a := add_lt_add_right h a
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hm : 0 ≤ c * (b + (-a)) := O.mul_nonneg c (b - a) hc (sub_nonneg_of_le hab)
  rw [left_distrib, mul_neg] at hm
  exact le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem pos_sq_lt {a b : R} (ha : 0 ≤ a) (hb : 0 < b) (hsq : a * a < b * b) : a < b := by
  change O.lt a b
  rw [O.lt_iff_le_not_le]
  refine ⟨?_, fun hba => ?_⟩
  · cases O.le_total a b with
    | inl h => exact h
    | inr hba =>
      have h1 := mul_le_mul_of_nonneg_right ha hba
      have h2 := mul_le_mul_of_nonneg_left (le_of_lt hb) hba
      exact False.elim (not_le_of_lt hsq (O.le_trans (b * b) (b * a) (a * a) h2 h1))
  · have h1 := mul_le_mul_of_nonneg_right ha hba
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt hb) hba
    exact not_le_of_lt hsq (O.le_trans (b * b) (b * a) (a * a) h2 h1)

theorem ofNat_succ (n : Nat) : ofNat (R := R) (n + 1) = ofNat n + 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = ofNat m + ofNat n := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    have h : m + (k + 1) = (m + k) + 1 := Nat.add_assoc m k 1 |>.symm
    rw [h, ofNat_succ, ih, ofNat_succ, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = ofNat m * ofNat n := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, left_distrib, mul_one]

theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := by
  induction n with
  | zero => exact O.le_refl 0
  | succ k ih =>
    rw [ofNat_succ]
    have h := add_le_add ih (le_of_lt O.zero_lt_one)
    rw [zero_add] at h
    exact h

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [ofNat_succ]
    have h := add_lt_add_of_le_of_lt (ofNat_nonneg k) O.zero_lt_one
    rw [zero_add] at h
    exact h

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat (R := R) m < ofNat n := by
  obtain ⟨k, hk⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
  rw [hk, ofNat_add]
  have hpos : (0 : R) < ofNat (k + 1) := ofNat_pos (Nat.succ_pos k)
  have h0 := add_lt_add_left hpos (ofNat (R := R) m)
  rw [add_zero] at h0
  exact h0

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat (R := R) m ≤ ofNat n := by
  by_cases heq : m = n
  · subst heq; exact O.le_refl _
  · exact le_of_lt (ofNat_lt_ofNat (by omega))

theorem ofInt_ofNat (n : Nat) : ofInt (R := R) (n : Int) = ofNat n := by
  unfold ofInt
  have h : (0 : Int) ≤ (n : Int) := by omega
  simp [h]

theorem ofInt_neg (a : Int) : ofInt (R := R) (-a) = -(ofInt a) := by
  unfold ofInt
  by_cases h0 : a = 0
  · subst h0; simp [ofNat, neg_zero]
  · by_cases hp : 0 ≤ a
    · have hn : ¬ (0 ≤ -a) := by omega
      split
      · contradiction
      · simp [Int.neg_neg]
    · have hp2 : 0 ≤ -a := by omega
      split
      · simp [neg_neg]
      · contradiction

theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = ofInt a + ofInt b := by
  have h_pos_add : ∀ x y : Int, 0 ≤ x → 0 ≤ y → ofInt (R := R) (x + y) = ofInt x + ofInt y := by
    intro x y hx hy
    have hxy : 0 ≤ x + y := by omega
    unfold ofInt
    simp [hxy, hx, hy]
    have htn : (x + y).toNat = x.toNat + y.toNat := by omega
    rw [htn, ofNat_add]
  have h_sub : ∀ x y : Int, 0 ≤ x → 0 ≤ y → ofInt (R := R) (x - y) = ofInt x + -(ofInt y) := by
    intro x y hx hy
    by_cases hxy : y ≤ x
    · have hd : 0 ≤ x - y := by omega
      have h1 := h_pos_add (x - y) y hd hy
      have hsum : (x - y) + y = x := by omega
      rw [hsum] at h1
      have h2 := congrArg (fun z => z + -(ofInt (R := R) y)) h1.symm
      rw [add_assoc, add_neg_cancel, add_zero] at h2
      exact h2
    · have hd : 0 ≤ y - x := by omega
      have h1 := h_pos_add (y - x) x hd hx
      have hsum : (y - x) + x = y := by omega
      rw [hsum] at h1
      have hneg : ofInt (R := R) (x - y) = -(ofInt (y - x)) := by
        have : x - y = -(y - x) := by omega
        rw [this, ofInt_neg]
      rw [hneg]
      have h2 := congrArg (fun z => -(ofInt (R := R) (y - x)) + z + -(ofInt (R := R) y)) h1.symm
      rw [← add_assoc (-(ofInt (R := R) (y - x))) (ofInt (R := R) (y - x)) (ofInt (R := R) x),
          neg_add_cancel, zero_add,
          add_assoc (-(ofInt (R := R) (y - x))) (ofInt (R := R) y) (-(ofInt (R := R) y)),
          add_neg_cancel, add_zero] at h2
      exact h2.symm
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact h_pos_add a b ha hb
  · have hnb : 0 ≤ -b := by omega
    have h1 := h_sub a (-b) ha hnb
    have heq : a - (-b) = a + b := by omega
    rw [heq, ofInt_neg, neg_neg] at h1
    exact h1
  · have hna : 0 ≤ -a := by omega
    have h1 := h_sub b (-a) hb hna
    have heq : b - (-a) = a + b := by omega
    rw [heq, ofInt_neg, neg_neg, add_comm] at h1
    exact h1
  · have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have h1 := h_pos_add (-a) (-b) hna hnb
    have heq : -a + -b = -(a + b) := by omega
    rw [heq, ofInt_neg, ofInt_neg, ofInt_neg, ← neg_add] at h1
    have h2 := congrArg (fun z => -z) h1
    rw [neg_neg, neg_neg] at h2
    exact h2

theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = ofInt a * ofInt b := by
  have h_pos_mul : ∀ x y : Int, 0 ≤ x → 0 ≤ y → ofInt (R := R) (x * y) = ofInt x * ofInt y := by
    intro x y hx hy
    have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    unfold ofInt
    simp [hxy, hx, hy]
    have htn : (x * y).toNat = x.toNat * y.toNat := by
      have h1 : x = (x.toNat : Int) := by omega
      have h2 : y = (y.toNat : Int) := by omega
      rw [h1, h2]
      have h3 : ((x.toNat : Int) * (y.toNat : Int)) = ((x.toNat * y.toNat : Nat) : Int) := rfl
      rw [h3]
      exact Int.toNat_natCast (x.toNat * y.toNat)
    rw [htn, ofNat_mul]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact h_pos_mul a b ha hb
  · have hnb : 0 ≤ -b := by omega
    have h1 := h_pos_mul a (-b) ha hnb
    rw [Int.mul_neg, ofInt_neg, ofInt_neg, mul_neg] at h1
    have h2 := congrArg (fun z => -z) h1
    rw [neg_neg, neg_neg] at h2
    exact h2
  · have hna : 0 ≤ -a := by omega
    have h1 := h_pos_mul (-a) b hna hb
    rw [Int.neg_mul, ofInt_neg, ofInt_neg, neg_mul] at h1
    have h2 := congrArg (fun z => -z) h1
    rw [neg_neg, neg_neg] at h2
    exact h2
  · have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have h1 := h_pos_mul (-a) (-b) hna hnb
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, ofInt_neg, ofInt_neg, neg_mul, mul_neg, neg_neg] at h1
    exact h1

theorem ofInt_lt_ofInt {a b : Int} (h : a < b) : ofInt (R := R) a < ofInt b := by
  have hd : 0 ≤ b - a := by omega
  have hpos_nat : 0 < (b - a).toNat := by omega
  have h1 : ofInt (R := R) (b - a) = ofNat (b - a).toNat := by
    unfold ofInt; split; rfl; omega
  have h2 : ofInt (R := R) (b - a) = ofInt b - ofInt a := by
    have : b - a = b + (-a) := rfl
    rw [this, ofInt_add, ofInt_neg]; rfl
  rw [h2] at h1
  apply lt_of_sub_pos
  rw [h1]
  exact ofNat_pos hpos_nat

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : ofInt (R := R) a ≤ ofInt b := by
  by_cases heq : a = b
  · subst heq; exact O.le_refl _
  · exact le_of_lt (ofInt_lt_ofInt (by omega))

theorem ofNat_succ_mul_pos (k : Nat) {x : R} (hx : 0 < x) : 0 < ofNat (k + 1) * x := by
  induction k with
  | zero =>
    simp only [ofNat, zero_add, one_mul]
    exact hx
  | succ m ih =>
    rw [ofNat_succ, right_distrib, one_mul]
    have h := add_lt_add ih hx
    rw [zero_add] at h
    exact h

theorem ofNat_succ_mul_lt (k : Nat) {a b : R} (hab : a < b) : ofNat (k + 1) * a < ofNat (k + 1) * b := by
  apply lt_of_sub_pos
  have hdiff : ofNat (R := R) (k + 1) * b - ofNat (k + 1) * a = ofNat (k + 1) * (b - a) := by
    change ofNat (k + 1) * b + (-(ofNat (k + 1) * a)) = ofNat (k + 1) * (b + (-a))
    rw [left_distrib, mul_neg]
  rw [hdiff]
  exact ofNat_succ_mul_pos k (sub_pos_of_lt hab)

theorem ofNat_succ_mul_lt_cancel (k : Nat) {a b : R} (h : ofNat (k + 1) * a < ofNat (k + 1) * b) : a < b := by
  cases O.le_total b a with
  | inr hab =>
    by_cases heq : a = b
    · subst heq; exact False.elim (not_le_of_lt h (O.le_refl _))
    · exact lt_of_le_of_ne hab heq
  | inl hba =>
    exact False.elim (not_le_of_lt h (mul_le_mul_of_nonneg_left (ofNat_nonneg (k + 1)) hba))

theorem ofNat_succ_mul_le_cancel (k : Nat) {a b : R} (h : ofNat (k + 1) * a ≤ ofNat (k + 1) * b) : a ≤ b := by
  cases O.le_total a b with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : a = b
    · rw [heq]; exact O.le_refl _
    · have hlt : b < a := lt_of_le_of_ne hba (Ne.symm heq)
      exact False.elim (not_le_of_lt (ofNat_succ_mul_lt k hlt) h)

theorem three_mul_lt {a b : R} (h : ofNat 3 * a < ofNat 3 * b) : a < b :=
  ofNat_succ_mul_lt_cancel 2 h

theorem three_mul_le {a b : R} (h : ofNat 3 * a ≤ ofNat 3 * b) : a ≤ b :=
  ofNat_succ_mul_le_cancel 2 h

theorem ofInt_nonneg {a : Int} (h : 0 ≤ a) : (0 : R) ≤ ofInt a := by
  unfold ofInt
  simp [h]
  exact ofNat_nonneg a.toNat

theorem ofInt_pos {a : Int} (h : 0 < a) : (0 : R) < ofInt a := by
  unfold ofInt
  have h0 : 0 ≤ a := by omega
  simp [h0]
  exact ofNat_pos (by omega)

theorem ofInt_mul_le_of_nonneg {a : Int} (ha : 0 ≤ a) {x y : R} (hxy : x ≤ y) :
    ofInt a * x ≤ ofInt a * y :=
  mul_le_mul_of_nonneg_left (ofInt_nonneg ha) hxy

theorem ofInt_mul_lt_of_pos {a : Int} (ha : 0 < a) {x y : R} (hxy : x < y) :
    ofInt a * x < ofInt a * y := by
  have hk : ∃ k : Nat, a = ((k + 1 : Nat) : Int) := ⟨a.toNat - 1, by omega⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk, ofInt_ofNat]
  exact ofNat_succ_mul_lt k hxy

theorem ofInt_mul_le_of_nonpos {a : Int} (ha : a ≤ 0) {x y : R} (hxy : y ≤ x) :
    ofInt a * x ≤ ofInt a * y := by
  have hna : 0 ≤ -a := by omega
  have h := ofInt_mul_le_of_nonneg hna hxy
  rw [ofInt_neg, neg_mul, neg_mul] at h
  have h2 := add_le_add_right h (ofInt a * x + ofInt a * y)
  have hL : -(ofInt a * y) + (ofInt a * x + ofInt a * y) = ofInt a * x := by
    rw [add_comm (ofInt a * x) (ofInt a * y), ← add_assoc, neg_add_cancel, zero_add]
  have hR : -(ofInt a * x) + (ofInt a * x + ofInt a * y) = ofInt a * y := by
    rw [← add_assoc, neg_add_cancel, zero_add]
  rw [hL, hR] at h2
  exact h2

end RingOps

end OCR

/-! ## Section 1B: Exact Six-Basis Radical Model and Bracket Certificates -/

structure RadModel (R : Type) [OrderedCommRing R] where
  s3 : R
  s7 : R
  s13 : R
  s19 : R
  s21 : R
  s37 : R
  s3_pos : OrderedCommRing.lt OrderedCommRing.zero s3
  s7_pos : OrderedCommRing.lt OrderedCommRing.zero s7
  s13_pos : OrderedCommRing.lt OrderedCommRing.zero s13
  s19_pos : OrderedCommRing.lt OrderedCommRing.zero s19
  s21_pos : OrderedCommRing.lt OrderedCommRing.zero s21
  s37_pos : OrderedCommRing.lt OrderedCommRing.zero s37
  s3_sq : OrderedCommRing.mul s3 s3 = OCR.ofNat 3
  s7_sq : OrderedCommRing.mul s7 s7 = OCR.ofNat 7
  s13_sq : OrderedCommRing.mul s13 s13 = OCR.ofNat 13
  s19_sq : OrderedCommRing.mul s19 s19 = OCR.ofNat 19
  s21_sq : OrderedCommRing.mul s21 s21 = OCR.ofNat 21
  s37_sq : OrderedCommRing.mul s37 s37 = OCR.ofNat 37

structure RadVec where
  c3 : Int
  c7 : Int
  c13 : Int
  c19 : Int
  c21 : Int
  c37 : Int
  deriving DecidableEq, Repr

namespace RadVec

def zero : RadVec := ⟨0, 0, 0, 0, 0, 0⟩

def add (a b : RadVec) : RadVec :=
  ⟨a.c3 + b.c3, a.c7 + b.c7, a.c13 + b.c13, a.c19 + b.c19, a.c21 + b.c21, a.c37 + b.c37⟩

def neg (a : RadVec) : RadVec :=
  ⟨-a.c3, -a.c7, -a.c13, -a.c19, -a.c21, -a.c37⟩

def sub (a b : RadVec) : RadVec := add a (neg b)

def smul (k : Int) (a : RadVec) : RadVec :=
  ⟨k * a.c3, k * a.c7, k * a.c13, k * a.c19, k * a.c21, k * a.c37⟩

section Eval

open OCR

variable {R : Type} [O : OrderedCommRing R] (M : RadModel R)

def eval (v : RadVec) : R :=
  ofInt v.c3 * M.s3 + ofInt v.c7 * M.s7 + ofInt v.c13 * M.s13 +
  ofInt v.c19 * M.s19 + ofInt v.c21 * M.s21 + ofInt v.c37 * M.s37

theorem eval_zero : eval M zero = 0 := by
  simp [eval, zero, ofInt, ofNat, zero_mul, add_zero]

private theorem add_swap4 (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

theorem eval_add (a b : RadVec) : eval M (add a b) = eval M a + eval M b := by
  unfold eval add
  simp only [ofInt_add, right_distrib]
  -- Group as 2-sums and apply add_swap4 recursively
  have h1 : ∀ x1 y1 x2 y2 x3 y3 : R, (x1 + y1) + (x2 + y2) + (x3 + y3) =
      (x1 + x2 + x3) + (y1 + y2 + y3) := by
    intro x1 y1 x2 y2 x3 y3
    rw [add_swap4 x1 y1 x2 y2, add_swap4 (x1 + x2) (y1 + y2) x3 y3]
  have h2 : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : R,
      (a1 + b1) + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) =
      (a1 + a2 + a3 + a4 + a5 + a6) + (b1 + b2 + b3 + b4 + b5 + b6) := by
    intro a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6
    rw [h1 a1 b1 a2 b2 a3 b3]
    rw [add_swap4 (a1 + a2 + a3) (b1 + b2 + b3) a4 b4]
    rw [add_swap4 (a1 + a2 + a3 + a4) (b1 + b2 + b3 + b4) a5 b5]
    rw [add_swap4 (a1 + a2 + a3 + a4 + a5) (b1 + b2 + b3 + b4 + b5) a6 b6]
  exact h2 _ _ _ _ _ _ _ _ _ _ _ _

theorem eval_neg (a : RadVec) : eval M (neg a) = -(eval M a) := by
  unfold eval neg
  simp only [ofInt_neg, neg_mul, neg_add]

theorem eval_sub (a b : RadVec) : eval M (sub a b) = eval M a - eval M b := by
  unfold sub
  rw [eval_add, eval_neg]
  rfl

theorem eval_smul (k : Int) (a : RadVec) : eval M (smul k a) = ofInt k * eval M a := by
  unfold eval smul
  simp only [ofInt_mul, mul_assoc, left_distrib]

theorem eval_congr_eq {a b : RadVec} (h : a = b) : eval M a = eval M b := by
  subst h; rfl

private theorem ofInt_10000 : ofInt (R := R) (10000 : Int) = ofNat 10000 := by
  exact ofInt_ofNat 10000

-- Exact 10^4 root brackets proved from `s_r > 0` and `s_r * s_r = ofNat r`:
private theorem bracket_root (r lo hi : Nat) (s : R) (hs_pos : 0 < s) (hs_sq : s * s = ofNat r)
    (hlo : lo * lo < r * (10000 * 10000)) (hhi : r * (10000 * 10000) < hi * hi) :
    ofInt (lo : Int) < ofInt (10000 : Int) * s ∧ ofInt (10000 : Int) * s < ofInt (hi : Int) := by
  have hprod_pos : 0 < ofInt (R := R) (10000 : Int) * s := by
    rw [ofInt_10000]
    exact ofNat_succ_mul_pos 9999 hs_pos
  have hprod_nonneg : 0 ≤ ofInt (R := R) (10000 : Int) * s := le_of_lt hprod_pos
  have hsq_eq : (ofInt (R := R) (10000 : Int) * s) * (ofInt (10000 : Int) * s) =
      ofNat (r * (10000 * 10000)) := by
    rw [ofInt_10000]
    have hassoc : (ofNat (R := R) 10000 * s) * (ofNat 10000 * s) =
        (ofNat 10000 * ofNat 10000) * (s * s) := by
      rw [mul_assoc, ← mul_assoc s (ofNat 10000) s, mul_comm s (ofNat 10000),
          mul_assoc (ofNat 10000) s s, ← mul_assoc]
    rw [hassoc, hs_sq, mul_comm _ (ofNat r), ← ofNat_mul, ← ofNat_mul]
  refine ⟨?_, ?_⟩
  · apply pos_sq_lt (ofInt_nonneg (Int.natCast_nonneg lo)) hprod_pos
    rw [hsq_eq, ofInt_ofNat, ← ofNat_mul]
    exact ofNat_lt_ofNat hlo
  · have hhi_pos : (0 : R) < ofInt (hi : Int) := by
      rw [ofInt_ofNat]
      exact ofNat_pos (by
        cases hi with
        | zero => simp at hhi
        | succ _ => exact Nat.succ_pos _)
    apply pos_sq_lt hprod_nonneg hhi_pos
    rw [hsq_eq, ofInt_ofNat, ← ofNat_mul]
    exact ofNat_lt_ofNat hhi

theorem s3_bracket : ofInt (17320 : Int) < ofInt (10000 : Int) * M.s3 ∧
    ofInt (10000 : Int) * M.s3 < ofInt (17321 : Int) :=
  bracket_root 3 17320 17321 M.s3 M.s3_pos M.s3_sq (by decide) (by decide)

theorem s7_bracket : ofInt (26457 : Int) < ofInt (10000 : Int) * M.s7 ∧
    ofInt (10000 : Int) * M.s7 < ofInt (26458 : Int) :=
  bracket_root 7 26457 26458 M.s7 M.s7_pos M.s7_sq (by decide) (by decide)

theorem s13_bracket : ofInt (36055 : Int) < ofInt (10000 : Int) * M.s13 ∧
    ofInt (10000 : Int) * M.s13 < ofInt (36056 : Int) :=
  bracket_root 13 36055 36056 M.s13 M.s13_pos M.s13_sq (by decide) (by decide)

theorem s19_bracket : ofInt (43588 : Int) < ofInt (10000 : Int) * M.s19 ∧
    ofInt (10000 : Int) * M.s19 < ofInt (43589 : Int) :=
  bracket_root 19 43588 43589 M.s19 M.s19_pos M.s19_sq (by decide) (by decide)

theorem s21_bracket : ofInt (45825 : Int) < ofInt (10000 : Int) * M.s21 ∧
    ofInt (10000 : Int) * M.s21 < ofInt (45826 : Int) :=
  bracket_root 21 45825 45826 M.s21 M.s21_pos M.s21_sq (by decide) (by decide)

theorem s37_bracket : ofInt (60827 : Int) < ofInt (10000 : Int) * M.s37 ∧
    ofInt (10000 : Int) * M.s37 < ofInt (60828 : Int) :=
  bracket_root 37 60827 60828 M.s37 M.s37_pos M.s37_sq (by decide) (by decide)

def termLo (c lo hi : Int) : Int := if 0 ≤ c then c * lo else c * hi
def termHi (c lo hi : Int) : Int := if 0 ≤ c then c * hi else c * lo

def lower10k (v : RadVec) : Int :=
  termLo v.c3 17320 17321 + termLo v.c7 26457 26458 + termLo v.c13 36055 36056 +
  termLo v.c19 43588 43589 + termLo v.c21 45825 45826 + termLo v.c37 60827 60828

def upper10k (v : RadVec) : Int :=
  termHi v.c3 17320 17321 + termHi v.c7 26457 26458 + termHi v.c13 36055 36056 +
  termHi v.c19 43588 43589 + termHi v.c21 45825 45826 + termHi v.c37 60827 60828

private theorem term_le (c lo hi : Int) (s : R)
    (hlo : ofInt lo ≤ ofInt (10000 : Int) * s)
    (hhi : ofInt (10000 : Int) * s ≤ ofInt hi) :
    ofInt (termLo c lo hi) ≤ ofInt c * (ofInt (10000 : Int) * s) ∧
    ofInt c * (ofInt (10000 : Int) * s) ≤ ofInt (termHi c lo hi) := by
  unfold termLo termHi
  by_cases hc : 0 ≤ c
  · simp [hc]
    rw [ofInt_mul, ofInt_mul]
    exact ⟨ofInt_mul_le_of_nonneg hc hlo, ofInt_mul_le_of_nonneg hc hhi⟩
  · have hcn : c ≤ 0 := by omega
    simp [hc]
    rw [ofInt_mul, ofInt_mul]
    exact ⟨ofInt_mul_le_of_nonpos hcn hhi, ofInt_mul_le_of_nonpos hcn hlo⟩

theorem lower10k_le (v : RadVec) : ofInt (lower10k v) ≤ ofInt (10000 : Int) * eval M v := by
  have hmul : ofInt (R := R) (10000 : Int) * eval M v =
      ofInt v.c3 * (ofInt (10000 : Int) * M.s3) +
      ofInt v.c7 * (ofInt (10000 : Int) * M.s7) +
      ofInt v.c13 * (ofInt (10000 : Int) * M.s13) +
      ofInt v.c19 * (ofInt (10000 : Int) * M.s19) +
      ofInt v.c21 * (ofInt (10000 : Int) * M.s21) +
      ofInt v.c37 * (ofInt (10000 : Int) * M.s37) := by
    unfold eval
    simp only [left_distrib]
    have sw : ∀ c : Int, ∀ s : R, ofInt (R := R) (10000 : Int) * (ofInt c * s) =
        ofInt c * (ofInt (10000 : Int) * s) := by
      intro c s; rw [← mul_assoc, mul_comm (ofInt (R := R) (10000 : Int)) (ofInt c), mul_assoc]
    rw [sw, sw, sw, sw, sw, sw]
  rw [hmul]
  unfold lower10k
  simp only [ofInt_add]
  have b3 := (term_le v.c3 17320 17321 M.s3 (le_of_lt (s3_bracket M).1) (le_of_lt (s3_bracket M).2)).1
  have b7 := (term_le v.c7 26457 26458 M.s7 (le_of_lt (s7_bracket M).1) (le_of_lt (s7_bracket M).2)).1
  have b13 := (term_le v.c13 36055 36056 M.s13 (le_of_lt (s13_bracket M).1) (le_of_lt (s13_bracket M).2)).1
  have b19 := (term_le v.c19 43588 43589 M.s19 (le_of_lt (s19_bracket M).1) (le_of_lt (s19_bracket M).2)).1
  have b21 := (term_le v.c21 45825 45826 M.s21 (le_of_lt (s21_bracket M).1) (le_of_lt (s21_bracket M).2)).1
  have b37 := (term_le v.c37 60827 60828 M.s37 (le_of_lt (s37_bracket M).1) (le_of_lt (s37_bracket M).2)).1
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b3 b7) b13) b19) b21) b37

theorem le_upper10k (v : RadVec) : ofInt (10000 : Int) * eval M v ≤ ofInt (upper10k v) := by
  have hmul : ofInt (R := R) (10000 : Int) * eval M v =
      ofInt v.c3 * (ofInt (10000 : Int) * M.s3) +
      ofInt v.c7 * (ofInt (10000 : Int) * M.s7) +
      ofInt v.c13 * (ofInt (10000 : Int) * M.s13) +
      ofInt v.c19 * (ofInt (10000 : Int) * M.s19) +
      ofInt v.c21 * (ofInt (10000 : Int) * M.s21) +
      ofInt v.c37 * (ofInt (10000 : Int) * M.s37) := by
    unfold eval
    simp only [left_distrib]
    have sw : ∀ c : Int, ∀ s : R, ofInt (R := R) (10000 : Int) * (ofInt c * s) =
        ofInt c * (ofInt (10000 : Int) * s) := by
      intro c s; rw [← mul_assoc, mul_comm (ofInt (R := R) (10000 : Int)) (ofInt c), mul_assoc]
    rw [sw, sw, sw, sw, sw, sw]
  rw [hmul]
  unfold upper10k
  simp only [ofInt_add]
  have b3 := (term_le v.c3 17320 17321 M.s3 (le_of_lt (s3_bracket M).1) (le_of_lt (s3_bracket M).2)).2
  have b7 := (term_le v.c7 26457 26458 M.s7 (le_of_lt (s7_bracket M).1) (le_of_lt (s7_bracket M).2)).2
  have b13 := (term_le v.c13 36055 36056 M.s13 (le_of_lt (s13_bracket M).1) (le_of_lt (s13_bracket M).2)).2
  have b19 := (term_le v.c19 43588 43589 M.s19 (le_of_lt (s19_bracket M).1) (le_of_lt (s19_bracket M).2)).2
  have b21 := (term_le v.c21 45825 45826 M.s21 (le_of_lt (s21_bracket M).1) (le_of_lt (s21_bracket M).2)).2
  have b37 := (term_le v.c37 60827 60828 M.s37 (le_of_lt (s37_bracket M).1) (le_of_lt (s37_bracket M).2)).2
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b3 b7) b13) b19) b21) b37

theorem pos_of_lower10k {v : RadVec} (h : 0 < lower10k v) : 0 < eval M v := by
  have h0 : (0 : R) < ofInt (lower10k v) := ofInt_pos h
  have h1 : (0 : R) < ofInt (10000 : Int) * eval M v := lt_of_lt_of_le h0 (lower10k_le M v)
  have h2 : ofInt (R := R) (10000 : Int) * 0 < ofInt (10000 : Int) * eval M v := by
    rw [mul_zero]; exact h1
  rw [ofInt_10000] at h2
  exact ofNat_succ_mul_lt_cancel 9999 h2

theorem lt_of_bracket {a b : RadVec} (h : 0 < lower10k (sub b a)) : eval M a < eval M b := by
  apply lt_of_sub_pos
  rw [← eval_sub]
  exact pos_of_lower10k M h

end Eval

end RadVec

/-! ## Section 1C: Exact Euler-Sombor Edge Weights and Certified Radical Inequalities -/

def euBasis (i j : Nat) : RadVec :=
  let a := min i j
  let b := max i j
  if a = 1 ∧ b = 1 then ⟨1, 0, 0, 0, 0, 0⟩
  else if a = 1 ∧ b = 2 then ⟨0, 1, 0, 0, 0, 0⟩
  else if a = 1 ∧ b = 3 then ⟨0, 0, 1, 0, 0, 0⟩
  else if a = 1 ∧ b = 4 then ⟨0, 0, 0, 0, 1, 0⟩
  else if a = 2 ∧ b = 2 then ⟨2, 0, 0, 0, 0, 0⟩
  else if a = 2 ∧ b = 3 then ⟨0, 0, 0, 1, 0, 0⟩
  else if a = 2 ∧ b = 4 then ⟨0, 2, 0, 0, 0, 0⟩
  else if a = 3 ∧ b = 3 then ⟨3, 0, 0, 0, 0, 0⟩
  else if a = 3 ∧ b = 4 then ⟨0, 0, 0, 0, 0, 1⟩
  else if a = 4 ∧ b = 4 then ⟨4, 0, 0, 0, 0, 0⟩
  else RadVec.zero

theorem euBasis_symm (i j : Nat) : euBasis i j = euBasis j i := by
  unfold euBasis
  simp [Nat.min_comm, Nat.max_comm]

-- Subdivision gain vectors relative to 2*sqrt(3):
def delta44 : RadVec := ⟨-6, 4, 0, 0, 0, 0⟩
def delta34 : RadVec := ⟨-2, 2, 0, 1, 0, -1⟩
def delta33 : RadVec := ⟨-5, 0, 0, 2, 0, 0⟩
def delta13 : RadVec := ⟨-2, 1, -1, 1, 0, 0⟩
def delta14 : RadVec := ⟨-2, 3, 0, 0, -1, 0⟩

-- Reduced costs in 3*EU(T) for chemical trees with fixed (n, k):
def rcN3 : RadVec := ⟨-32, 0, 0, 0, -1, 9⟩
def rc12 : RadVec := ⟨12, -3, 0, 0, -3, 0⟩
def rc13 : RadVec := ⟨12, 0, 3, 0, -3, -3⟩
def rc22 : RadVec := ⟨18, -12, 0, 0, 0, 0⟩
def rc23 : RadVec := ⟨12, -6, 0, 3, 0, -3⟩
def rc33 : RadVec := ⟨21, 0, 0, 0, 0, -6⟩

-- Comparison vectors for optimal skeleton choice:
-- (21 + 37) - (13 + 48):
def cmp_step_base : RadVec := ⟨-4, 0, -1, 0, 1, 1⟩
-- (21 + 19) - (13 + 28):
def cmp_step_subdiv : RadVec := ⟨0, -2, -1, 1, 1, 0⟩
-- B - A for t <= 4: (27 + 21) - (37 + 13):
def cmp_BA_small : RadVec := ⟨3, 0, -1, 0, 1, -1⟩
-- A - B for n2 <= t - 5: 2*s37 - 7*s3:
def cmp_AB_unsub : RadVec := ⟨-7, 0, 0, 0, 0, 2⟩
-- B - A for t - 4 <= n2 <= t: (27 + 28) - (19 + 37):
def cmp_BA_mid : RadVec := ⟨3, 2, 0, -1, 0, -1⟩

-- k-cyclic minimization LP coefficients in 6*EU(G):
def kc22 : RadVec := ⟨30, 0, 0, -12, 0, 0⟩
def kc11 : RadVec := ⟨132, 0, 0, -48, 0, 0⟩
def kc12 : RadVec := ⟨72, 6, 0, -30, 0, 0⟩
def kc13 : RadVec := ⟨54, 0, 6, -24, 0, 0⟩
def kc14 : RadVec := ⟨45, 0, 0, -21, 6, 0⟩
def kc24 : RadVec := ⟨-9, 12, 0, -3, 0, 0⟩
def kc34 : RadVec := ⟨-27, 0, 0, 3, 0, 6⟩
def kc44 : RadVec := ⟨-12, 0, 0, 6, 0, 0⟩

section Certificates

open OCR
variable {R : Type} [O : OrderedCommRing R] (M : RadModel R)

theorem delta_44_gt_34 : delta34.eval M < delta44.eval M :=
  RadVec.lt_of_bracket M (by decide)

theorem delta_34_gt_33 : delta33.eval M < delta34.eval M :=
  RadVec.lt_of_bracket M (by decide)

theorem delta_33_pos : (0 : R) < delta33.eval M := by
  rw [← RadVec.eval_zero M]
  exact RadVec.lt_of_bracket M (by decide)

theorem delta_13_neg : delta13.eval M < 0 := by
  rw [← RadVec.eval_zero M]
  exact RadVec.lt_of_bracket M (by decide)

theorem delta_14_lt_13 : delta14.eval M < delta13.eval M :=
  RadVec.lt_of_bracket M (by decide)

theorem delta_34_pos : (0 : R) < delta34.eval M :=
  lt_trans (delta_33_pos M) (delta_34_gt_33 M)

theorem delta_44_pos : (0 : R) < delta44.eval M :=
  lt_trans (delta_34_pos M) (delta_44_gt_34 M)

theorem delta_14_neg : delta14.eval M < 0 :=
  lt_trans (delta_14_lt_13 M) (delta_13_neg M)

theorem rcN3_neg : rcN3.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc12_neg : rc12.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc13_neg : rc13.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc22_neg : rc22.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc23_neg : rc23.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc33_neg : rc33.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem rc12_lt_rc22 : rc12.eval M < rc22.eval M :=
  RadVec.lt_of_bracket M (by decide)

theorem cmp_step_base_pos : (0 : R) < cmp_step_base.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem cmp_step_subdiv_pos : (0 : R) < cmp_step_subdiv.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem cmp_BA_small_pos : (0 : R) < cmp_BA_small.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem cmp_AB_unsub_pos : (0 : R) < cmp_AB_unsub.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem cmp_BA_mid_pos : (0 : R) < cmp_BA_mid.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

-- Margin: 3*(-rcN3) - (-rc22) - (2*(-rc13) + 6*(-rc23) + (-rc33)) > 0
def marginVec : RadVec :=
  RadVec.sub (RadVec.sub (RadVec.smul (-3) rcN3) (RadVec.neg rc22))
    (RadVec.add (RadVec.smul (-2) rc13) (RadVec.add (RadVec.smul (-6) rc23) (RadVec.neg rc33)))

theorem marginVec_pos : (0 : R) < marginVec.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc22_neg : kc22.eval M < 0 := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc11_pos : (0 : R) < kc11.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc12_pos : (0 : R) < kc12.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc13_pos : (0 : R) < kc13.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc14_pos : (0 : R) < kc14.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc24_pos : (0 : R) < kc24.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc34_pos : (0 : R) < kc34.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

theorem kc44_pos : (0 : R) < kc44.eval M := by
  rw [← RadVec.eval_zero M]; exact RadVec.lt_of_bracket M (by decide)

end Certificates

/-! ## Section 2: Chemical Simple Graphs, Handshaking, and Edge-Type Multiplicities -/

def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]; omega

theorem sumList_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumList (l.filter p) f = sumList l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter]
    cases hp : p x <;> simp [hp, sumList, ih]

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]

theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumList (l.flatMap g) f = sumList l (fun x => sumList (g x) f) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    sumList l1 (fun x => sumList l2 (f x)) = sumList l2 (fun y => sumList l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    induction l2 with
    | nil => rfl
    | cons y ys ihy => simp [sumList] at ihy ⊢; exact ihy
  | cons x xs ih =>
    simp only [sumList, ih, sumList_add]

theorem countP_eq_sumList {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = sumList l (fun x => if p x then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons, sumList]
    cases p x <;> simp [ih] <;> omega

theorem sumList_const_mul {α : Type} (l : List α) (c : Nat) (p : α → Bool) :
    sumList l (fun x => if p x then c else 0) = c * l.countP p := by
  induction l with
  | nil => simp [sumList, List.countP_nil]
  | cons x xs ih =>
    simp only [sumList, List.countP_cons]
    cases p x <;> simp [ih, Nat.mul_succ] <;> omega

def sumRadVec {α : Type} (l : List α) (f : α → RadVec) : RadVec :=
  match l with
  | [] => RadVec.zero
  | x :: xs => RadVec.add (f x) (sumRadVec xs f)

theorem eval_sumRadVec {R : Type} [O : OrderedCommRing R] (M : RadModel R)
    {α : Type} (l : List α) (f : α → RadVec) (g : α → RadVec) :
    (∀ x, f x = g x) → (sumRadVec l f).eval M = (sumRadVec l g).eval M := by
  intro h
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumRadVec, RadVec.eval_add, h x, ih]

theorem sumRadVec_const_smul {α : Type} (l : List α) (p : α → Bool) (v : RadVec) :
    sumRadVec l (fun x => if p x then v else RadVec.zero) = RadVec.smul (l.countP p : Int) v := by
  induction l with
  | nil =>
    simp [sumRadVec, RadVec.smul, RadVec.zero]
  | cons x xs ih =>
    simp only [sumRadVec, List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, Nat.add_zero]
      cases v; simp [RadVec.add, RadVec.zero, RadVec.smul]
    · simp only [↓reduceIte, ih]
      cases v with
      | mk c3 c7 c13 c19 c21 c37 =>
        have hcast : ((List.countP p xs + 1 : Nat) : Int) = (List.countP p xs : Int) + 1 := by omega
        simp only [RadVec.add, RadVec.smul, hcast]
        congr 1 <;> (rw [Int.add_mul, Int.one_mul, Int.add_comm])

theorem sumRadVec_add {α : Type} (l : List α) (f g : α → RadVec) :
    sumRadVec l (fun x => RadVec.add (f x) (g x)) = RadVec.add (sumRadVec l f) (sumRadVec l g) := by
  induction l with
  | nil => simp [sumRadVec, RadVec.add, RadVec.zero]
  | cons x xs ih =>
    simp only [sumRadVec, ih]
    cases f x; cases g x; cases sumRadVec xs f; cases sumRadVec xs g
    simp [RadVec.add]; omega

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

namespace SimpleGraph

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (G.adj v)

def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)

def edgePairs {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n) :=
  (allPairs n).filter fun p => decide (p.1.val < p.2.val) && G.adj p.1 p.2

def edgeCount {n : Nat} (G : SimpleGraph n) : Nat :=
  (edgePairs G).length

def degCount {n : Nat} (G : SimpleGraph n) (d : Nat) : Nat :=
  (List.finRange n).countP (fun v => decide (G.deg v = d))

def edgeTypeCount {n : Nat} (G : SimpleGraph n) (i j : Nat) : Nat :=
  (edgePairs G).countP (fun p =>
    decide (min (G.deg p.1) (G.deg p.2) = min i j ∧ max (G.deg p.1) (G.deg p.2) = max i j))

def euRadVec {n : Nat} (G : SimpleGraph n) : RadVec :=
  sumRadVec (edgePairs G) (fun p => euBasis (G.deg p.1) (G.deg p.2))

def IsChemical {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, G.deg v ≤ 4

def HasNoIsolated {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, 1 ≤ G.deg v

theorem sum_edgePairs_symm {n : Nat} (G : SimpleGraph n) (f : Fin n → Fin n → Nat) :
    sumList (edgePairs G) (fun p => f p.1 p.2 + f p.2 p.1) =
    sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v => if G.adj u v then f u v else 0)) := by
  unfold edgePairs allPairs
  rw [sumList_filter, sumList_flatMap]
  simp only [sumList_map]
  -- Split RHS into u < v and v < u (since u = v gives adj u u = false):
  have hsplit : ∀ u v : Fin n,
      (if G.adj u v then f u v else 0) =
      (if decide (u.val < v.val) && G.adj u v then f u v else 0) +
      (if decide (v.val < u.val) && G.adj u v then f u v else 0) := by
    intro u v
    by_cases hadj : G.adj u v = true
    · have hne : u ≠ v := by
        intro heq; subst heq; rw [G.loopless] at hadj; contradiction
      have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
      by_cases hlt : u.val < v.val
      · have hgt : ¬ (v.val < u.val) := by omega
        simp [hadj, hlt, hgt]
      · have hgt : v.val < u.val := by omega
        simp [hadj, hlt, hgt]
    · simp [hadj]
  have hrhs : sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v => if G.adj u v then f u v else 0)) =
      sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v =>
        if decide (u.val < v.val) && G.adj u v then f u v else 0)) +
      sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v =>
        if decide (v.val < u.val) && G.adj u v then f u v else 0)) := by
    rw [← sumList_add]
    congr 1; funext u
    rw [← sumList_add]
    congr 1; funext v
    exact hsplit u v
  rw [hrhs]
  -- On the second term, swap u and v via sumList_comm and use G.symm:
  have hswap : sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v =>
        if decide (v.val < u.val) && G.adj u v then f u v else 0)) =
      sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v =>
        if decide (u.val < v.val) && G.adj u v then f v u else 0)) := by
    rw [sumList_comm]
    congr 1; funext v
    congr 1; funext u
    rw [G.symm u v]
  rw [hswap, ← sumList_add]
  congr 1; funext u
  rw [← sumList_add]
  congr 1; funext v
  by_cases hlt : u.val < v.val <;> by_cases hadj : G.adj u v = true <;> simp [hlt, hadj]

theorem two_mul_edgeCount_eq_sum_deg {n : Nat} (G : SimpleGraph n) :
    2 * G.edgeCount = sumList (List.finRange n) G.deg := by
  have h := sum_edgePairs_symm G (fun _ _ => 1)
  have hlhs : sumList (edgePairs G) (fun _ => 1 + 1) = 2 * G.edgeCount := by
    unfold edgeCount
    induction (edgePairs G) with
    | nil => simp [sumList]
    | cons x xs ih => simp [sumList, ih]; omega
  have hrhs : sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v => if G.adj u v then 1 else 0)) =
      sumList (List.finRange n) G.deg := by
    congr 1; funext u
    unfold deg
    rw [countP_eq_sumList]
  rw [← hlhs, h, hrhs]

theorem deg_partition {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    G.degCount 1 + G.degCount 2 + G.degCount 3 + G.degCount 4 = n := by
  unfold degCount
  simp only [countP_eq_sumList]
  have hsum : sumList (List.finRange n) (fun v =>
      (if decide (G.deg v = 1) then 1 else 0) +
      (if decide (G.deg v = 2) then 1 else 0) +
      (if decide (G.deg v = 3) then 1 else 0) +
      (if decide (G.deg v = 4) then 1 else 0)) = n := by
    have h1 : ∀ v : Fin n,
        (if decide (G.deg v = 1) then 1 else 0) +
        (if decide (G.deg v = 2) then 1 else 0) +
        (if decide (G.deg v = 3) then 1 else 0) +
        (if decide (G.deg v = 4) then 1 else 0) = 1 := by
      intro v
      have hlo := hiso v
      have hhi := hchem v
      rcases (show G.deg v = 1 ∨ G.deg v = 2 ∨ G.deg v = 3 ∨ G.deg v = 4 by omega) with hv | hv | hv | hv <;>
        simp [hv]
    have hones : sumList (List.finRange n) (fun _ => 1) = n := by
      -- sumList of 1 is length
      have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
        intro α l; induction l with
        | nil => rfl
        | cons _ xs ih => simp [sumList, ih]; omega
      rw [hlen, List.length_finRange]
    conv => rhs; rw [← hones]
    congr 1; funext v; exact h1 v
  conv => rhs; rw [← hsum]
  simp only [sumList_add]

theorem sum_deg_eq_weighted_counts {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    sumList (List.finRange n) G.deg =
    G.degCount 1 + 2 * G.degCount 2 + 3 * G.degCount 3 + 4 * G.degCount 4 := by
  unfold degCount
  simp only [← sumList_const_mul]
  rw [countP_eq_sumList]
  rw [← sumList_add, ← sumList_add, ← sumList_add]
  congr 1; funext v
  have hlo := hiso v
  have hhi := hchem v
  rcases (show G.deg v = 1 ∨ G.deg v = 2 ∨ G.deg v = 3 ∨ G.deg v = 4 by omega) with hv | hv | hv | hv <;>
    simp [hv]

theorem edgeCount_eq_sum_types {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    G.edgeCount =
    G.edgeTypeCount 1 1 + G.edgeTypeCount 1 2 + G.edgeTypeCount 1 3 + G.edgeTypeCount 1 4 +
    G.edgeTypeCount 2 2 + G.edgeTypeCount 2 3 + G.edgeTypeCount 2 4 +
    G.edgeTypeCount 3 3 + G.edgeTypeCount 3 4 + G.edgeTypeCount 4 4 := by
  unfold edgeCount edgeTypeCount
  simp only [countP_eq_sumList]
  have hlen : ∀ {α : Type} (l : List α), l.length = sumList l (fun _ => 1) := by
    intro α l; induction l with
    | nil => rfl
    | cons _ xs ih => simp [sumList, ih]; omega
  rw [hlen, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add,
      ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
  congr 1; funext p
  have h1a := hiso p.1; have h1b := hchem p.1
  have h2a := hiso p.2; have h2b := hchem p.2
  rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
  rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
  simp [ha, hb]

private theorem deg_type_helper {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical)
    (d : Nat) (f : Fin n × Fin n → Nat)
    (hpt : ∀ p : Fin n × Fin n, 1 ≤ G.deg p.1 → G.deg p.1 ≤ 4 → 1 ≤ G.deg p.2 → G.deg p.2 ≤ 4 →
      (if G.deg p.1 = d then 1 else 0) + (if G.deg p.2 = d then 1 else 0) = f p) :
    d * G.degCount d = sumList (edgePairs G) f := by
  have h := sum_edgePairs_symm G (fun u _ => if G.deg u = d then 1 else 0)
  have hrhs : sumList (List.finRange n) (fun u => sumList (List.finRange n)
      (fun v => if G.adj u v then (if G.deg u = d then 1 else 0) else 0)) =
      d * G.degCount d := by
    unfold degCount
    rw [← sumList_const_mul]
    congr 1; funext u
    by_cases hdu : G.deg u = d
    · simp only [hdu, ↓reduceIte, decide_true]
      have hdeg : sumList (List.finRange n) (fun v => if G.adj u v then 1 else 0) = G.deg u := by
        unfold deg; rw [countP_eq_sumList]
      rw [hdeg, hdu]
    · simp only [hdu, ↓reduceIte, decide_false, Bool.false_eq_true]
      induction (List.finRange n) with
      | nil => rfl
      | cons v vs ih =>
        simp only [sumList]
        cases G.adj u v <;> simpa using ih
  rw [← hrhs, ← h]
  congr 1; funext p
  exact hpt p (hiso p.1) (hchem p.1) (hiso p.2) (hchem p.2)

private theorem sumList_mul2 {α : Type} (l : List α) (p : α → Bool) :
    2 * sumList l (fun x => if p x then 1 else 0) = sumList l (fun x => if p x then 2 else 0) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    cases p x <;> simp <;> omega

theorem deg1_type_eq {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    G.degCount 1 =
    2 * G.edgeTypeCount 1 1 + G.edgeTypeCount 1 2 + G.edgeTypeCount 1 3 + G.edgeTypeCount 1 4 := by
  have h1 := deg_type_helper G hiso hchem 1 (fun p =>
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 1 ∧ max (G.deg p.1) (G.deg p.2) = max 1 1) then 2 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 2 ∧ max (G.deg p.1) (G.deg p.2) = max 1 2) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 3 ∧ max (G.deg p.1) (G.deg p.2) = max 1 3) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 4 ∧ max (G.deg p.1) (G.deg p.2) = max 1 4) then 1 else 0)) (by
      intro p ha1 ha4 hb1 hb4
      rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
      rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
      simp [ha, hb])
  rw [Nat.one_mul] at h1
  rw [h1]
  unfold edgeTypeCount
  simp only [countP_eq_sumList, sumList_mul2, ← sumList_add]

theorem deg2_type_eq {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    2 * G.degCount 2 =
    G.edgeTypeCount 1 2 + 2 * G.edgeTypeCount 2 2 + G.edgeTypeCount 2 3 + G.edgeTypeCount 2 4 := by
  have h2 := deg_type_helper G hiso hchem 2 (fun p =>
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 2 ∧ max (G.deg p.1) (G.deg p.2) = max 1 2) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 2 2 ∧ max (G.deg p.1) (G.deg p.2) = max 2 2) then 2 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 2 3 ∧ max (G.deg p.1) (G.deg p.2) = max 2 3) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 2 4 ∧ max (G.deg p.1) (G.deg p.2) = max 2 4) then 1 else 0)) (by
      intro p ha1 ha4 hb1 hb4
      rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
      rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
      simp [ha, hb])
  rw [h2]
  unfold edgeTypeCount
  simp only [countP_eq_sumList, sumList_mul2, ← sumList_add]

theorem deg3_type_eq {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    3 * G.degCount 3 =
    G.edgeTypeCount 1 3 + G.edgeTypeCount 2 3 + 2 * G.edgeTypeCount 3 3 + G.edgeTypeCount 3 4 := by
  have h3 := deg_type_helper G hiso hchem 3 (fun p =>
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 3 ∧ max (G.deg p.1) (G.deg p.2) = max 1 3) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 2 3 ∧ max (G.deg p.1) (G.deg p.2) = max 2 3) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 3 3 ∧ max (G.deg p.1) (G.deg p.2) = max 3 3) then 2 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 3 4 ∧ max (G.deg p.1) (G.deg p.2) = max 3 4) then 1 else 0)) (by
      intro p ha1 ha4 hb1 hb4
      rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
      rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
      simp [ha, hb])
  rw [h3]
  unfold edgeTypeCount
  simp only [countP_eq_sumList, sumList_mul2, ← sumList_add]

theorem deg4_type_eq {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    4 * G.degCount 4 =
    G.edgeTypeCount 1 4 + G.edgeTypeCount 2 4 + G.edgeTypeCount 3 4 + 2 * G.edgeTypeCount 4 4 := by
  have h4 := deg_type_helper G hiso hchem 4 (fun p =>
    (if decide (min (G.deg p.1) (G.deg p.2) = min 1 4 ∧ max (G.deg p.1) (G.deg p.2) = max 1 4) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 2 4 ∧ max (G.deg p.1) (G.deg p.2) = max 2 4) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 3 4 ∧ max (G.deg p.1) (G.deg p.2) = max 3 4) then 1 else 0) +
    (if decide (min (G.deg p.1) (G.deg p.2) = min 4 4 ∧ max (G.deg p.1) (G.deg p.2) = max 4 4) then 2 else 0)) (by
      intro p ha1 ha4 hb1 hb4
      rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
      rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
      simp [ha, hb])
  rw [h4]
  unfold edgeTypeCount
  simp only [countP_eq_sumList, sumList_mul2, ← sumList_add]

theorem euRadVec_eq_counts {n : Nat} (G : SimpleGraph n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    G.euRadVec =
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 1 : Int) (euBasis 1 1)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 2 : Int) (euBasis 1 2)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 3 : Int) (euBasis 1 3)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 4 : Int) (euBasis 1 4)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 2 2 : Int) (euBasis 2 2)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 2 3 : Int) (euBasis 2 3)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 2 4 : Int) (euBasis 2 4)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 3 3 : Int) (euBasis 3 3)) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 3 4 : Int) (euBasis 3 4))
               (RadVec.smul (G.edgeTypeCount 4 4 : Int) (euBasis 4 4)))))))))) := by
  unfold euRadVec edgeTypeCount
  simp only [← sumRadVec_const_smul]
  simp only [← sumRadVec_add]
  congr 1; funext p
  have h1a := hiso p.1; have h1b := hchem p.1
  have h2a := hiso p.2; have h2b := hchem p.2
  -- Case split on deg p.1 in {1..4} and deg p.2 in {1..4}
  rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
  rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb <;>
  simp [ha, hb, euBasis, RadVec.add, RadVec.zero]

end SimpleGraph

/-! ## Section 3: Chemical Trees, Segment Number, and Complete Resolution of Open Problem (O1) -/

namespace SimpleGraph

inductive Reachable {n : Nat} (G : SimpleGraph n) (u : Fin n) : Fin n → Prop
  | refl : Reachable G u u
  | step {v w : Fin n} : Reachable G u v → G.adj v w = true → Reachable G u w

theorem Reachable.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : G.Reachable u v) (h2 : G.Reachable v w) : G.Reachable u w := by
  induction h2 with
  | refl => exact h1
  | step _ hadj ih => exact Reachable.step ih hadj

theorem Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : G.Reachable u v) : G.Reachable v u := by
  induction h with
  | refl => exact Reachable.refl
  | @step a b _ hadj ih =>
    have hback : G.adj b a = true := by rw [G.symm]; exact hadj
    exact Reachable.trans (Reachable.step Reachable.refl hback) ih

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.Reachable u v

def IsTree {n : Nat} (G : SimpleGraph n) : Prop :=
  G.IsConnected ∧ G.edgeCount + 1 = n

def segCount {n : Nat} (G : SimpleGraph n) : Nat :=
  G.degCount 1 + G.degCount 3 + G.degCount 4 - 1

private theorem countP_pos_of_mem {α : Type} (l : List α) (p : α → Bool) {x : α}
    (hx : x ∈ l) (hp : p x = true) : 0 < l.countP p :=
  List.countP_pos_iff.mpr ⟨x, hx, hp⟩

private theorem exists_mem_of_countP_pos {α : Type} (l : List α) (p : α → Bool) :
    0 < l.countP p → ∃ x ∈ l, p x = true :=
  List.countP_pos_iff.mp

theorem isConnected_hasNoIsolated {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n)
    (hc : G.IsConnected) : G.HasNoIsolated := by
  intro u
  have hex : ∃ v : Fin n, v ≠ u := by
    by_cases h0 : u.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq; have := congrArg Fin.val heq; simp at this; omega
  rcases hex with ⟨v, hne⟩
  have hr := hc u v
  have hadj : ∃ w : Fin n, G.adj u w = true := by
    have aux : ∀ x : Fin n, G.Reachable u x → u = x ∨ ∃ w : Fin n, G.adj u w = true := by
      intro x hx
      induction hx with
      | refl => exact Or.inl rfl
      | @step a b _ hab ih =>
        rcases ih with rfl | h
        · exact Or.inr ⟨b, hab⟩
        · exact Or.inr h
    rcases aux v hr with heq | hexw
    · exact False.elim (hne heq.symm)
    · exact hexw
  rcases hadj with ⟨w, hw⟩
  unfold deg
  exact countP_pos_of_mem (List.finRange n) (G.adj u) (List.mem_finRange w) hw

theorem isTree_deg_and_seg_eqs {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) :
    let n1 := G.degCount 1
    let n2 := G.degCount 2
    let n3 := G.degCount 3
    let n4 := G.degCount 4
    let k := G.segCount
    n1 = 2 + n3 + 2 * n4 ∧
    k = 1 + 2 * n3 + 3 * n4 ∧
    k ≠ 2 ∧
    k + 1 ≤ n ∧
    n2 = n - k - 1 ∧
    (k = 1 ↔ n3 = 0 ∧ n4 = 0) := by
  have hiso := isConnected_hasNoIsolated G hn ht.1
  have hpart := G.deg_partition hiso hchem
  have hsum := G.sum_deg_eq_weighted_counts hiso hchem
  have hhs := G.two_mul_edgeCount_eq_sum_deg
  have htree := ht.2
  unfold segCount
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem isTree_no_deg1_deg1_when_n_ge3 {n : Nat} (G : SimpleGraph n) (hn : 3 ≤ n)
    (ht : G.IsTree) : G.edgeTypeCount 1 1 = 0 := by
  apply Classical.byContradiction
  intro hnz
  have hpos : 0 < G.edgePairs.countP (fun p =>
      decide (min (G.deg p.1) (G.deg p.2) = min 1 1 ∧ max (G.deg p.1) (G.deg p.2) = max 1 1)) := by
    unfold edgeTypeCount at hnz; omega
  obtain ⟨⟨u, v⟩, hp_ep, hmem2⟩ := exists_mem_of_countP_pos _ _ hpos
  have hdeg : G.deg u = 1 ∧ G.deg v = 1 := by
    have hd := of_decide_eq_true hmem2
    simp only [Nat.min_self, Nat.max_self] at hd
    omega
  have hadj_uv : G.adj u v = true := by
    unfold edgePairs at hp_ep
    have hf := (List.mem_filter.mp hp_ep).2
    simp only [Bool.and_eq_true] at hf
    exact hf.2
  have hadj_vu : G.adj v u = true := by rw [G.symm]; exact hadj_uv
  have hne_uv : u ≠ v := by
    intro heq; subst heq; rw [G.loopless] at hadj_uv; contradiction
  -- Every neighbor of u is v (since deg u = 1), and every neighbor of v is u
  have uniq_nbr : ∀ a b c : Fin n, G.deg a = 1 → G.adj a b = true → G.adj a c = true → b = c := by
    intro a b c hda hab hac
    apply Classical.byContradiction
    intro hbc
    have hc2 : 2 ≤ (List.finRange n).countP (G.adj a) := by
      -- Two distinct elements b, c in finRange n satisfy G.adj a
      have hsub : ∀ l : List (Fin n), b ∈ l → c ∈ l → b ≠ c → 2 ≤ l.countP (G.adj a) := by
        intro l hb hc hne_bc
        induction l with
        | nil => simp at hb
        | cons y ys ih =>
          simp only [List.countP_cons]
          rcases List.mem_cons.mp hb with rfl | hby
          · have hcy : c ∈ ys := by
              rcases List.mem_cons.mp hc with rfl | h
              · exact False.elim (hne_bc rfl)
              · exact h
            have h1 := countP_pos_of_mem ys (G.adj a) hcy hac
            simp only [hab, ↓reduceIte]; omega
          · rcases List.mem_cons.mp hc with rfl | hcy
            · have h1 := countP_pos_of_mem ys (G.adj a) hby hab
              simp only [hac, ↓reduceIte]; omega
            · have hys := ih hby hcy
              by_cases hay : G.adj a y = true
              · simp only [hay, ↓reduceIte]; omega
              · simp only [hay, Bool.false_eq_true, ↓reduceIte]; exact hys
      exact hsub (List.finRange n) (List.mem_finRange b) (List.mem_finRange c) hbc
    unfold deg at hda; omega
  -- Hence every vertex reachable from u is u or v
  have hreach_uv : ∀ w : Fin n, G.Reachable u w → w = u ∨ w = v := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | @step a b _ hab ih =>
      rcases ih with hau | hav
      · rw [hau] at hab
        exact Or.inr (uniq_nbr u b v hdeg.1 hab hadj_uv)
      · rw [hav] at hab
        exact Or.inl (uniq_nbr v b u hdeg.2 hab hadj_vu)
  -- Pick a 3rd vertex z ∉ {u, v}
  have hex3 : ∃ z : Fin n, z ≠ u ∧ z ≠ v := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) ≠ u ∧ (⟨0, by omega⟩ : Fin n) ≠ v
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin n) ≠ u ∧ (⟨1, by omega⟩ : Fin n) ≠ v
      · exact ⟨⟨1, by omega⟩, h1⟩
      · refine ⟨⟨2, by omega⟩, ?_⟩
        have h0' : u.val = 0 ∨ v.val = 0 := by
          apply Classical.byContradiction
          intro hc; apply h0; constructor
          · intro heq; have hv := congrArg Fin.val heq; simp at hv; exact hc (Or.inl hv.symm)
          · intro heq; have hv := congrArg Fin.val heq; simp at hv; exact hc (Or.inr hv.symm)
        have h1' : u.val = 1 ∨ v.val = 1 := by
          apply Classical.byContradiction
          intro hc; apply h1; constructor
          · intro heq; have hv := congrArg Fin.val heq; simp at hv; exact hc (Or.inl hv.symm)
          · intro heq; have hv := congrArg Fin.val heq; simp at hv; exact hc (Or.inr hv.symm)
        constructor <;> intro heq <;> have hval := congrArg Fin.val heq <;> simp at hval <;> omega
  rcases hex3 with ⟨z, hzu, hzv⟩
  rcases hreach_uv z (ht.1 u z) with rfl | rfl
  · exact hzu rfl
  · exact hzv rfl

def base3EU (n k : Nat) : RadVec :=
  RadVec.add (RadVec.smul (n : Int) ⟨-12, 12, 0, 0, 0, 0⟩)
    (RadVec.add (RadVec.smul (k : Int) ⟨16, -12, 0, 0, 2, 0⟩) ⟨-4, -12, 0, 0, 4, 0⟩)

private theorem radVec_ext {a b : RadVec}
    (h3 : a.c3 = b.c3) (h7 : a.c7 = b.c7) (h13 : a.c13 = b.c13)
    (h19 : a.c19 = b.c19) (h21 : a.c21 = b.c21) (h37 : a.c37 = b.c37) : a = b := by
  cases a; cases b; congr

private theorem euBasis_11 : euBasis 1 1 = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
private theorem euBasis_12 : euBasis 1 2 = ⟨0, 1, 0, 0, 0, 0⟩ := rfl
private theorem euBasis_13 : euBasis 1 3 = ⟨0, 0, 1, 0, 0, 0⟩ := rfl
private theorem euBasis_14 : euBasis 1 4 = ⟨0, 0, 0, 0, 1, 0⟩ := rfl
private theorem euBasis_22 : euBasis 2 2 = ⟨2, 0, 0, 0, 0, 0⟩ := rfl
private theorem euBasis_23 : euBasis 2 3 = ⟨0, 0, 0, 1, 0, 0⟩ := rfl
private theorem euBasis_24 : euBasis 2 4 = ⟨0, 2, 0, 0, 0, 0⟩ := rfl
private theorem euBasis_33 : euBasis 3 3 = ⟨3, 0, 0, 0, 0, 0⟩ := rfl
private theorem euBasis_34 : euBasis 3 4 = ⟨0, 0, 0, 0, 0, 1⟩ := rfl
private theorem euBasis_44 : euBasis 4 4 = ⟨4, 0, 0, 0, 0, 0⟩ := rfl

theorem three_mul_euRadVec_eq_lp {n : Nat} (G : SimpleGraph n) (hn : 3 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) :
    RadVec.smul 3 G.euRadVec =
    RadVec.add (base3EU n G.segCount) (
    RadVec.add (RadVec.smul (G.degCount 3 : Int) rcN3) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 2 : Int) rc12) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 1 3 : Int) rc13) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 2 2 : Int) rc22) (
    RadVec.add (RadVec.smul (G.edgeTypeCount 2 3 : Int) rc23)
               (RadVec.smul (G.edgeTypeCount 3 3 : Int) rc33)))))) := by
  have hiso := isConnected_hasNoIsolated G (by omega) ht.1
  have hm11 := isTree_no_deg1_deg1_when_n_ge3 G hn ht
  have hdegs := isTree_deg_and_seg_eqs G (by omega) ht hchem
  have hpart := G.deg_partition hiso hchem
  have h1 := G.deg1_type_eq hiso hchem
  have h2 := G.deg2_type_eq hiso hchem
  have h3 := G.deg3_type_eq hiso hchem
  have h4 := G.deg4_type_eq hiso hchem
  have he := G.edgeCount_eq_sum_types hiso hchem
  have htree := ht.2
  rw [G.euRadVec_eq_counts hiso hchem]
  rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
      euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold base3EU rcN3 rc12 rc13 rc22 rc23 rc33 RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

theorem isTree_k1_eq {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hk : G.segCount = 1) :
    G.euRadVec =
      if n = 2 then euBasis 1 1
      else RadVec.add (RadVec.smul 2 (euBasis 1 2)) (RadVec.smul ((n - 3 : Nat) : Int) (euBasis 2 2)) := by
  have hiso := isConnected_hasNoIsolated G hn ht.1
  have hdegs := isTree_deg_and_seg_eqs G hn ht hchem
  have h1 := G.deg1_type_eq hiso hchem
  have h2 := G.deg2_type_eq hiso hchem
  have h3 := G.deg3_type_eq hiso hchem
  have h4 := G.deg4_type_eq hiso hchem
  have he := G.edgeCount_eq_sum_types hiso hchem
  have htree := ht.2
  have hn34 : G.degCount 3 = 0 ∧ G.degCount 4 = 0 := (hdegs.2.2.2.2.2).mp hk
  rw [G.euRadVec_eq_counts hiso hchem]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [↓reduceIte]
    rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
        euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
    unfold RadVec.add RadVec.smul
    apply radVec_ext <;> simp only <;> omega
  · have hn3 : 3 ≤ n := by omega
    have hm11 := isTree_no_deg1_deg1_when_n_ge3 G hn3 ht
    simp only [hn2, ↓reduceIte]
    rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
        euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
    unfold RadVec.add RadVec.smul
    apply radVec_ext <;> simp only <;> omega

/-! ### Section 3B: Component Acyclicity and Exact Segment Decomposition of Any Chemical Tree -/

namespace SimpleGraph

private theorem countP_eq_zero_of_forall_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l, p x = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.countP_cons]
    have hy : p y = false := h y List.mem_cons_self
    have hys : ys.countP p = 0 := ih (fun x hx => h x (List.mem_cons_of_mem y hx))
    simp only [hy, Bool.false_eq_true, ↓reduceIte, hys]

private theorem countP_eq_one_of_nodup {α : Type} [DecidableEq α] (l : List α) (r : α)
    (hnd : l.Nodup) (hr : r ∈ l) : l.countP (fun x => decide (x = r)) = 1 := by
  induction l with
  | nil => simp at hr
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hr with hyr | hmem
    · rw [← hyr] at hnd ⊢
      have hz : ys.countP (fun x => decide (x = r)) = 0 := by
        apply countP_eq_zero_of_forall_false
        intro x hx
        by_cases hxr : x = r
        · subst hxr; exact False.elim (hnd.1 hx)
        · simp [hxr]
      simp [hz]
    · have hne : y ≠ r := by
        intro heq; subst heq; exact hnd.1 hmem
      have h1 := ih hnd.2 hmem
      simp [hne, h1]

private theorem countP_finRange_eq_one {n : Nat} (r : Fin n) :
    (List.finRange n).countP (fun x => decide (x = r)) = 1 :=
  countP_eq_one_of_nodup (List.finRange n) r (List.nodup_finRange n) (List.mem_finRange r)

private theorem sumList_le_sumList {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    have hx := h x
    omega

def mergeRep {n : Nat} (rep : Fin n → Fin n) (u v : Fin n) : Fin n → Fin n :=
  let ru := rep u
  let rv := rep v
  if ru = rv then rep else fun x => if rep x = rv then ru else rep x

def foldRep {n : Nat} (rep : Fin n → Fin n) (L : List (Fin n × Fin n)) : Fin n → Fin n :=
  L.foldl (fun r p => mergeRep r p.1 p.2) rep

def IsIdemp {n : Nat} (rep : Fin n → Fin n) : Prop :=
  ∀ x : Fin n, rep (rep x) = rep x

def fixedCount {n : Nat} (rep : Fin n → Fin n) : Nat :=
  (List.finRange n).countP (fun x => decide (rep x = x))

private theorem isIdemp_id {n : Nat} : IsIdemp (fun x : Fin n => x) := fun _ => rfl

private theorem isIdemp_mergeRep {n : Nat} {rep : Fin n → Fin n} (h : IsIdemp rep) (u v : Fin n) :
    IsIdemp (mergeRep rep u v) := by
  intro x
  unfold mergeRep
  by_cases heq : rep u = rep v
  · simp only [heq, ↓reduceIte]; exact h x
  · simp only [heq, ↓reduceIte]
    by_cases hx : rep x = rep v
    · simp only [hx, ↓reduceIte]
      have hru : rep (rep u) = rep u := h u
      have hne : rep (rep u) ≠ rep v := by rw [hru]; exact heq
      split
      · exact False.elim (hne ‹_›)
      · exact hru
    · simp only [hx, ↓reduceIte]
      have hrx : rep (rep x) = rep x := h x
      have hne : rep (rep x) ≠ rep v := by rw [hrx]; exact hx
      split
      · exact False.elim (hne ‹_›)
      · exact hrx

private theorem isIdemp_foldRep {n : Nat} {rep : Fin n → Fin n} (h : IsIdemp rep)
    (L : List (Fin n × Fin n)) : IsIdemp (foldRep rep L) := by
  induction L generalizing rep with
  | nil => exact h
  | cons p ps ih =>
    simp only [foldRep, List.foldl_cons]
    exact ih (isIdemp_mergeRep h p.1 p.2)

private theorem mergeRep_eq {n : Nat} (rep : Fin n → Fin n) (u v : Fin n) :
    mergeRep rep u v u = mergeRep rep u v v := by
  unfold mergeRep
  by_cases heq : rep u = rep v
  · simp only [heq, ↓reduceIte]
  · simp only [heq, ↓reduceIte]

private theorem mergeRep_preserve {n : Nat} (rep : Fin n → Fin n) (a b x y : Fin n)
    (hxy : rep x = rep y) : mergeRep rep a b x = mergeRep rep a b y := by
  unfold mergeRep
  by_cases heq : rep a = rep b
  · simp only [heq, ↓reduceIte, hxy]
  · simp only [heq, ↓reduceIte, hxy]

private theorem foldRep_preserve {n : Nat} (L : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    (x y : Fin n) (hxy : rep x = rep y) : foldRep rep L x = foldRep rep L y := by
  induction L generalizing rep with
  | nil => exact hxy
  | cons p ps ih =>
    simp only [foldRep, List.foldl_cons]
    exact ih (mergeRep rep p.1 p.2) (mergeRep_preserve rep p.1 p.2 x y hxy)

private theorem foldRep_mem_eq {n : Nat} (L : List (Fin n × Fin n)) (rep : Fin n → Fin n)
    {u v : Fin n} (hmem : (u, v) ∈ L) : foldRep rep L u = foldRep rep L v := by
  induction L generalizing rep with
  | nil => simp at hmem
  | cons p ps ih =>
    simp only [foldRep, List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hps
    · exact foldRep_preserve ps (mergeRep rep u v) u v (mergeRep_eq rep u v)
    · exact ih (mergeRep rep p.1 p.2) hps

private theorem fixedCount_mergeRep_step {n : Nat} (rep : Fin n → Fin n) (u v : Fin n) :
    fixedCount rep ≤ fixedCount (mergeRep rep u v) + 1 := by
  unfold fixedCount
  by_cases heq : rep u = rep v
  · unfold mergeRep; simp only [heq, ↓reduceIte]; omega
  · have hle : ∀ x : Fin n,
        (if decide (rep x = x) then 1 else 0) ≤
        (if decide (mergeRep rep u v x = x) then 1 else 0) + (if decide (x = rep v) then 1 else 0) := by
      intro x
      by_cases hrv : x = rep v
      · simp only [hrv, decide_true, ↓reduceIte]
        by_cases hrx : rep (rep v) = rep v <;> simp [hrx]
      · by_cases hrx : rep x = x
        · have hmx : mergeRep rep u v x = x := by
            unfold mergeRep
            simp only [heq, ↓reduceIte]
            have hne : rep x ≠ rep v := by rw [hrx]; exact hrv
            split
            · exact False.elim (hne ‹_›)
            · exact hrx
          simp only [hrx, hmx, decide_true, ↓reduceIte]
          omega
        · simp only [decide_eq_true_eq, hrx, ↓reduceIte]; omega
    have hs := sumList_le_sumList (List.finRange n)
      (fun x => if decide (rep x = x) then 1 else 0)
      (fun x => (if decide (mergeRep rep u v x = x) then 1 else 0) + (if decide (x = rep v) then 1 else 0)) hle
    rw [sumList_add] at hs
    simp only [← countP_eq_sumList] at hs
    rw [countP_finRange_eq_one (rep v)] at hs
    exact hs

private theorem fixedCount_foldRep_step {n : Nat} (rep : Fin n → Fin n) (L : List (Fin n × Fin n)) :
    fixedCount rep ≤ fixedCount (foldRep rep L) + L.length := by
  induction L generalizing rep with
  | nil => simp [foldRep]
  | cons p ps ih =>
    have h1 := fixedCount_mergeRep_step rep p.1 p.2
    have h2 := ih (mergeRep rep p.1 p.2)
    change fixedCount rep ≤ fixedCount (foldRep (mergeRep rep p.1 p.2) ps) + (ps.length + 1)
    omega

private theorem foldRep_append {n : Nat} (rep : Fin n → Fin n) (L1 L2 : List (Fin n × Fin n)) :
    foldRep rep (L1 ++ L2) = foldRep (foldRep rep L1) L2 := by
  simp only [foldRep, List.foldl_append]

private theorem foldRep_all_eq_one {n : Nat} (G : SimpleGraph n) (hn : 1 ≤ n) (hc : G.IsConnected)
    (L : List (Fin n × Fin n)) (hcov : ∀ p ∈ G.edgePairs, p ∈ L) :
    fixedCount (foldRep (fun x => x) L) = 1 := by
  let r := foldRep (fun x => x) L
  have hadj : ∀ u v : Fin n, G.adj u v = true → r u = r v := by
    intro u v huv
    have hne : u ≠ v := by
      intro heq; subst heq; rw [G.loopless] at huv; contradiction
    have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
    by_cases hlt : u.val < v.val
    · have hep : (u, v) ∈ G.edgePairs := by
        unfold edgePairs allPairs
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          exact ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
        · simp [hlt, huv]
      exact foldRep_mem_eq L (fun x => x) (hcov (u, v) hep)
    · have hlt2 : v.val < u.val := by omega
      have huv2 : G.adj v u = true := by rw [G.symm]; exact huv
      have hep : (v, u) ∈ G.edgePairs := by
        unfold edgePairs allPairs
        rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          exact ⟨v, List.mem_finRange v, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩
        · simp [hlt2, huv2]
      exact (foldRep_mem_eq L (fun x => x) (hcov (v, u) hep)).symm
  have hconst : ∀ u v : Fin n, r u = r v := by
    intro u v
    induction (hc u v) with
    | refl => rfl
    | @step a b _ hab ih => exact ih.trans (hadj a b hab)
  let x0 : Fin n := ⟨0, by omega⟩
  let r0 : Fin n := r x0
  have hr : ∀ y : Fin n, r y = r0 := fun y => hconst y x0
  unfold fixedCount
  have hfun : (fun x : Fin n => decide (r x = x)) = (fun x : Fin n => decide (x = r0)) := by
    funext x; rw [hr x]
    by_cases hx : x = r0 <;> simp [hx, eq_comm]
  change (List.finRange n).countP (fun x => decide (r x = x)) = 1
  rw [hfun]
  exact countP_finRange_eq_one r0

private theorem foldRep_filter_balance {n : Nat} (G : SimpleGraph n) (hn : 1 ≤ n) (ht : G.IsTree)
    (q : Fin n × Fin n → Bool) :
    (G.edgePairs.filter q).length + fixedCount (foldRep (fun x => x) (G.edgePairs.filter q)) = n := by
  let L1 := G.edgePairs.filter q
  let L2 := G.edgePairs.filter (fun p => !q p)
  have h1 := fixedCount_foldRep_step (fun x : Fin n => x) L1
  have h2 := fixedCount_foldRep_step (foldRep (fun x => x) L1) L2
  have hall : fixedCount (foldRep (foldRep (fun x => x) L1) L2) = 1 := by
    rw [← foldRep_append]
    apply foldRep_all_eq_one G hn ht.1
    intro p hp
    rw [List.mem_append]
    by_cases hq : q p = true
    · exact Or.inl (List.mem_filter.mpr ⟨hp, hq⟩)
    · have hqf : q p = false := Bool.eq_false_iff.mpr hq
      exact Or.inr (List.mem_filter.mpr ⟨hp, by simp [hqf]⟩)
  have hlen : L1.length + L2.length = G.edgeCount := by
    unfold edgeCount L1 L2
    have hpart : ∀ (l : List (Fin n × Fin n)),
        (l.filter q).length + (l.filter (fun p => !q p)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter]
        by_cases hqx : q x = true
        · simp [hqx, List.length_cons]; omega
        · have hqxf : q x = false := Bool.eq_false_iff.mpr hqx
          simp [hqxf, List.length_cons]; omega
    exact hpart G.edgePairs
  have h0 : fixedCount (fun x : Fin n => x) = n := by
    unfold fixedCount
    have htrue : ∀ x ∈ List.finRange n, decide ((fun x : Fin n => x) x = x) = true := by
      intro x _; simp
    have hallt : ∀ {α : Type} (l : List α) (p : α → Bool), (∀ x ∈ l, p x = true) → l.countP p = l.length := by
      intro α l p hp
      induction l with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.countP_cons, List.length_cons]
        have hy := hp y List.mem_cons_self
        have hys := ih (fun x hx => hp x (List.mem_cons_of_mem y hx))
        simp [hy, hys]
    rw [hallt _ _ htrue, List.length_finRange]
  have htree := ht.2
  change L1.length + fixedCount (foldRep (fun x => x) L1) = n
  omega

private theorem foldRep_subset_props {n : Nat} (S : Fin n → Bool) (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, S p.1 = true ∧ S p.2 = true) :
    ∀ (rep : Fin n → Fin n),
    (∀ x, S x = false → rep x = x) →
    (∀ x, S x = true → S (rep x) = true) →
    (∀ x, S x = false → foldRep rep L x = x) ∧
    (∀ x, S x = true → S (foldRep rep L x) = true) := by
  induction L with
  | nil =>
    intro rep hout hin
    exact ⟨hout, hin⟩
  | cons p ps ih =>
    intro rep hout hin
    simp only [foldRep, List.foldl_cons]
    have hp := hL p List.mem_cons_self
    apply ih (fun x hx => hL x (List.mem_cons_of_mem p hx)) (mergeRep rep p.1 p.2)
    · intro x hxf
      unfold mergeRep
      by_cases heq : rep p.1 = rep p.2
      · simp only [heq, ↓reduceIte]; exact hout x hxf
      · simp only [heq, ↓reduceIte]
        have hrx : rep x = x := hout x hxf
        have hS2 : S (rep p.2) = true := hin p.2 hp.2
        have hne : rep x ≠ rep p.2 := by
          intro hcontra
          rw [hrx] at hcontra
          rw [← hcontra] at hS2
          rw [hxf] at hS2
          contradiction
        split
        · exact False.elim (hne ‹_›)
        · exact hrx
    · intro x hxt
      unfold mergeRep
      by_cases heq : rep p.1 = rep p.2
      · simp only [heq, ↓reduceIte]; exact hin x hxt
      · simp only [heq, ↓reduceIte]
        by_cases hrx : rep x = rep p.2
        · simp only [hrx, ↓reduceIte]; exact hin p.1 hp.1
        · simp only [hrx, ↓reduceIte]; exact hin x hxt

theorem tree_subset_edges_le {n : Nat} (G : SimpleGraph n) (hn : 1 ≤ n) (ht : G.IsTree)
    (S : Fin n → Bool) (hne : ∃ v : Fin n, S v = true) :
    (G.edgePairs.filter (fun p => S p.1 && S p.2)).length ≤ (List.finRange n).countP S - 1 := by
  let L := G.edgePairs.filter (fun p => S p.1 && S p.2)
  let repS := foldRep (fun x => x) L
  have hbal := foldRep_filter_balance G hn ht (fun p => S p.1 && S p.2)
  have hL : ∀ p ∈ L, S p.1 = true ∧ S p.2 = true := by
    intro p hp
    have hf := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true] at hf
    exact hf
  have hprops := foldRep_subset_props S L hL (fun x => x) (fun _ _ => rfl) (fun _ h => h)
  have hout : ∀ x, S x = false → repS x = x := hprops.1
  have hin : ∀ x, S x = true → S (repS x) = true := hprops.2
  have hid : IsIdemp repS := isIdemp_foldRep isIdemp_id L
  -- fixedCount repS ≥ (countP !S) + 1
  have hsplit : fixedCount repS =
      (List.finRange n).countP (fun x => !S x) +
      (List.finRange n).countP (fun x => S x && decide (repS x = x)) := by
    unfold fixedCount
    simp only [countP_eq_sumList]
    rw [← sumList_add]
    congr 1; funext x
    by_cases hs : S x = true
    · simp [hs]
    · have hsf : S x = false := Bool.eq_false_iff.mpr hs
      have hrx : repS x = x := hout x hsf
      simp [hsf, hrx]
  have hS_part : (List.finRange n).countP S + (List.finRange n).countP (fun x => !S x) = n := by
    simp only [countP_eq_sumList]
    rw [← sumList_add]
    have h1 : sumList (List.finRange n) (fun x => (if S x = true then 1 else 0) + (if (!S x) = true then 1 else 0)) =
        sumList (List.finRange n) (fun _ => 1) := by
      congr 1; funext x
      cases S x <;> simp
    have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
      intro α l; induction l with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [h1, hlen, List.length_finRange]
  rcases hne with ⟨v0, hv0⟩
  have hfixed_in : 0 < (List.finRange n).countP (fun x => S x && decide (repS x = x)) := by
    apply countP_pos_of_mem (List.finRange n) (fun x => S x && decide (repS x = x)) (List.mem_finRange (repS v0))
    have hSv : S (repS v0) = true := hin v0 hv0
    have hrv : repS (repS v0) = repS v0 := hid v0
    simp [hSv, hrv]
  change L.length ≤ (List.finRange n).countP S - 1
  change L.length + fixedCount repS = n at hbal
  omega

end SimpleGraph


namespace SimpleGraph

structure SegmentDecomp (n k : Nat) where
  n3 : Nat
  n4 : Nat
  e33 : Nat
  e34 : Nat
  e44 : Nat
  s13 : Nat
  s14 : Nat
  s33 : Nat
  s34 : Nat
  s44 : Nat
  m22 : Nat
  hk_ge : 3 ≤ k
  hk_le : k + 1 ≤ n
  hk_eq : k = 1 + 2 * n3 + 3 * n4
  he_sum : e33 + e34 + e44 = n3 + n4 - 1
  hl3_ge : 2 * e33 + e34 ≤ 3 * n3
  hl4_ge : e34 + 2 * e44 ≤ 4 * n4
  he33_le : 0 < n3 → e33 ≤ n3 - 1
  he44_le : 0 < n4 → e44 ≤ n4 - 1
  he34_pos : 0 < n3 → 0 < n4 → 1 ≤ e34
  hs33_le : s33 ≤ e33
  hs34_le : s34 ≤ e34
  hs44_le : s44 ≤ e44
  hs13_le : s13 ≤ 3 * n3 - 2 * e33 - e34
  hs14_le : s14 ≤ 4 * n4 - 2 * e44 - e34
  hn2_eq : s13 + s14 + s33 + s34 + s44 + m22 = n - k - 1
  hs_pos : 0 < n - k - 1 → 0 < s13 + s14 + s33 + s34 + s44

def SegmentDecomp.euRadVec {n k : Nat} (D : SegmentDecomp n k) : RadVec :=
  let m13 := 3 * D.n3 - 2 * D.e33 - D.e34 - D.s13
  let m14 := 4 * D.n4 - 2 * D.e44 - D.e34 - D.s14
  let m12 := D.s13 + D.s14
  let m23 := D.s13 + 2 * D.s33 + D.s34
  let m24 := D.s14 + D.s34 + 2 * D.s44
  let m33 := D.e33 - D.s33
  let m34 := D.e34 - D.s34
  let m44 := D.e44 - D.s44
  RadVec.add (RadVec.smul (m12 : Int) (euBasis 1 2)) (
  RadVec.add (RadVec.smul (m13 : Int) (euBasis 1 3)) (
  RadVec.add (RadVec.smul (m14 : Int) (euBasis 1 4)) (
  RadVec.add (RadVec.smul (D.m22 : Int) (euBasis 2 2)) (
  RadVec.add (RadVec.smul (m23 : Int) (euBasis 2 3)) (
  RadVec.add (RadVec.smul (m24 : Int) (euBasis 2 4)) (
  RadVec.add (RadVec.smul (m33 : Int) (euBasis 3 3)) (
  RadVec.add (RadVec.smul (m34 : Int) (euBasis 3 4))
             (RadVec.smul (m44 : Int) (euBasis 4 4)))))))))

private theorem forall_eq_of_sumList_eq_of_le {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ x ∈ l, f x ≤ g x) (heq : sumList l f = sumList l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    simp only [sumList] at heq
    have hy := hle y List.mem_cons_self
    have hys_le : ∀ x ∈ ys, f x ≤ g x := fun x hx => hle x (List.mem_cons_of_mem y hx)
    have hsum_le : sumList ys f ≤ sumList ys g := by
      clear ih heq hy hle
      induction ys with
      | nil => simp [sumList]
      | cons z zs ihz =>
        simp only [sumList]
        have hz := hys_le z List.mem_cons_self
        have hzs := ihz (fun x hx => hys_le x (List.mem_cons_of_mem z hx))
        omega
    have hy_eq : f y = g y := by omega
    have hys_eq : sumList ys f = sumList ys g := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hy_eq
    · exact ih hys_le hys_eq x hmem

private theorem sumList_partition {α β : Type} [DecidableEq β]
    (l : List α) (keys : List β) (hnd : keys.Nodup) (key : α → β) (P : α → Bool)
    (hmem : ∀ x ∈ l, P x = true → key x ∈ keys) (f : α → Nat) :
    sumList l (fun x => if P x then f x else 0) =
    sumList keys (fun k => sumList l (fun x => if P x && decide (key x = k) then f x else 0)) := by
  rw [sumList_comm]
  induction l with
  | nil => simp only [sumList]
  | cons y ys ih =>
    simp only [sumList]
    have hys := ih (fun x hx => hmem x (List.mem_cons_of_mem y hx))
    have heq_y : (if P y then f y else 0) =
        sumList keys (fun k => if P y && decide (key y = k) then f y else 0) := by
      by_cases hPy : P y = true
      · have hky : key y ∈ keys := hmem y List.mem_cons_self hPy
        have hc := countP_eq_one_of_nodup keys (key y) hnd hky
        have hsum_c : sumList keys (fun k => if P y && decide (key y = k) then f y else 0) =
            sumList keys (fun k => if decide (k = key y) then f y else 0) := by
          congr 1; funext k
          by_cases hk : k = key y <;> simp [hPy, hk, eq_comm]
        rw [hsum_c, sumList_const_mul, hc, Nat.mul_one, hPy]; simp
      · have hPyf : P y = false := Bool.eq_false_iff.mpr hPy
        have hzero : sumList keys (fun k => if P y && decide (key y = k) then f y else 0) = 0 := by
          clear hnd hys hmem ih
          have hfn : (fun k => if P y && decide (key y = k) then f y else 0) = (fun _ => 0) := by
            funext k; simp [hPyf]
          rw [hfn]
          induction keys with
          | nil => rfl
          | cons k ks ihk => simp [sumList, ihk]
        rw [hzero]
        simp [hPyf]
    rw [hys, heq_y]

private theorem nodup_allPairs (n : Nat) : (allPairs n).Nodup := by
  unfold allPairs
  have aux : ∀ (l1 l2 : List (Fin n)), l1.Nodup → l2.Nodup →
      (l1.flatMap fun u => l2.map fun v => (u, v)).Nodup := by
    intro l1 l2 h1 h2
    induction l1 with
    | nil => simp
    | cons u us ih =>
      rw [List.nodup_cons] at h1
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih h1.2, ?_⟩
      · clear ih
        induction l2 with
        | nil => simp
        | cons v vs ih2 =>
          rw [List.nodup_cons] at h2
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih2 h2.2⟩
          intro hm
          rw [List.mem_map] at hm
          rcases hm with ⟨v', hv', heq⟩
          have hv_eq : v' = v := (Prod.mk.inj heq).2
          subst hv_eq
          exact h2.1 hv'
      · intro p hp1 q hq2 heq
        subst heq
        rw [List.mem_map] at hp1
        rw [List.mem_flatMap] at hq2
        rcases hp1 with ⟨v, _, rfl⟩
        rcases hq2 with ⟨u', hu', hmap⟩
        rw [List.mem_map] at hmap
        rcases hmap with ⟨v', _, heq'⟩
        have hu_eq : u' = u := (Prod.mk.inj heq').1
        subst hu_eq
        exact h1.1 hu'
  exact aux (List.finRange n) (List.finRange n) (List.nodup_finRange n) (List.nodup_finRange n)

private theorem nodup_edgePairs {n : Nat} (G : SimpleGraph n) : G.edgePairs.Nodup :=
  (nodup_allPairs n).filter _

def bndryList {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : List (Fin n × Fin n) :=
  (allPairs n).filter (fun p => S p.1 && !S p.2 && G.adj p.1 p.2)

private theorem nodup_bndryList {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) :
    (bndryList G S).Nodup :=
  (nodup_allPairs n).filter _

private theorem mem_edgePairs_iff {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (u, v) ∈ G.edgePairs ↔ u.val < v.val ∧ G.adj u v = true := by
  unfold edgePairs allPairs
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨_, hf⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf
  · rintro ⟨hlt, hadj⟩
    refine ⟨⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩, ?_⟩
    simp [hlt, hadj]

private theorem mem_bndryList_iff {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (u w : Fin n) :
    (u, w) ∈ bndryList G S ↔ S u = true ∧ S w = false ∧ G.adj u w = true := by
  unfold bndryList allPairs
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨_, hf⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2⟩
  · rintro ⟨hu, hw, hadj⟩
    refine ⟨⟨u, List.mem_finRange u, List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩⟩, ?_⟩
    simp [hu, hw, hadj]

private theorem deg_sum_subset_eq {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) :
    sumList (List.finRange n) (fun u => if S u then G.deg u else 0) =
    2 * (G.edgePairs.filter (fun p => S p.1 && S p.2)).length + (bndryList G S).length := by
  have hlhs : sumList (List.finRange n) (fun u => if S u then G.deg u else 0) =
      sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if G.adj u v then (if S u && S v then 1 else 0) else 0)) +
      sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if G.adj u v then (if S u && !S v then 1 else 0) else 0)) := by
    rw [← sumList_add]
    congr 1; funext u
    rw [← sumList_add]
    by_cases hSu : S u = true
    · simp only [hSu, ↓reduceIte, Bool.true_and]
      have hdeg : G.deg u = sumList (List.finRange n) (fun v => if G.adj u v then 1 else 0) := by
        unfold deg; rw [countP_eq_sumList]
      rw [hdeg]
      congr 1; funext v
      cases G.adj u v <;> cases S v <;> simp
    · have hSuf : S u = false := Bool.eq_false_iff.mpr hSu
      simp only [hSuf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      clear hSu
      induction (List.finRange n) with
      | nil => rfl
      | cons v vs ih =>
        simp only [sumList]
        cases G.adj u v <;> simpa using ih
  have hp1 : sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if G.adj u v then (if S u && S v then 1 else 0) else 0)) =
      2 * (G.edgePairs.filter (fun p => S p.1 && S p.2)).length := by
    have hs := sum_edgePairs_symm G (fun u v => if S u && S v then 1 else 0)
    rw [← hs]
    have heq2 : sumList G.edgePairs (fun p =>
        (if S p.1 && S p.2 then 1 else 0) + (if S p.2 && S p.1 then 1 else 0)) =
        sumList G.edgePairs (fun p => if S p.1 && S p.2 then 2 else 0) := by
      congr 1; funext p
      cases S p.1 <;> cases S p.2 <;> simp
    rw [heq2, sumList_const_mul]
    have hc : G.edgePairs.countP (fun p => S p.1 && S p.2) =
        (G.edgePairs.filter (fun p => S p.1 && S p.2)).length := by
      have hlen : ∀ {α : Type} (l : List α) (q : α → Bool), (l.filter q).length = l.countP q := by
        intro α l q
        have h1 : (l.filter q).length = sumList (l.filter q) (fun _ => 1) := by
          induction (l.filter q) with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
        rw [h1, sumList_filter, countP_eq_sumList]
      exact (hlen G.edgePairs (fun p => S p.1 && S p.2)).symm
    rw [hc]
  have hp2 : sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if G.adj u v then (if S u && !S v then 1 else 0) else 0)) =
      (bndryList G S).length := by
    unfold bndryList allPairs
    have hlen : ∀ {α : Type} (l : List α), l.length = sumList l (fun _ => 1) := by
      intro α l; induction l with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [hlen, sumList_filter, sumList_flatMap]
    simp only [sumList_map]
    congr 1; funext u; congr 1; funext v
    cases S u <;> cases S v <;> cases G.adj u v <;> simp
  rw [hlhs, hp1, hp2]

private theorem edgeTypeCount_2d_eq {n : Nat} (G : SimpleGraph n) (d : Nat) (hd : d ≠ 2) :
    G.edgeTypeCount 2 d =
    ((allPairs n).filter (fun p => decide (G.deg p.1 = 2) && decide (G.deg p.2 = d) && G.adj p.1 p.2)).length := by
  have h1 := sum_edgePairs_symm G (fun u v => if decide (G.deg u = 2) && decide (G.deg v = d) then 1 else 0)
  have hlhs : sumList G.edgePairs (fun p =>
      (if decide (G.deg p.1 = 2) && decide (G.deg p.2 = d) then 1 else 0) +
      (if decide (G.deg p.2 = 2) && decide (G.deg p.1 = d) then 1 else 0)) =
      G.edgeTypeCount 2 d := by
    unfold edgeTypeCount
    rw [countP_eq_sumList]
    congr 1; funext p
    by_cases h1a : G.deg p.1 = 2 <;> by_cases h1b : G.deg p.1 = d <;>
    by_cases h2a : G.deg p.2 = 2 <;> by_cases h2b : G.deg p.2 = d <;>
    simp [h1a, h1b, h2a, h2b, hd, hd.symm]
    all_goals omega
  have hrhs : sumList (List.finRange n) (fun u => sumList (List.finRange n)
      (fun v => if G.adj u v then (if decide (G.deg u = 2) && decide (G.deg v = d) then 1 else 0) else 0)) =
      ((allPairs n).filter (fun p => decide (G.deg p.1 = 2) && decide (G.deg p.2 = d) && G.adj p.1 p.2)).length := by
    unfold allPairs
    have hlen : ∀ {α : Type} (l : List α), l.length = sumList l (fun _ => 1) := by
      intro α l; induction l with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [hlen, sumList_filter, sumList_flatMap]
    simp only [sumList_map]
    congr 1; funext u; congr 1; funext v
    by_cases hu : G.deg u = 2 <;> by_cases hv : G.deg v = d <;> cases G.adj u v <;> simp [hu, hv]
  rw [← hlhs, h1, hrhs]

end SimpleGraph

namespace SimpleGraph

private theorem sumList_congr_mem {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem filter_length_eq_sumList {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumList l (fun x => if p x then 1 else 0) := by
  have h1 : (l.filter p).length = sumList (l.filter p) (fun _ => 1) := by
    induction (l.filter p) with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
  rw [h1, sumList_filter]

private theorem uniq_nbr_of_deg1 {n : Nat} (G : SimpleGraph n) {a b c : Fin n}
    (hda : G.deg a = 1) (hab : G.adj a b = true) (hac : G.adj a c = true) : b = c := by
  apply Classical.byContradiction
  intro hbc
  have hc2 : 2 ≤ (List.finRange n).countP (G.adj a) := by
    have hsub : ∀ l : List (Fin n), b ∈ l → c ∈ l → b ≠ c → 2 ≤ l.countP (G.adj a) := by
      intro l hb hc hne_bc
      induction l with
      | nil => simp at hb
      | cons y ys ih =>
        simp only [List.countP_cons]
        rcases List.mem_cons.mp hb with rfl | hby
        · have hcy : c ∈ ys := by
            rcases List.mem_cons.mp hc with rfl | h
            · exact False.elim (hne_bc rfl)
            · exact h
          have h1 := countP_pos_of_mem ys (G.adj a) hcy hac
          simp only [hab, ↓reduceIte]; omega
        · rcases List.mem_cons.mp hc with rfl | hcy
          · have h1 := countP_pos_of_mem ys (G.adj a) hby hab
            simp only [hac, ↓reduceIte]; omega
          · have hys := ih hby hcy
            by_cases hay : G.adj a y = true
            · simp only [hay, ↓reduceIte]; omega
            · simp only [hay, Bool.false_eq_true, ↓reduceIte]; exact hys
    exact hsub (List.finRange n) (List.mem_finRange b) (List.mem_finRange c) hbc
  unfold deg at hda; omega

private theorem dd_bound_helper {n : Nat} (G : SimpleGraph n) (hn : 4 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hiso : G.HasNoIsolated)
    (S2 : Fin n → Bool) (hS2 : S2 = fun v => decide (G.deg v = 2))
    (c : Fin n → Fin n) (hc_adj : ∀ u v : Fin n, S2 u = true → S2 v = true → G.adj u v = true → c u = c v)
    (comps : List (Fin n)) (hcomps_nd : comps.Nodup)
    (Sr : Fin n → Fin n → Bool) (hSr : Sr = fun r v => S2 v && decide (c v = r))
    (hmem_comps : ∀ v : Fin n, S2 v = true → c v ∈ comps)
    (hcomp_verts_pos : ∀ r ∈ comps, 1 ≤ (List.finRange n).countP (Sr r))
    (hcomp_edges_eq : ∀ r ∈ comps,
      (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length = (List.finRange n).countP (Sr r) - 1)
    (compType : Fin n → Nat × Nat)
    (hbndry_props : ∀ r ∈ comps, ∃ u1 w1 u2 w2 : Fin n,
      bndryList G (Sr r) = [(u1, w1), (u2, w2)] ∧
      compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)))
    (d : Nat) (hd : d = 3 ∨ d = 4) (hnd_pos : 0 < G.degCount d) :
    G.edgeTypeCount d d + comps.countP (fun r => decide (compType r = (d, d))) ≤ G.degCount d - 1 := by
  let compsdd := comps.filter (fun r => decide (compType r = (d, d)))
  let Sd : Fin n → Bool := fun v => decide (G.deg v = d) || (S2 v && decide (compType (c v) = (d, d)))
  have hdd_pos_v : ∃ v0 : Fin n, Sd v0 = true := by
    obtain ⟨v0, _, hv0⟩ := exists_mem_of_countP_pos _ _ hnd_pos
    exact ⟨v0, by simp [Sd, hv0]⟩
  have htree_le := tree_subset_edges_le G (by omega) ht Sd hdd_pos_v
  have hcompsdd_nd : compsdd.Nodup := hcomps_nd.filter _
  have hSd_cnt : (List.finRange n).countP Sd =
      G.degCount d + sumList compsdd (fun r => (List.finRange n).countP (Sr r)) := by
    unfold degCount
    simp only [countP_eq_sumList]
    have hp := sumList_partition (List.finRange n) compsdd hcompsdd_nd c
      (fun v => S2 v && decide (compType (c v) = (d, d)))
      (fun v _ hv => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        rw [List.mem_filter]
        exact ⟨hmem_comps v hv.1, decide_eq_true hv.2⟩)
      (fun _ => 1)
    have hsplit : sumList (List.finRange n) (fun x => if Sd x then 1 else 0) =
        sumList (List.finRange n) (fun x => if decide (G.deg x = d) then 1 else 0) +
        sumList (List.finRange n) (fun x => if S2 x && decide (compType (c x) = (d, d)) then 1 else 0) := by
      rw [← sumList_add]
      congr 1; funext x
      by_cases hdx : G.deg x = d
      · have hnx2 : S2 x = false := by rw [hS2]; simp; rcases hd with rfl | rfl <;> omega
        simp [Sd, hdx, hnx2]
      · simp [Sd, hdx]
    rw [hsplit, hp]
    congr 1
    apply sumList_congr_mem
    intro r hr
    have hct_r : compType r = (d, d) := of_decide_eq_true (List.mem_filter.mp hr).2
    congr 1; funext x
    by_cases hcx : c x = r <;> simp [hSr, hcx, hct_r]
  have hSd_edges : (G.edgePairs.filter (fun p => Sd p.1 && Sd p.2)).length =
      G.edgeTypeCount d d + sumList compsdd (fun r => (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length) +
      2 * compsdd.length := by
    rw [filter_length_eq_sumList]
    have hpart_ep : sumList G.edgePairs (fun p => if Sd p.1 && Sd p.2 then 1 else 0) =
        sumList G.edgePairs (fun p => if decide (min (G.deg p.1) (G.deg p.2) = min d d ∧ max (G.deg p.1) (G.deg p.2) = max d d) then 1 else 0) +
        sumList G.edgePairs (fun p => if S2 p.1 && S2 p.2 && decide (compType (c p.1) = (d, d)) then 1 else 0) +
        sumList G.edgePairs (fun p =>
          (if S2 p.1 && decide (G.deg p.2 = d) && decide (compType (c p.1) = (d, d)) then 1 else 0) +
          (if S2 p.2 && decide (G.deg p.1 = d) && decide (compType (c p.2) = (d, d)) then 1 else 0)) := by
      rw [← sumList_add, ← sumList_add]
      apply sumList_congr_mem
      intro p hp_ep
      have hadj : G.adj p.1 p.2 = true := ((mem_edgePairs_iff G p.1 p.2).mp hp_ep).2
      have h1a := hiso p.1; have h1b := hchem p.1
      have h2a := hiso p.2; have h2b := hchem p.2
      rcases (show G.deg p.1 = 1 ∨ G.deg p.1 = 2 ∨ G.deg p.1 = 3 ∨ G.deg p.1 = 4 by omega) with ha | ha | ha | ha <;>
      rcases (show G.deg p.2 = 1 ∨ G.deg p.2 = 2 ∨ G.deg p.2 = 3 ∨ G.deg p.2 = 4 by omega) with hb | hb | hb | hb
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · have heqc := hc_adj p.1 p.2 (by rw [hS2]; simp [ha]) (by rw [hS2]; simp [hb]) hadj
        rcases hd with rfl | rfl <;>
        (by_cases hct : compType (c p.1) = (3, 3) <;> try by_cases hct4 : compType (c p.1) = (4, 4)) <;>
        simp [Sd, *]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
      · rcases hd with rfl | rfl <;> simp [Sd, hS2, ha, hb]
    rw [hpart_ep]
    have ht1 : sumList G.edgePairs (fun p => if decide (min (G.deg p.1) (G.deg p.2) = min d d ∧ max (G.deg p.1) (G.deg p.2) = max d d) then 1 else 0) =
        G.edgeTypeCount d d := by
      unfold edgeTypeCount; rw [countP_eq_sumList]
    have ht2 : sumList G.edgePairs (fun p => if S2 p.1 && S2 p.2 && decide (compType (c p.1) = (d, d)) then 1 else 0) =
        sumList compsdd (fun r => (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length) := by
      have hp := sumList_partition G.edgePairs compsdd hcompsdd_nd (fun p => c p.1)
        (fun p => S2 p.1 && S2 p.2 && decide (compType (c p.1) = (d, d)))
        (fun p _ hv => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rw [List.mem_filter]
          exact ⟨hmem_comps p.1 hv.1.1, decide_eq_true hv.2⟩)
        (fun _ => 1)
      rw [hp]
      apply sumList_congr_mem
      intro r hr
      have hct_r : compType r = (d, d) := of_decide_eq_true (List.mem_filter.mp hr).2
      rw [filter_length_eq_sumList]
      apply sumList_congr_mem
      intro p hp_ep
      have hadj : G.adj p.1 p.2 = true := ((mem_edgePairs_iff G p.1 p.2).mp hp_ep).2
      by_cases hs1 : S2 p.1 = true <;> by_cases hs2 : S2 p.2 = true
      · have heqc := hc_adj p.1 p.2 hs1 hs2 hadj
        rw [hSr]; simp only [hs1, hs2, heqc]
        by_cases hcr : c p.2 = r <;> simp [hcr, hct_r]
      · rw [hSr]; simp [hs1, hs2]
      · rw [hSr]; simp [hs1, hs2]
      · rw [hSr]; simp [hs1, hs2]
    have ht3 : sumList G.edgePairs (fun p =>
          (if S2 p.1 && decide (G.deg p.2 = d) && decide (compType (c p.1) = (d, d)) then 1 else 0) +
          (if S2 p.2 && decide (G.deg p.1 = d) && decide (compType (c p.2) = (d, d)) then 1 else 0)) =
        2 * compsdd.length := by
      have hsym := sum_edgePairs_symm G (fun u v => if S2 u && decide (G.deg v = d) && decide (compType (c u) = (d, d)) then 1 else 0)
      rw [hsym]
      have heq_ap : sumList (List.finRange n) (fun u => sumList (List.finRange n) (fun v =>
            if G.adj u v then (if S2 u && decide (G.deg v = d) && decide (compType (c u) = (d, d)) then 1 else 0) else 0)) =
          sumList (allPairs n) (fun p => if S2 p.1 && decide (G.deg p.2 = d) && G.adj p.1 p.2 && decide (compType (c p.1) = (d, d)) then 1 else 0) := by
        unfold allPairs; rw [sumList_flatMap]; simp only [sumList_map]
        congr 1; funext u; congr 1; funext v
        cases G.adj u v <;> cases S2 u <;> by_cases hv : G.deg v = d <;> by_cases hct : compType (c u) = (d, d) <;> simp [hv, hct]
      rw [heq_ap]
      have hp := sumList_partition (allPairs n) compsdd hcompsdd_nd (fun p => c p.1)
        (fun p => S2 p.1 && decide (G.deg p.2 = d) && G.adj p.1 p.2 && decide (compType (c p.1) = (d, d)))
        (fun p _ hv => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          rw [List.mem_filter]
          exact ⟨hmem_comps p.1 hv.1.1.1, decide_eq_true hv.2⟩)
        (fun _ => 1)
      rw [hp]
      have hlen2 : 2 * compsdd.length = sumList compsdd (fun _ => 2) := by
        clear hcompsdd_nd; induction compsdd with | nil => rfl | cons _ xs ih => simp only [sumList, List.length_cons]; omega
      rw [hlen2]
      apply sumList_congr_mem
      intro r hr
      have hr_c : r ∈ comps := (List.mem_filter.mp hr).1
      have hct_r : compType r = (d, d) := of_decide_eq_true (List.mem_filter.mp hr).2
      obtain ⟨u1, w1, u2, w2, hb, hct'⟩ := hbndry_props r hr_c
      have hdw12 : G.deg w1 = d ∧ G.deg w2 = d := by
        rw [hct_r] at hct'; have := Prod.mk.inj hct'; omega
      have hb_eq : sumList (allPairs n) (fun p =>
            if (S2 p.1 && decide (G.deg p.2 = d) && G.adj p.1 p.2 && decide (compType (c p.1) = (d, d))) && decide (c p.1 = r) then 1 else 0) =
          (bndryList G (Sr r)).countP (fun p => decide (G.deg p.2 = d)) := by
        rw [countP_eq_sumList]
        unfold bndryList
        rw [sumList_filter]
        apply sumList_congr_mem
        intro p _
        by_cases hcr : c p.1 = r
        · by_cases hs1 : S2 p.1 = true <;> by_cases hadj : G.adj p.1 p.2 = true
          · by_cases hdp2 : G.deg p.2 = d
            · have hs2f : S2 p.2 = false := by rw [hS2]; simp; rcases hd with rfl | rfl <;> omega
              rw [hSr]; simp [hs1, hcr, hadj, hdp2, hs2f, hct_r]
            · by_cases hSrp2 : Sr r p.2 = true
              · rw [hSr] at hSrp2 ⊢; simp [hs1, hcr, hadj, hdp2, hSrp2]
              · have hSrp2f := Bool.eq_false_iff.mpr hSrp2
                have hmem_b : p ∈ bndryList G (Sr r) := (mem_bndryList_iff G (Sr r) p.1 p.2).mpr
                  ⟨by rw [hSr]; simp [hs1, hcr], hSrp2f, hadj⟩
                rw [hb] at hmem_b
                rcases List.mem_cons.mp hmem_b with h1e | hrest
                · rw [h1e] at hdp2; exact False.elim (hdp2 hdw12.1)
                · have h2e : p = (u2, w2) := by
                    rcases List.mem_cons.mp hrest with h | h
                    · exact h
                    · simp at h
                  rw [h2e] at hdp2; exact False.elim (hdp2 hdw12.2)
          · rw [hSr]; simp [hs1, hadj]
          · rw [hSr]; simp [hs1]
          · rw [hSr]; simp [hs1]
        · rw [hSr]; simp [hcr]
      rw [hb_eq, hb]
      simp [hdw12.1, hdw12.2]
    rw [ht1, ht2, ht3]
  have hsum_dd_eq : sumList compsdd (fun r => (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length) + compsdd.length =
      sumList compsdd (fun r => (List.finRange n).countP (Sr r)) := by
    have hlen : compsdd.length = sumList compsdd (fun _ => 1) := by
      clear hcompsdd_nd; induction compsdd with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [hlen, ← sumList_add]
    apply sumList_congr_mem
    intro r hr
    have hr_c : r ∈ comps := (List.mem_filter.mp hr).1
    have hce := hcomp_edges_eq r hr_c
    have hpos := hcomp_verts_pos r hr_c
    omega
  have hdd_cnt_eq : comps.countP (fun r => decide (compType r = (d, d))) = compsdd.length := by
    rw [filter_length_eq_sumList, countP_eq_sumList]
  omega

private theorem bndry_props_helper {n : Nat} (G : SimpleGraph n) (hn : 4 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hiso : G.HasNoIsolated) (hk3 : 3 ≤ G.segCount)
    (h34pos : 0 < G.degCount 3 + G.degCount 4)
    (S2 : Fin n → Bool) (hS2 : S2 = fun v => decide (G.deg v = 2))
    (c : Fin n → Fin n) (hc_adj : ∀ u v : Fin n, S2 u = true → S2 v = true → G.adj u v = true → c u = c v)
    (comps : List (Fin n)) (hcomps : comps = (List.finRange n).filter (fun r => S2 r && decide (c r = r)))
    (Sr : Fin n → Fin n → Bool) (hSr : Sr = fun r v => S2 v && decide (c v = r))
    (hcomp_edges_eq : ∀ r ∈ comps,
      (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length = (List.finRange n).countP (Sr r) - 1)
    (hbndry_len2 : ∀ r ∈ comps, (bndryList G (Sr r)).length = 2) :
    ∀ r ∈ comps, ∃ u1 w1 u2 w2 : Fin n,
      bndryList G (Sr r) = [(u1, w1), (u2, w2)] ∧
      w1 ≠ w2 ∧
      G.deg w1 ≠ 2 ∧ G.deg w2 ≠ 2 ∧
      1 ≤ G.deg w1 ∧ G.deg w1 ≤ 4 ∧
      1 ≤ G.deg w2 ∧ G.deg w2 ≤ 4 ∧
      ¬ (G.deg w1 = 1 ∧ G.deg w2 = 1) := by
  intro r hr
  have hl2 := hbndry_len2 r hr
  cases hb : bndryList G (Sr r) with
  | nil => simp [hb] at hl2
  | cons p1 rest =>
    cases rest with
    | nil => simp [hb] at hl2
    | cons p2 rest2 =>
      cases rest2 with
      | cons _ _ => simp [hb] at hl2
      | nil =>
        rcases p1 with ⟨u1, w1⟩
        rcases p2 with ⟨u2, w2⟩
        have hp1 : (u1, w1) ∈ bndryList G (Sr r) := by rw [hb]; exact List.mem_cons_self
        have hp2 : (u2, w2) ∈ bndryList G (Sr r) := by
          rw [hb]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have h1p := (mem_bndryList_iff G (Sr r) u1 w1).mp hp1
        have h2p := (mem_bndryList_iff G (Sr r) u2 w2).mp hp2
        have hnd : (u1, w1) ≠ (u2, w2) := by
          have hndb := nodup_bndryList G (Sr r)
          rw [hb, List.nodup_cons] at hndb
          intro heq; apply hndb.1; rw [heq]; exact List.mem_cons_self
        have hw1_not2 : G.deg w1 ≠ 2 := by
          intro hd2
          have hS2w : S2 w1 = true := by rw [hS2]; exact decide_eq_true hd2
          have hS2u : S2 u1 = true := by rw [hSr] at h1p; exact (Bool.and_eq_true _ _ |>.mp h1p.1).1
          have hcw : c w1 = c u1 := (hc_adj u1 w1 hS2u hS2w h1p.2.2).symm
          have hcu : c u1 = r := by rw [hSr] at h1p; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1p.1).2
          have hSrw : Sr r w1 = true := by rw [hSr]; simp [hS2w, hcw, hcu]
          rw [h1p.2.1] at hSrw; contradiction
        have hw2_not2 : G.deg w2 ≠ 2 := by
          intro hd2
          have hS2w : S2 w2 = true := by rw [hS2]; exact decide_eq_true hd2
          have hS2u : S2 u2 = true := by rw [hSr] at h2p; exact (Bool.and_eq_true _ _ |>.mp h2p.1).1
          have hcw : c w2 = c u2 := (hc_adj u2 w2 hS2u hS2w h2p.2.2).symm
          have hcu : c u2 = r := by rw [hSr] at h2p; exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2p.1).2
          have hSrw : Sr r w2 = true := by rw [hSr]; simp [hS2w, hcw, hcu]
          rw [h2p.2.1] at hSrw; contradiction
        have hww : w1 ≠ w2 := by
          intro hweq; subst hweq
          have hu_ne : u1 ≠ u2 := by intro hueq; subst hueq; exact hnd rfl
          let S' : Fin n → Bool := fun v => Sr r v || decide (v = w1)
          have hr_Sr : Sr r r = true := by
            rw [hcomps] at hr
            have hrf := (List.mem_filter.mp hr).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
            rw [hSr]; simp [hrf.1, hrf.2]
          have hle' := tree_subset_edges_le G (by omega) ht S' ⟨r, by simp [S', hr_Sr]⟩
          have hcnt' : (List.finRange n).countP S' = (List.finRange n).countP (Sr r) + 1 := by
            simp only [countP_eq_sumList]
            have h1w : (List.finRange n).countP (fun v => decide (v = w1)) = 1 := countP_finRange_eq_one w1
            rw [countP_eq_sumList] at h1w
            conv => rhs; arg 2; rw [← h1w]
            rw [← sumList_add]
            congr 1; funext v
            by_cases hvw : v = w1
            · rw [hvw]; simp [S', h1p.2.1]
            · simp [S', hvw]
          let e1 := if u1.val < w1.val then (u1, w1) else (w1, u1)
          let e2 := if u2.val < w1.val then (u2, w1) else (w1, u2)
          have he1_ne_w : u1 ≠ w1 := by
            intro h; subst h; rw [G.loopless] at h1p; exact Bool.false_ne_true h1p.2.2
          have he2_ne_w : u2 ≠ w1 := by
            intro h; subst h; rw [G.loopless] at h2p; exact Bool.false_ne_true h2p.2.2
          have he1_ep : e1 ∈ G.edgePairs.filter (fun p => S' p.1 && S' p.2) := by
            by_cases hlt : u1.val < w1.val
            · have he1 : e1 = (u1, w1) := by dsimp [e1]; simp [hlt]
              rw [he1, List.mem_filter, mem_edgePairs_iff]
              exact ⟨⟨hlt, h1p.2.2⟩, by simp [S', h1p.1]⟩
            · have hlt2 : w1.val < u1.val := by
                have hne : u1.val ≠ w1.val := fun h => he1_ne_w (Fin.ext h)
                omega
              have hadj2 : G.adj w1 u1 = true := by rw [G.symm]; exact h1p.2.2
              have he1 : e1 = (w1, u1) := by dsimp [e1]; simp [hlt]
              rw [he1, List.mem_filter, mem_edgePairs_iff]
              exact ⟨⟨hlt2, hadj2⟩, by simp [S', h1p.1]⟩
          have he2_ep : e2 ∈ G.edgePairs.filter (fun p => S' p.1 && S' p.2) := by
            by_cases hlt : u2.val < w1.val
            · have he2 : e2 = (u2, w1) := by dsimp [e2]; simp [hlt]
              rw [he2, List.mem_filter, mem_edgePairs_iff]
              exact ⟨⟨hlt, h2p.2.2⟩, by simp [S', h2p.1]⟩
            · have hlt2 : w1.val < u2.val := by
                have hne : u2.val ≠ w1.val := fun h => he2_ne_w (Fin.ext h)
                omega
              have hadj2 : G.adj w1 u2 = true := by rw [G.symm]; exact h2p.2.2
              have he2 : e2 = (w1, u2) := by dsimp [e2]; simp [hlt]
              rw [he2, List.mem_filter, mem_edgePairs_iff]
              exact ⟨⟨hlt2, hadj2⟩, by simp [S', h2p.1]⟩
          have he12_ne : e1 ≠ e2 := by
            intro heq
            have h1w : Sr r w1 = false := h1p.2.1
            by_cases hlt1 : u1.val < w1.val <;> by_cases hlt2 : u2.val < w1.val
            · simp [e1, e2, hlt1, hlt2] at heq; exact hu_ne heq
            · simp [e1, e2, hlt1, hlt2] at heq; rcases heq with ⟨rfl, _⟩; rw [h1w] at h1p; exact Bool.false_ne_true h1p.1
            · simp [e1, e2, hlt1, hlt2] at heq; rcases heq with ⟨rfl, _⟩; rw [h1w] at h2p; exact Bool.false_ne_true h2p.1
            · simp [e1, e2, hlt1, hlt2] at heq; exact hu_ne heq
          have hlen_ge : (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length + 2 ≤
              (G.edgePairs.filter (fun p => S' p.1 && S' p.2)).length := by
            rw [filter_length_eq_sumList, filter_length_eq_sumList]
            have hle_pt : ∀ p : Fin n × Fin n,
                (if Sr r p.1 && Sr r p.2 then 1 else 0) +
                (if decide (p = e1) then 1 else 0) +
                (if decide (p = e2) then 1 else 0) ≤
                (if S' p.1 && S' p.2 then 1 else 0) := by
              intro p
              by_cases hp1 : p = e1
              · subst hp1
                have hSrF : (Sr r e1.1 && Sr r e1.2) = false := by
                  by_cases hlt : u1.val < w1.val <;> simp [e1, hlt, h1p.2.1]
                have hS'T : (S' e1.1 && S' e1.2) = true := (List.mem_filter.mp he1_ep).2
                simp [hSrF, hS'T, he12_ne]
              · by_cases hp2 : p = e2
                · subst hp2
                  have hSrF : (Sr r e2.1 && Sr r e2.2) = false := by
                    by_cases hlt : u2.val < w1.val <;> simp [e2, hlt, h2p.2.1]
                  have hS'T : (S' e2.1 && S' e2.2) = true := (List.mem_filter.mp he2_ep).2
                  simp [hSrF, hS'T, hp1]
                · by_cases hSrT : (Sr r p.1 && Sr r p.2) = true
                  · have hS'T : (S' p.1 && S' p.2) = true := by
                      have hSr' := (Bool.and_eq_true _ _).mp hSrT
                      simp [S', hSr'.1, hSr'.2]
                    simp [hp1, hp2, hSrT, hS'T]
                  · have hSrF := Bool.eq_false_iff.mpr hSrT
                    simp [hp1, hp2, hSrF]
            have hsum_le := sumList_le_sumList G.edgePairs _ _ hle_pt
            have hmem_e1 : e1 ∈ G.edgePairs := (List.mem_filter.mp he1_ep).1
            have hmem_e2 : e2 ∈ G.edgePairs := (List.mem_filter.mp he2_ep).1
            have hc1 : sumList G.edgePairs (fun p => if decide (p = e1) then 1 else 0) = 1 := by
              rw [← countP_eq_sumList]
              exact countP_eq_one_of_nodup G.edgePairs e1 (nodup_edgePairs G) hmem_e1
            have hc2 : sumList G.edgePairs (fun p => if decide (p = e2) then 1 else 0) = 1 := by
              rw [← countP_eq_sumList]
              exact countP_eq_one_of_nodup G.edgePairs e2 (nodup_edgePairs G) hmem_e2
            rw [sumList_add, sumList_add, hc1, hc2] at hsum_le
            exact hsum_le
          have hce := hcomp_edges_eq r hr
          omega
        have hnot11 : ¬ (G.deg w1 = 1 ∧ G.deg w2 = 1) := by
          rintro ⟨hdw1, hdw2⟩
          let S'' : Fin n → Bool := fun v => Sr r v || decide (v = w1) || decide (v = w2)
          have hclosed : ∀ a b : Fin n, S'' a = true → G.adj a b = true → S'' b = true := by
            intro a b ha hab
            have ha' : Sr r a = true ∨ a = w1 ∨ a = w2 := by
              simp only [S'', Bool.or_eq_true, decide_eq_true_eq] at ha
              rcases ha with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            rcases ha' with hSra | haw1 | haw2
            · by_cases hSrb : Sr r b = true
              · simp [S'', hSrb]
              · have hSrbf : Sr r b = false := Bool.eq_false_iff.mpr hSrb
                have hmem_ab : (a, b) ∈ bndryList G (Sr r) :=
                  (mem_bndryList_iff G (Sr r) a b).mpr ⟨hSra, hSrbf, hab⟩
                rw [hb] at hmem_ab
                rcases List.mem_cons.mp hmem_ab with h1e | hrest
                · have hbw : b = w1 := (Prod.mk.inj h1e).2
                  simp [S'', hbw]
                · have h2e : (a, b) = (u2, w2) := by
                    rcases List.mem_cons.mp hrest with h | h
                    · exact h
                    · simp at h
                  have hbw : b = w2 := (Prod.mk.inj h2e).2
                  simp [S'', hbw]
            · rw [haw1] at hab
              have hadj_w1 : G.adj w1 u1 = true := by rw [G.symm]; exact h1p.2.2
              have hbu : b = u1 := uniq_nbr_of_deg1 G hdw1 hab hadj_w1
              subst hbu; simp [S'', h1p.1]
            · rw [haw2] at hab
              have hadj_w2 : G.adj w2 u2 = true := by rw [G.symm]; exact h2p.2.2
              have hbu : b = u2 := uniq_nbr_of_deg1 G hdw2 hab hadj_w2
              subst hbu; simp [S'', h2p.1]
          have hexz : ∃ z : Fin n, 3 ≤ G.deg z := by
            by_cases h3p : 0 < G.degCount 3
            · obtain ⟨z, _, hdz⟩ := exists_mem_of_countP_pos _ _ h3p
              exact ⟨z, by have := of_decide_eq_true hdz; omega⟩
            · have h4p : 0 < G.degCount 4 := by omega
              obtain ⟨z, _, hdz⟩ := exists_mem_of_countP_pos _ _ h4p
              exact ⟨z, by have := of_decide_eq_true hdz; omega⟩
          rcases hexz with ⟨z, hdz⟩
          have hr_Sr : Sr r r = true := by
            rw [hcomps] at hr
            have hrf := (List.mem_filter.mp hr).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
            rw [hSr]; simp [hrf.1, hrf.2]
          have hS''_r : S'' r = true := by simp [S'', hr_Sr]
          have hreach : ∀ w : Fin n, G.Reachable r w → S'' w = true := by
            intro w hw
            induction hw with
            | refl => exact hS''_r
            | @step a b _ hab ih => exact hclosed a b ih hab
          have hS''_z := hreach z (ht.1 r z)
          simp only [S'', Bool.or_eq_true, decide_eq_true_eq] at hS''_z
          rcases hS''_z with (hSrz | rfl) | rfl
          · have hdz2 : G.deg z = 2 := by
              rw [hSr] at hSrz
              have hS2z : S2 z = true := (Bool.and_eq_true _ _ |>.mp hSrz).1
              rw [hS2] at hS2z
              exact of_decide_eq_true hS2z
            omega
          · omega
          · omega
        exact ⟨u1, w1, u2, w2, rfl, hww, hw1_not2, hw2_not2, hiso w1, hchem w1, hiso w2, hchem w2, hnot11⟩

private theorem v2_components_summary {n : Nat} (G : SimpleGraph n) (hn : 4 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hk3 : 3 ≤ G.segCount) :
    ∃ s13 s14 s33 s34 s44 : Nat,
      s13 + s14 + s33 + s34 + s44 + G.edgeTypeCount 2 2 = G.degCount 2 ∧
      G.edgeTypeCount 1 2 = s13 + s14 ∧
      G.edgeTypeCount 2 3 = s13 + 2 * s33 + s34 ∧
      G.edgeTypeCount 2 4 = s14 + s34 + 2 * s44 ∧
      (0 < G.degCount 3 → G.edgeTypeCount 3 3 + s33 ≤ G.degCount 3 - 1) ∧
      (0 < G.degCount 4 → G.edgeTypeCount 4 4 + s44 ≤ G.degCount 4 - 1) ∧
      (0 < n - G.segCount - 1 → 0 < s13 + s14 + s33 + s34 + s44) := by
  have hiso := isConnected_hasNoIsolated G (by omega) ht.1
  have hdegs := isTree_deg_and_seg_eqs G (by omega) ht hchem
  have hm11 := isTree_no_deg1_deg1_when_n_ge3 G (by omega) ht
  have h1 := G.deg1_type_eq hiso hchem
  have h2 := G.deg2_type_eq hiso hchem
  have h3 := G.deg3_type_eq hiso hchem
  have h4 := G.deg4_type_eq hiso hchem
  have he := G.edgeCount_eq_sum_types hiso hchem
  -- Define V2-components via Union-Find on L2
  let S2 : Fin n → Bool := fun v => decide (G.deg v = 2)
  let L2 := G.edgePairs.filter (fun p => S2 p.1 && S2 p.2)
  let c := foldRep (fun x => x) L2
  have hc_idemp : IsIdemp c := isIdemp_foldRep isIdemp_id L2
  have hL2_sub : ∀ p ∈ L2, S2 p.1 = true ∧ S2 p.2 = true := by
    intro p hp; have hf := (List.mem_filter.mp hp).2; simp only [Bool.and_eq_true] at hf; exact hf
  have hprops := foldRep_subset_props S2 L2 hL2_sub (fun x => x) (fun _ _ => rfl) (fun _ h => h)
  have hc_out : ∀ v, S2 v = false → c v = v := hprops.1
  have hc_in : ∀ v, S2 v = true → S2 (c v) = true := hprops.2
  have hc_adj : ∀ u v : Fin n, S2 u = true → S2 v = true → G.adj u v = true → c u = c v := by
    intro u v hu hv huv
    have hne : u ≠ v := by intro heq; subst heq; rw [G.loopless] at huv; contradiction
    have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
    by_cases hlt : u.val < v.val
    · have hp : (u, v) ∈ L2 := List.mem_filter.mpr ⟨(mem_edgePairs_iff G u v).mpr ⟨hlt, huv⟩, by simp [hu, hv]⟩
      exact foldRep_mem_eq L2 (fun x => x) hp
    · have hlt2 : v.val < u.val := by omega
      have huv2 : G.adj v u = true := by rw [G.symm]; exact huv
      have hp : (v, u) ∈ L2 := List.mem_filter.mpr ⟨(mem_edgePairs_iff G v u).mpr ⟨hlt2, huv2⟩, by simp [hu, hv]⟩
      exact (foldRep_mem_eq L2 (fun x => x) hp).symm
  let comps := (List.finRange n).filter (fun r => S2 r && decide (c r = r))
  have hcomps_nd : comps.Nodup := (List.nodup_finRange n).filter _
  let Sr : Fin n → Fin n → Bool := fun r v => S2 v && decide (c v = r)
  have hmem_comps : ∀ v : Fin n, S2 v = true → c v ∈ comps := by
    intro v hv
    rw [List.mem_filter]
    refine ⟨List.mem_finRange (c v), ?_⟩
    simp [hc_in v hv, hc_idemp v]
  -- Partition countP S2 and L2.length over comps
  have hS2_part : (List.finRange n).countP S2 = sumList comps (fun r => (List.finRange n).countP (Sr r)) := by
    rw [countP_eq_sumList]
    have hp := sumList_partition (List.finRange n) comps hcomps_nd c S2 (fun v _ hv => hmem_comps v hv) (fun _ => 1)
    rw [hp]
    congr 1; funext r
    rw [countP_eq_sumList]
  have hL2_part : L2.length = sumList comps (fun r => (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length) := by
    have hL2_len : L2.length = sumList G.edgePairs (fun p => if S2 p.1 && S2 p.2 then 1 else 0) :=
      filter_length_eq_sumList G.edgePairs _
    rw [hL2_len]
    have hp := sumList_partition G.edgePairs comps hcomps_nd (fun p => c p.1) (fun p => S2 p.1 && S2 p.2)
      (fun p _ hp => hmem_comps p.1 (Bool.and_eq_true _ _ |>.mp hp).1) (fun _ => 1)
    rw [hp]
    congr 1; funext r
    rw [filter_length_eq_sumList]
    apply sumList_congr_mem
    intro p hp_ep
    have hadj : G.adj p.1 p.2 = true := ((mem_edgePairs_iff G p.1 p.2).mp hp_ep).2
    by_cases hs1 : S2 p.1 = true <;> by_cases hs2 : S2 p.2 = true
    · have heqc := hc_adj p.1 p.2 hs1 hs2 hadj
      by_cases hcr : c p.1 = r <;> simp [Sr, hs1, hs2, heqc]
    · simp [Sr, hs1, hs2]
    · simp [Sr, hs1, hs2]
    · simp [Sr, hs1, hs2]
  -- By balance on L2, every component r ∈ comps has L_{Sr r}.length = countP (Sr r) - 1
  have hL2_bal := foldRep_filter_balance G (by omega) ht (fun p => S2 p.1 && S2 p.2)
  have hfixed_c : fixedCount c = (List.finRange n).countP (fun x => !S2 x) + comps.length := by
    unfold fixedCount
    rw [filter_length_eq_sumList, countP_eq_sumList, countP_eq_sumList, ← sumList_add]
    congr 1; funext x
    by_cases hs : S2 x = true
    · simp [hs]
    · have hsf : S2 x = false := Bool.eq_false_iff.mpr hs
      have hcx : c x = x := hc_out x hsf
      simp [hsf, hcx]
  have hS2_compl : (List.finRange n).countP S2 + (List.finRange n).countP (fun x => !S2 x) = n := by
    simp only [countP_eq_sumList]; rw [← sumList_add]
    have h1 : sumList (List.finRange n) (fun x => (if S2 x = true then 1 else 0) + (if (!S2 x) = true then 1 else 0)) =
        sumList (List.finRange n) (fun _ => 1) := by
      congr 1; funext x; cases S2 x <;> simp
    have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
      intro α l; induction l with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [h1, hlen, List.length_finRange]
  have hcomp_verts_pos : ∀ r ∈ comps, 1 ≤ (List.finRange n).countP (Sr r) := by
    intro r hr
    have hrf := (List.mem_filter.mp hr).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
    exact countP_pos_of_mem (List.finRange n) (Sr r) (List.mem_finRange r) (by simp [Sr, hrf.1, hrf.2])
  have hS2_sub_comps : (List.finRange n).countP S2 =
      sumList comps (fun r => (List.finRange n).countP (Sr r) - 1) + comps.length := by
    rw [hS2_part]
    have hlen : comps.length = sumList comps (fun _ => 1) := by
      clear hcomps_nd; induction comps with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [hlen, ← sumList_add]
    apply sumList_congr_mem
    intro r hr
    have hpos := hcomp_verts_pos r hr
    omega
  have hL2_sum_eq : sumList comps (fun r => (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length) =
      sumList comps (fun r => (List.finRange n).countP (Sr r) - 1) := by
    have hbal' : L2.length + fixedCount c = n := hL2_bal
    have hL2_cnt : L2.length = (List.finRange n).countP S2 - comps.length := by omega
    rw [← hL2_part, hL2_cnt, hS2_sub_comps]
    omega
  have hcomp_edges_eq : ∀ r ∈ comps,
      (G.edgePairs.filter (fun p => Sr r p.1 && Sr r p.2)).length = (List.finRange n).countP (Sr r) - 1 := by
    apply forall_eq_of_sumList_eq_of_le comps
    · intro r hr
      exact tree_subset_edges_le G (by omega) ht (Sr r) ⟨r, by
        have hrf := (List.mem_filter.mp hr).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hrf
        simp [Sr, hrf.1, hrf.2]⟩
    · exact hL2_sum_eq
  -- Hence every component r ∈ comps has boundary length = 2
  have hbndry_len2 : ∀ r ∈ comps, (bndryList G (Sr r)).length = 2 := by
    intro r hr
    have hds := deg_sum_subset_eq G (Sr r)
    have h2a : sumList (List.finRange n) (fun u => if Sr r u then G.deg u else 0) =
        sumList (List.finRange n) (fun u => if Sr r u then 2 else 0) := by
      congr 1; funext u
      by_cases hru : Sr r u = true
      · have hS2u : S2 u = true := (Bool.and_eq_true _ _ |>.mp hru).1
        have hdu : G.deg u = 2 := of_decide_eq_true hS2u
        simp [hru, hdu]
      · have hruf : Sr r u = false := Bool.eq_false_iff.mpr hru
        simp [hruf]
    rw [sumList_const_mul] at h2a
    have hce := hcomp_edges_eq r hr
    have hpos := hcomp_verts_pos r hr
    omega
  -- Characterize the 2 boundary edges of every component r ∈ comps
  have hbndry_props : ∀ r ∈ comps, ∃ u1 w1 u2 w2 : Fin n,
      bndryList G (Sr r) = [(u1, w1), (u2, w2)] ∧
      w1 ≠ w2 ∧
      G.deg w1 ≠ 2 ∧ G.deg w2 ≠ 2 ∧
      1 ≤ G.deg w1 ∧ G.deg w1 ≤ 4 ∧
      1 ≤ G.deg w2 ∧ G.deg w2 ≤ 4 ∧
      ¬ (G.deg w1 = 1 ∧ G.deg w2 = 1) :=
    bndry_props_helper G hn ht hchem hiso hk3 (by omega) S2 rfl c hc_adj comps rfl Sr rfl hcomp_edges_eq hbndry_len2
  let compType : Fin n → Nat × Nat := fun r =>
    match bndryList G (Sr r) with
    | [(_, w1), (_, w2)] => (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2))
    | _ => (0, 0)
  have hcompType_mem : ∀ r ∈ comps,
      compType r = (1, 3) ∨ compType r = (1, 4) ∨
      compType r = (3, 3) ∨ compType r = (3, 4) ∨ compType r = (4, 4) := by
    intro r hr
    obtain ⟨u1, w1, u2, w2, hb, _, hw1n2, hw2n2, hw1lo, hw1hi, hw2lo, hw2hi, hnot11⟩ := hbndry_props r hr
    have hct : compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)) := by
      simp [compType, hb]
    rw [hct]
    rcases (show G.deg w1 = 1 ∨ G.deg w1 = 3 ∨ G.deg w1 = 4 by omega) with ha | ha | ha <;>
    rcases (show G.deg w2 = 1 ∨ G.deg w2 = 3 ∨ G.deg w2 = 4 by omega) with hb' | hb' | hb' <;>
    simp [ha, hb']
    exact False.elim (hnot11 ⟨ha, hb'⟩)
  let s13 := comps.countP (fun r => decide (compType r = (1, 3)))
  let s14 := comps.countP (fun r => decide (compType r = (1, 4)))
  let s33 := comps.countP (fun r => decide (compType r = (3, 3)))
  let s34 := comps.countP (fun r => decide (compType r = (3, 4)))
  let s44 := comps.countP (fun r => decide (compType r = (4, 4)))
  have hcomps_eq_sum_s : comps.length = s13 + s14 + s33 + s34 + s44 := by
    dsimp only [s13, s14, s33, s34, s44]
    simp only [countP_eq_sumList]
    have hlen : comps.length = sumList comps (fun _ => 1) := by
      clear hcomps_nd; induction comps with | nil => rfl | cons _ xs ih => simp [sumList, ih]; omega
    rw [hlen, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
    apply sumList_congr_mem
    intro r hr
    rcases hcompType_mem r hr with h | h | h | h | h <;> simp [h]
  -- Compute edgeTypeCount 2 1 (= m12), 2 3 (= m23), 2 4 (= m24) by summing over comps
  have hm2d : ∀ d : Nat, d ≠ 2 →
      G.edgeTypeCount 2 d = sumList comps (fun r =>
        (bndryList G (Sr r)).countP (fun p => decide (G.deg p.2 = d))) := by
    intro d hd
    rw [edgeTypeCount_2d_eq G d hd, filter_length_eq_sumList]
    have hp := sumList_partition (allPairs n) comps hcomps_nd (fun p => c p.1)
      (fun p => decide (G.deg p.1 = 2) && decide (G.deg p.2 = d) && G.adj p.1 p.2)
      (fun p _ hp => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact hmem_comps p.1 (decide_eq_true hp.1.1))
      (fun _ => 1)
    rw [hp]
    congr 1; funext r
    rw [countP_eq_sumList]
    unfold bndryList
    rw [sumList_filter]
    apply sumList_congr_mem
    intro p _
    by_cases hp1 : G.deg p.1 = 2 <;> by_cases hp2 : G.deg p.2 = d <;>
    by_cases hadj : G.adj p.1 p.2 = true <;> by_cases hcr : c p.1 = r
    · simp [S2, Sr, hp1, hp2, hadj, hcr, hd]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
    · simp [S2, Sr, hp1, hp2, hadj, hcr]
  have hm12_eq : G.edgeTypeCount 1 2 = s13 + s14 := by
    have h21 := hm2d 1 (by omega)
    have hsym : G.edgeTypeCount 1 2 = G.edgeTypeCount 2 1 := by
      unfold edgeTypeCount; simp
    rw [hsym, h21]
    dsimp only [s13, s14]
    simp only [countP_eq_sumList]
    rw [← sumList_add]
    apply sumList_congr_mem
    intro r hr
    obtain ⟨u1, w1, u2, w2, hb, _, _, _, _, _, _, _, hnot11⟩ := hbndry_props r hr
    have hct : compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)) := by simp [compType, hb]
    rw [hb, hct]
    simp only [sumList]
    rcases (show G.deg w1 = 1 ∨ G.deg w1 = 3 ∨ G.deg w1 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with ha | ha | ha <;>
    rcases (show G.deg w2 = 1 ∨ G.deg w2 = 3 ∨ G.deg w2 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with hb' | hb' | hb' <;>
    simp [ha, hb']
    exact False.elim (hnot11 ⟨ha, hb'⟩)
  have hm23_eq : G.edgeTypeCount 2 3 = s13 + 2 * s33 + s34 := by
    have h23 := hm2d 3 (by omega)
    rw [h23]
    dsimp only [s13, s33, s34]
    rw [← sumList_const_mul, countP_eq_sumList, countP_eq_sumList]
    rw [← sumList_add, ← sumList_add]
    apply sumList_congr_mem
    intro r hr
    obtain ⟨u1, w1, u2, w2, hb, _, _, _, _, _, _, _, hnot11⟩ := hbndry_props r hr
    have hct : compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)) := by simp [compType, hb]
    rw [hb, hct]
    simp only [countP_eq_sumList, sumList]
    rcases (show G.deg w1 = 1 ∨ G.deg w1 = 3 ∨ G.deg w1 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with ha | ha | ha <;>
    rcases (show G.deg w2 = 1 ∨ G.deg w2 = 3 ∨ G.deg w2 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with hb' | hb' | hb' <;>
    simp [ha, hb']
  have hm24_eq : G.edgeTypeCount 2 4 = s14 + s34 + 2 * s44 := by
    have h24 := hm2d 4 (by omega)
    rw [h24]
    dsimp only [s14, s34, s44]
    rw [← sumList_const_mul, countP_eq_sumList, countP_eq_sumList]
    rw [← sumList_add, ← sumList_add]
    apply sumList_congr_mem
    intro r hr
    obtain ⟨u1, w1, u2, w2, hb, _, _, _, _, _, _, _, hnot11⟩ := hbndry_props r hr
    have hct : compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)) := by simp [compType, hb]
    rw [hb, hct]
    simp only [countP_eq_sumList, sumList]
    rcases (show G.deg w1 = 1 ∨ G.deg w1 = 3 ∨ G.deg w1 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with ha | ha | ha <;>
    rcases (show G.deg w2 = 1 ∨ G.deg w2 = 3 ∨ G.deg w2 = 4 by
      have := hcompType_mem r hr; rw [hct] at this; omega) with hb' | hb' | hb' <;>
    simp [ha, hb']
  have hbndry_ct : ∀ r ∈ comps, ∃ u1 w1 u2 w2 : Fin n,
      bndryList G (Sr r) = [(u1, w1), (u2, w2)] ∧
      compType r = (min (G.deg w1) (G.deg w2), max (G.deg w1) (G.deg w2)) := by
    intro r hr
    obtain ⟨u1, w1, u2, w2, hb, _⟩ := hbndry_props r hr
    exact ⟨u1, w1, u2, w2, hb, by simp [compType, hb]⟩
  have he33_le : 0 < G.degCount 3 → G.edgeTypeCount 3 3 + s33 ≤ G.degCount 3 - 1 :=
    dd_bound_helper G hn ht hchem hiso S2 rfl c hc_adj comps hcomps_nd Sr rfl hmem_comps
      hcomp_verts_pos hcomp_edges_eq compType hbndry_ct 3 (Or.inl rfl)
  have he44_le : 0 < G.degCount 4 → G.edgeTypeCount 4 4 + s44 ≤ G.degCount 4 - 1 :=
    dd_bound_helper G hn ht hchem hiso S2 rfl c hc_adj comps hcomps_nd Sr rfl hmem_comps
      hcomp_verts_pos hcomp_edges_eq compType hbndry_ct 4 (Or.inr rfl)
  have hn2_s2 : G.degCount 2 = (List.finRange n).countP S2 := rfl
  have hbal' : L2.length + fixedCount c = n := hL2_bal
  have hm22_eq : s13 + s14 + s33 + s34 + s44 + G.edgeTypeCount 2 2 = G.degCount 2 := by
    omega
  have hs_pos : 0 < n - G.segCount - 1 → 0 < s13 + s14 + s33 + s34 + s44 := by
    intro hn2p
    have hn2_eq : G.degCount 2 = n - G.segCount - 1 := hdegs.2.2.2.2.1
    have hn2_pos : 0 < (List.finRange n).countP S2 := by omega
    obtain ⟨v0, _, hv0⟩ := exists_mem_of_countP_pos _ _ hn2_pos
    have hmem_c : c v0 ∈ comps := hmem_comps v0 hv0
    have hcomps_pos : 0 < comps.length := by
      cases hc : comps with
      | nil => rw [hc] at hmem_c; simp at hmem_c
      | cons _ _ => simp [List.length_cons]
    omega
  exact ⟨s13, s14, s33, s34, s44, hm22_eq, hm12_eq, hm23_eq, hm24_eq, he33_le, he44_le, hs_pos⟩

private theorem exists_segmentDecomp_arith
    (n k n1 n2 n3 n4 m12 m13 m14 m22 m23 m24 m33 m34 m44 s13 s14 s33 s34 s44 : Nat)
    (hk3 : 3 ≤ k) (hk_le : k + 1 ≤ n) (hn1 : n1 = 2 + n3 + 2 * n4)
    (hk_eq : k = 1 + 2 * n3 + 3 * n4) (hn2_eq : n2 = n - k - 1)
    (h1 : n1 = m12 + m13 + m14)
    (h2 : 2 * n2 = m12 + 2 * m22 + m23 + m24)
    (h3 : 3 * n3 = m13 + m23 + 2 * m33 + m34)
    (h4 : 4 * n4 = m14 + m24 + m34 + 2 * m44)
    (hm22 : s13 + s14 + s33 + s34 + s44 + m22 = n2)
    (hm12 : m12 = s13 + s14) (hm23 : m23 = s13 + 2 * s33 + s34) (hm24 : m24 = s14 + s34 + 2 * s44)
    (he33 : 0 < n3 → m33 + s33 ≤ n3 - 1) (he44 : 0 < n4 → m44 + s44 ≤ n4 - 1)
    (hs_pos : 0 < n - k - 1 → 0 < s13 + s14 + s33 + s34 + s44) :
    ∃ D : SegmentDecomp n k,
      D.n3 = n3 ∧ D.n4 = n4 ∧ D.m22 = m22 ∧
      D.euRadVec =
      RadVec.add (RadVec.smul (m12 : Int) (euBasis 1 2)) (
      RadVec.add (RadVec.smul (m13 : Int) (euBasis 1 3)) (
      RadVec.add (RadVec.smul (m14 : Int) (euBasis 1 4)) (
      RadVec.add (RadVec.smul (m22 : Int) (euBasis 2 2)) (
      RadVec.add (RadVec.smul (m23 : Int) (euBasis 2 3)) (
      RadVec.add (RadVec.smul (m24 : Int) (euBasis 2 4)) (
      RadVec.add (RadVec.smul (m33 : Int) (euBasis 3 3)) (
      RadVec.add (RadVec.smul (m34 : Int) (euBasis 3 4))
                 (RadVec.smul (m44 : Int) (euBasis 4 4))))))))) := by
  have h_l3 : 2 * (m33 + s33) + (m34 + s34) ≤ 3 * n3 := by omega
  have h_l4 : (m34 + s34) + 2 * (m44 + s44) ≤ 4 * n4 := by omega
  have h_esum : (m33 + s33) + (m34 + s34) + (m44 + s44) = n3 + n4 - 1 := by omega
  have h_e34p : 0 < n3 → 0 < n4 → 1 ≤ m34 + s34 := fun h3p h4p => by
    have ha := he33 h3p; have hb := he44 h4p; omega
  have hs13 : s13 ≤ 3 * n3 - 2 * (m33 + s33) - (m34 + s34) := by omega
  have hs14 : s14 ≤ 4 * n4 - 2 * (m44 + s44) - (m34 + s34) := by omega
  have hn2_s : s13 + s14 + s33 + s34 + s44 + m22 = n - k - 1 := by omega
  refine ⟨⟨n3, n4, m33 + s33, m34 + s34, m44 + s44, s13, s14, s33, s34, s44, m22,
      hk3, hk_le, hk_eq, h_esum, h_l3, h_l4, he33, he44, h_e34p,
      Nat.le_add_left s33 _, Nat.le_add_left s34 _, Nat.le_add_left s44 _,
      hs13, hs14, hn2_s, hs_pos⟩,
    rfl, rfl, rfl, ?_⟩
  have hm13_eq : 3 * n3 - 2 * (m33 + s33) - (m34 + s34) - s13 = m13 := by omega
  have hm14_eq : 4 * n4 - 2 * (m44 + s44) - (m34 + s34) - s14 = m14 := by omega
  unfold SegmentDecomp.euRadVec
  dsimp only
  rw [hm13_eq, hm14_eq, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, ← hm12, ← hm23, ← hm24]

theorem exists_segmentDecomp {n : Nat} (G : SimpleGraph n) (hn : 4 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hk3 : 3 ≤ G.segCount) :
    ∃ D : SegmentDecomp n G.segCount,
      D.n3 = G.degCount 3 ∧
      D.n4 = G.degCount 4 ∧
      D.m22 = G.edgeTypeCount 2 2 ∧
      G.euRadVec = D.euRadVec := by
  have hiso := isConnected_hasNoIsolated G (by omega) ht.1
  have hdegs := isTree_deg_and_seg_eqs G (by omega) ht hchem
  have hm11 := isTree_no_deg1_deg1_when_n_ge3 G (by omega) ht
  have h1 := G.deg1_type_eq hiso hchem
  have h2 := G.deg2_type_eq hiso hchem
  have h3 := G.deg3_type_eq hiso hchem
  have h4 := G.deg4_type_eq hiso hchem
  rw [hm11, Nat.mul_zero, Nat.zero_add] at h1
  obtain ⟨s13v, s14v, s33v, s34v, s44v, hm22_eq, hm12_eq, hm23_eq, hm24_eq, he33_le, he44_le, hs_pos⟩ :=
    v2_components_summary G hn ht hchem hk3
  obtain ⟨D, hn3, hn4, hm22, hvec⟩ := exists_segmentDecomp_arith
    n G.segCount (G.degCount 1) (G.degCount 2) (G.degCount 3) (G.degCount 4)
    (G.edgeTypeCount 1 2) (G.edgeTypeCount 1 3) (G.edgeTypeCount 1 4)
    (G.edgeTypeCount 2 2) (G.edgeTypeCount 2 3) (G.edgeTypeCount 2 4)
    (G.edgeTypeCount 3 3) (G.edgeTypeCount 3 4) (G.edgeTypeCount 4 4)
    s13v s14v s33v s34v s44v
    hk3 hdegs.2.2.2.1 hdegs.1 hdegs.2.1 hdegs.2.2.2.2.1
    h1 h2 h3 h4 hm22_eq hm12_eq hm23_eq hm24_eq he33_le he44_le hs_pos
  refine ⟨D, hn3, hn4, hm22, ?_⟩
  rw [G.euRadVec_eq_counts hiso hchem, hm11, hvec]
  have hz : RadVec.smul ((0 : Nat) : Int) (euBasis 1 1) = RadVec.zero := by
    unfold RadVec.smul RadVec.zero; rfl
  have hza : ∀ v : RadVec, RadVec.add RadVec.zero v = v := by
    intro v; cases v; simp [RadVec.add, RadVec.zero]
  rw [hz, hza]

end SimpleGraph



/-! ### Section 3C: Complete Resolution of Open Problem (O1) over SegmentDecomp -/

namespace SimpleGraph

def optN3 (k : Nat) : Nat :=
  if k ≤ 4 then (if k = 3 then 1 else 0)
  else if (k - 1) % 3 = 0 then 0
  else if (k - 1) % 3 = 2 then 1
  else 2

def optN4 (k : Nat) : Nat :=
  if k ≤ 4 then (if k = 4 then 1 else 0)
  else if (k - 1) % 3 = 0 then (k - 1) / 3
  else if (k - 1) % 3 = 2 then (k - 3) / 3
  else (k - 5) / 3

private theorem optN34_props (k : Nat) (hk : 3 ≤ k) :
    optN3 k ≤ 2 ∧
    k = 1 + 2 * optN3 k + 3 * optN4 k ∧
    (k = 3 → optN3 k = 1 ∧ optN4 k = 0) ∧
    (k = 4 → optN3 k = 0 ∧ optN4 k = 1) ∧
    (5 ≤ k → (k - 1) % 3 = 0 → optN3 k = 0 ∧ 2 ≤ optN4 k) ∧
    (5 ≤ k → (k - 1) % 3 = 2 → optN3 k = 1 ∧ 1 ≤ optN4 k) ∧
    (5 ≤ k → (k - 1) % 3 = 1 → optN3 k = 2) := by
  unfold optN3 optN4
  by_cases h3 : k = 3
  · subst h3; decide
  · by_cases h4 : k = 4
    · subst h4; decide
    · have hk5 : 5 ≤ k := by omega
      have hle4 : ¬ (k ≤ 4) := by omega
      simp only [hle4, ↓reduceIte]
      have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · simp [hm]; omega
      · simp [hm]; omega
      · simp [hm]; omega

def optE33 (n k : Nat) : Nat :=
  let n2 := n - k - 1
  if k ≤ 4 then 0
  else if (k - 1) % 3 = 0 then 0
  else if (k - 1) % 3 = 2 then 0
  else if optN4 k ≤ 4 then 1
  else if n2 ≤ optN4 k - 5 then 0
  else 1

def optE34 (n k : Nat) : Nat :=
  let n2 := n - k - 1
  if k ≤ 4 then 0
  else if (k - 1) % 3 = 0 then 0
  else if (k - 1) % 3 = 2 then min 3 (optN4 k)
  else if optN4 k ≤ 4 then optN4 k
  else if n2 ≤ optN4 k - 5 then 6
  else 4

def optE44 (n k : Nat) : Nat :=
  let n2 := n - k - 1
  if k ≤ 4 then 0
  else if (k - 1) % 3 = 0 then optN4 k - 1
  else if (k - 1) % 3 = 2 then optN4 k - min 3 (optN4 k)
  else if optN4 k ≤ 4 then 0
  else if n2 ≤ optN4 k - 5 then optN4 k - 5
  else optN4 k - 4

private theorem optSkel_props (n k : Nat) (hk : 3 ≤ k) :
    let n3 := optN3 k
    let n4 := optN4 k
    let e33 := optE33 n k
    let e34 := optE34 n k
    let e44 := optE44 n k
    e33 + e34 + e44 = n3 + n4 - 1 ∧
    2 * e33 + e34 ≤ 3 * n3 ∧
    e34 + 2 * e44 ≤ 4 * n4 ∧
    (0 < n3 → e33 ≤ n3 - 1) ∧
    (0 < n4 → e44 ≤ n4 - 1) ∧
    (0 < n3 → 0 < n4 → 1 ≤ e34) := by
  have hp := optN34_props k hk
  dsimp only [optE33, optE34, optE44]
  by_cases h3 : k = 3
  · subst h3; simp [hp.2.2.1 rfl]
  · by_cases h4 : k = 4
    · subst h4; simp [hp.2.2.2.1 rfl]
    · have hk5 : 5 ≤ k := by omega
      have hle4 : ¬ (k ≤ 4) := by omega
      simp only [hle4, ↓reduceIte]
      have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
      have h10 : (1 : Nat) ≠ 0 := by omega
      have h12 : (1 : Nat) ≠ 2 := by omega
      have h20 : (2 : Nat) ≠ 0 := by omega
      rcases hmod with hm | hm | hm
      · have h0 := hp.2.2.2.2.1 hk5 hm
        simp only [hm, ↓reduceIte, h0.1]
        refine ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
      · have h1 := hp.2.2.2.2.2.2 hk5 hm
        simp only [hm, h10, h12, ↓reduceIte, h1]
        by_cases ht4 : optN4 k ≤ 4
        · simp only [ht4, ↓reduceIte]
          refine ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
        · simp only [ht4, ↓reduceIte]
          by_cases hn2 : n - k - 1 ≤ optN4 k - 5
          · simp only [hn2, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
          · simp only [hn2, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
      · have h2 := hp.2.2.2.2.2.1 hk5 hm
        simp only [hm, h20, ↓reduceIte, h2.1]
        refine ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩

def optDecomp (n k : Nat) (hk_ge : 3 ≤ k) (hk_le : k + 1 ≤ n) : SegmentDecomp n k :=
  let n2 := n - k - 1
  let n3 := optN3 k
  let n4 := optN4 k
  let e33 := optE33 n k
  let e34 := optE34 n k
  let e44 := optE44 n k
  let s13 := if k = 3 then min 1 n2 else 0
  let s14 := if k = 4 then min 1 n2 else 0
  let rem0 := n2 - s13 - s14
  let s44 := min rem0 e44
  let rem1 := rem0 - s44
  let s34 := min rem1 e34
  let rem2 := rem1 - s34
  let s33 := min rem2 e33
  let m22 := rem2 - s33
  have hp := optN34_props k hk_ge
  have hsk := optSkel_props n k hk_ge
  { n3 := n3
    n4 := n4
    e33 := e33
    e34 := e34
    e44 := e44
    s13 := s13
    s14 := s14
    s33 := s33
    s34 := s34
    s44 := s44
    m22 := m22
    hk_ge := hk_ge
    hk_le := hk_le
    hk_eq := hp.2.1
    he_sum := hsk.1
    hl3_ge := hsk.2.1
    hl4_ge := hsk.2.2.1
    he33_le := hsk.2.2.2.1
    he44_le := hsk.2.2.2.2.1
    he34_pos := hsk.2.2.2.2.2
    hs33_le := Nat.min_le_right _ _
    hs34_le := Nat.min_le_right _ _
    hs44_le := Nat.min_le_right _ _
    hs13_le := by
      dsimp only [n3, n4, e33, e34, e44, s13, optE33, optE34]
      by_cases h3 : k = 3
      · subst h3; simp [hp.2.2.1 rfl]; omega
      · simp [h3]
    hs14_le := by
      dsimp only [n3, n4, e33, e34, e44, s14, optE34, optE44]
      by_cases h4 : k = 4
      · subst h4; simp [hp.2.2.2.1 rfl]; omega
      · simp [h4]
    hn2_eq := by
      have h_s44 : s44 ≤ rem0 := Nat.min_le_left _ _
      have h_s34 : s34 ≤ rem1 := Nat.min_le_left _ _
      have h_s33 : s33 ≤ rem2 := Nat.min_le_left _ _
      have h_134 : s13 + s14 ≤ n2 := by
        dsimp only [s13, s14, n2]
        by_cases h3 : k = 3
        · subst h3; simp; omega
        · by_cases h4 : k = 4
          · subst h4; simp; omega
          · simp [h3, h4]
      change s13 + s14 + s33 + s34 + s44 + m22 = n2
      omega
    hs_pos := by
      intro hn2p
      by_cases h3 : k = 3
      · subst h3; dsimp only [s13, n2] at *; simp; omega
      · by_cases h4 : k = 4
        · subst h4; dsimp only [s14, n2] at *; simp; omega
        · have hk5 : 5 ≤ k := by omega
          have h13_0 : s13 = 0 := by dsimp only [s13]; simp [h3]
          have h14_0 : s14 = 0 := by dsimp only [s14]; simp [h4]
          have he_pos : 1 ≤ e33 + e34 + e44 := by
            have hsum := hsk.1
            have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
            rcases hmod with hm | hm | hm
            · have := hp.2.2.2.2.1 hk5 hm; omega
            · have := hp.2.2.2.2.2.2 hk5 hm; omega
            · have := hp.2.2.2.2.2.1 hk5 hm; omega
          have hrem0 : rem0 = n2 := by dsimp only [rem0]; omega
          have h_rem0p : 0 < rem0 := by dsimp only [n2] at *; omega
          have hs44_e : s44 = min rem0 e44 := rfl
          have hs34_e : s34 = min rem1 e34 := rfl
          have hs33_e : s33 = min rem2 e33 := rfl
          have h_r1 : rem1 = rem0 - s44 := rfl
          have h_r2 : rem2 = rem1 - s34 := rfl
          by_cases he44p : 0 < e44
          · have : 0 < s44 := by omega
            omega
          · have hs44_0 : s44 = 0 := by omega
            by_cases he34p : 0 < e34
            · have : 0 < s34 := by omega
              omega
            · have hs34_0 : s34 = 0 := by omega
              have he33p : 0 < e33 := by omega
              have : 0 < s33 := by omega
              omega }

def optEuRadVec (n k : Nat) : RadVec :=
  if k = 1 then
    if n = 2 then euBasis 1 1
    else RadVec.add (RadVec.smul 2 (euBasis 1 2)) (RadVec.smul ((n - 3 : Nat) : Int) (euBasis 2 2))
  else if h : 3 ≤ k ∧ k + 1 ≤ n then
    (optDecomp n k h.1 h.2).euRadVec
  else RadVec.zero

def evalGreedyVec (n3 n4 e33 e34 e44 n2 : Nat) : RadVec :=
  let l3 := 3 * n3 - 2 * e33 - e34
  let l4 := 4 * n4 - 2 * e44 - e34
  let s44 := min n2 e44
  let rem1 := n2 - s44
  let s34 := min rem1 e34
  let rem2 := rem1 - s34
  let s33 := min rem2 e33
  let m22 := rem2 - s33
  let m23 := 2 * s33 + s34
  let m24 := s34 + 2 * s44
  let m33 := e33 - s33
  let m34 := e34 - s34
  let m44 := e44 - s44
  RadVec.add (RadVec.smul (l3 : Int) (euBasis 1 3)) (
  RadVec.add (RadVec.smul (l4 : Int) (euBasis 1 4)) (
  RadVec.add (RadVec.smul (m22 : Int) (euBasis 2 2)) (
  RadVec.add (RadVec.smul (m23 : Int) (euBasis 2 3)) (
  RadVec.add (RadVec.smul (m24 : Int) (euBasis 2 4)) (
  RadVec.add (RadVec.smul (m33 : Int) (euBasis 3 3)) (
  RadVec.add (RadVec.smul (m34 : Int) (euBasis 3 4))
             (RadVec.smul (m44 : Int) (euBasis 4 4))))))))

private def baseBranchVec (n3 n4 e33 e34 e44 n2 : Nat) : RadVec :=
  let l3 := 3 * n3 - 2 * e33 - e34
  let l4 := 4 * n4 - 2 * e44 - e34
  RadVec.add (RadVec.smul (l3 : Int) ⟨0, 0, 1, 0, 0, 0⟩) (
  RadVec.add (RadVec.smul (l4 : Int) ⟨0, 0, 0, 0, 1, 0⟩) (
  RadVec.add (RadVec.smul (e33 : Int) ⟨3, 0, 0, 0, 0, 0⟩) (
  RadVec.add (RadVec.smul (e34 : Int) ⟨0, 0, 0, 0, 0, 1⟩) (
  RadVec.add (RadVec.smul (e44 : Int) ⟨4, 0, 0, 0, 0, 0⟩)
             (RadVec.smul (n2 : Int) ⟨2, 0, 0, 0, 0, 0⟩)))))

private theorem evalGreedyVec_decomp (n3 n4 e33 e34 e44 n2 : Nat)
    (hl3 : 2 * e33 + e34 ≤ 3 * n3) (hl4 : e34 + 2 * e44 ≤ 4 * n4) :
    let s44 := min n2 e44
    let s34 := min (n2 - s44) e34
    let s33 := min (n2 - s44 - s34) e33
    evalGreedyVec n3 n4 e33 e34 e44 n2 =
    RadVec.add (baseBranchVec n3 n4 e33 e34 e44 n2) (
    RadVec.add (RadVec.smul (s33 : Int) delta33) (
    RadVec.add (RadVec.smul (s34 : Int) delta34)
               (RadVec.smul (s44 : Int) delta44))) := by
  unfold evalGreedyVec baseBranchVec delta33 delta34 delta44
  rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

private theorem segmentDecomp_decomp {n k : Nat} (D : SegmentDecomp n k) :
    D.euRadVec =
    RadVec.add (baseBranchVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)) (
    RadVec.add (RadVec.smul (D.s13 : Int) delta13) (
    RadVec.add (RadVec.smul (D.s14 : Int) delta14) (
    RadVec.add (RadVec.smul (D.s33 : Int) delta33) (
    RadVec.add (RadVec.smul (D.s34 : Int) delta34)
               (RadVec.smul (D.s44 : Int) delta44))))) := by
  have hl3 := D.hl3_ge; have hl4 := D.hl4_ge
  have hs33 := D.hs33_le; have hs34 := D.hs34_le; have hs44 := D.hs44_le
  have hs13 := D.hs13_le; have hs14 := D.hs14_le; have hn2 := D.hn2_eq
  unfold SegmentDecomp.euRadVec baseBranchVec delta13 delta14 delta33 delta34 delta44
  rw [euBasis_12, euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

section Optimality

open OCR
variable {R : Type} [O : OrderedCommRing R] (M : RadModel R)

private theorem eq_of_sub_eq_zero_r {R : Type} [O : OrderedCommRing R] {a b : R} (h : b - a = 0) : a = b := by
  have h1 := congrArg (fun x => x + a) h
  change (b + (-a)) + a = 0 + a at h1
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1.symm

private theorem nonneg_int_mul_nonneg {a : Int} (ha : 0 ≤ a) {x : R} (hx : 0 ≤ x) :
    0 ≤ ofInt a * x := by
  have := ofInt_mul_le_of_nonneg (O := O) ha hx
  rwa [mul_zero] at this

private theorem nonneg_int_mul_pos_eq_zero {a : Int} (ha : 0 ≤ a) {x : R} (hx : (0 : R) < x)
    (heq : ofInt a * x = 0) : a = 0 := by
  by_cases ha0 : a = 0
  · exact ha0
  · have hap : 0 < a := by omega
    have hlt : (0 : R) < ofInt a * x := by
      have := ofInt_mul_lt_of_pos (O := O) hap hx
      rwa [mul_zero] at this
    rw [heq] at hlt
    exact False.elim (not_le_of_lt hlt (O.le_refl 0))

private theorem add_nonneg_r {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb
  rwa [add_zero] at this

private theorem sum_two_nonneg_eq_zero {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have := add_le_add (O.le_refl a) hb
    rw [add_zero, hab] at this
    exact this
  have hb_le : b ≤ 0 := by
    have := add_le_add ha (O.le_refl b)
    rw [zero_add, hab] at this
    exact this
  exact ⟨O.le_antisymm a 0 ha_le ha, O.le_antisymm b 0 hb_le hb⟩

private theorem rad_cancel_base (B : RadVec) (s13 s14 s33 s34 s44 s33g s34g s44g : Nat) :
    let c1 : Int := (s44g : Int) - (s44 : Int)
    let c2 : Int := ((s44g + s34g : Nat) : Int) - ((s44 + s34 : Nat) : Int)
    let c3 : Int := ((s44g + s34g + s33g : Nat) : Int) - ((s44 + s34 + s33 : Nat) : Int)
    RadVec.sub
      (RadVec.add B (RadVec.add (RadVec.smul (s33g : Int) delta33) (RadVec.add (RadVec.smul (s34g : Int) delta34) (RadVec.smul (s44g : Int) delta44))))
      (RadVec.add B (RadVec.add (RadVec.smul (s13 : Int) delta13) (RadVec.add (RadVec.smul (s14 : Int) delta14) (RadVec.add (RadVec.smul (s33 : Int) delta33) (RadVec.add (RadVec.smul (s34 : Int) delta34) (RadVec.smul (s44 : Int) delta44)))))) =
    RadVec.add (RadVec.smul c1 (RadVec.sub delta44 delta34)) (
    RadVec.add (RadVec.smul c2 (RadVec.sub delta34 delta33)) (
    RadVec.add (RadVec.smul c3 delta33) (
    RadVec.add (RadVec.smul (s13 : Int) (RadVec.neg delta13))
               (RadVec.smul (s14 : Int) (RadVec.neg delta14))))) := by
  cases B
  simp only [delta44, delta34, delta33, delta13, delta14, RadVec.sub, RadVec.neg, RadVec.add, RadVec.smul]
  apply radVec_ext <;> simp only <;> omega

theorem decomp_le_greedy_ge5 {n k : Nat} (D : SegmentDecomp n k) (hk5 : 5 ≤ k) :
    D.euRadVec.eval M ≤ (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M ∧
    (D.euRadVec.eval M = (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M ↔
      D.s13 = 0 ∧ D.s14 = 0 ∧
      D.s44 = min (n - k - 1) D.e44 ∧
      D.s34 = min (n - k - 1 - min (n - k - 1) D.e44) D.e34 ∧
      D.s33 = min (n - k - 1 - min (n - k - 1) D.e44 - min (n - k - 1 - min (n - k - 1) D.e44) D.e34) D.e33) := by
  let n2 := n - k - 1
  let s44g := min n2 D.e44
  let s34g := min (n2 - s44g) D.e34
  let s33g := min (n2 - s44g - s34g) D.e33
  have hs44_le : D.s44 ≤ s44g := by have := D.hs44_le; have := D.hn2_eq; omega
  have hs34_le : D.s44 + D.s34 ≤ s44g + s34g := by
    have := D.hs44_le; have := D.hs34_le; have := D.hn2_eq; omega
  have hs33_le : D.s44 + D.s34 + D.s33 ≤ s44g + s34g + s33g := by
    have := D.hs44_le; have := D.hs34_le; have := D.hs33_le; have := D.hn2_eq; omega
  let c1 : Int := (s44g : Int) - (D.s44 : Int)
  let c2 : Int := ((s44g + s34g : Nat) : Int) - ((D.s44 + D.s34 : Nat) : Int)
  let c3 : Int := ((s44g + s34g + s33g : Nat) : Int) - ((D.s44 + D.s34 + D.s33 : Nat) : Int)
  let c4 : Int := (D.s13 : Int)
  let c5 : Int := (D.s14 : Int)
  have hc1 : 0 ≤ c1 := by omega
  have hc2 : 0 ≤ c2 := by omega
  have hc3 : 0 ≤ c3 := by omega
  have hc4 : 0 ≤ c4 := by omega
  have hc5 : 0 ≤ c5 := by omega
  have hdiff : RadVec.sub (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 n2) D.euRadVec =
      RadVec.add (RadVec.smul c1 (RadVec.sub delta44 delta34)) (
      RadVec.add (RadVec.smul c2 (RadVec.sub delta34 delta33)) (
      RadVec.add (RadVec.smul c3 delta33) (
      RadVec.add (RadVec.smul c4 (RadVec.neg delta13))
                 (RadVec.smul c5 (RadVec.neg delta14))))) := by
    rw [evalGreedyVec_decomp D.n3 D.n4 D.e33 D.e34 D.e44 n2 D.hl3_ge D.hl4_ge]
    rw [segmentDecomp_decomp D]
    exact rad_cancel_base (baseBranchVec D.n3 D.n4 D.e33 D.e34 D.e44 n2)
      D.s13 D.s14 D.s33 D.s34 D.s44 s33g s34g s44g
  have heval_diff : (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 n2).eval M - D.euRadVec.eval M =
      ofInt c1 * (delta44.eval M - delta34.eval M) +
      ofInt c2 * (delta34.eval M - delta33.eval M) +
      ofInt c3 * delta33.eval M +
      ofInt c4 * (-delta13.eval M) +
      ofInt c5 * (-delta14.eval M) := by
    rw [← RadVec.eval_sub M, hdiff]
    simp only [RadVec.eval_add, RadVec.eval_smul, RadVec.eval_sub, RadVec.eval_neg, add_assoc]
  have hd43 : (0 : R) < delta44.eval M - delta34.eval M := sub_pos_of_lt (delta_44_gt_34 M)
  have hd32 : (0 : R) < delta34.eval M - delta33.eval M := sub_pos_of_lt (delta_34_gt_33 M)
  have hd33 : (0 : R) < delta33.eval M := delta_33_pos M
  have hd13 : (0 : R) < -delta13.eval M := by
    have := sub_pos_of_lt (delta_13_neg M)
    change (0 : R) < 0 + (-delta13.eval M) at this
    rwa [zero_add] at this
  have hd14 : (0 : R) < -delta14.eval M := by
    have := sub_pos_of_lt (delta_14_neg M)
    change (0 : R) < 0 + (-delta14.eval M) at this
    rwa [zero_add] at this
  have ht1 : 0 ≤ ofInt c1 * (delta44.eval M - delta34.eval M) := nonneg_int_mul_nonneg hc1 (le_of_lt hd43)
  have ht2 : 0 ≤ ofInt c2 * (delta34.eval M - delta33.eval M) := nonneg_int_mul_nonneg hc2 (le_of_lt hd32)
  have ht3 : 0 ≤ ofInt c3 * delta33.eval M := nonneg_int_mul_nonneg hc3 (le_of_lt hd33)
  have ht4 : 0 ≤ ofInt c4 * (-delta13.eval M) := nonneg_int_mul_nonneg hc4 (le_of_lt hd13)
  have ht5 : 0 ≤ ofInt c5 * (-delta14.eval M) := nonneg_int_mul_nonneg hc5 (le_of_lt hd14)
  have h12 : 0 ≤ ofInt c1 * (delta44.eval M - delta34.eval M) + ofInt c2 * (delta34.eval M - delta33.eval M) :=
    add_nonneg_r ht1 ht2
  have h123 : 0 ≤ ofInt c1 * (delta44.eval M - delta34.eval M) + ofInt c2 * (delta34.eval M - delta33.eval M) +
      ofInt c3 * delta33.eval M := add_nonneg_r h12 ht3
  have h1234 : 0 ≤ ofInt c1 * (delta44.eval M - delta34.eval M) + ofInt c2 * (delta34.eval M - delta33.eval M) +
      ofInt c3 * delta33.eval M + ofInt c4 * (-delta13.eval M) := add_nonneg_r h123 ht4
  have hsum_nn : 0 ≤ (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 n2).eval M - D.euRadVec.eval M := by
    rw [heval_diff]
    exact add_nonneg_r h1234 ht5
  refine ⟨le_of_sub_nonneg hsum_nn, ?_⟩
  constructor
  · intro heq
    have hz : (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 n2).eval M - D.euRadVec.eval M = 0 := by
      rw [heq]; exact add_neg_cancel _
    rw [heval_diff] at hz
    have ha1234 := sum_two_nonneg_eq_zero h1234 ht5 hz
    have ha123 := sum_two_nonneg_eq_zero h123 ht4 ha1234.1
    have ha12 := sum_two_nonneg_eq_zero h12 ht3 ha123.1
    have ha1 := sum_two_nonneg_eq_zero ht1 ht2 ha12.1
    have hc1z := nonneg_int_mul_pos_eq_zero hc1 hd43 ha1.1
    have hc2z := nonneg_int_mul_pos_eq_zero hc2 hd32 ha1.2
    have hc3z := nonneg_int_mul_pos_eq_zero hc3 hd33 ha12.2
    have hc4z := nonneg_int_mul_pos_eq_zero hc4 hd13 ha123.2
    have hc5z := nonneg_int_mul_pos_eq_zero hc5 hd14 ha1234.2
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h13, h14, h44, h34, h33⟩
    have hc1z : c1 = 0 := by omega
    have hc2z : c2 = 0 := by omega
    have hc3z : c3 = 0 := by omega
    have hc4z : c4 = 0 := by omega
    have hc5z : c5 = 0 := by omega
    have hzd : (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 n2).eval M - D.euRadVec.eval M = 0 := by
      have ho0 : ofInt (R := R) 0 = 0 := rfl
      rw [heval_diff, hc1z, hc2z, hc3z, hc4z, hc5z, ho0]
      simp only [zero_mul, add_zero]
    exact eq_of_sub_eq_zero_r hzd

theorem greedy_step_e34_e44 (n3 n4 e33 e34 e44 n2 : Nat)
    (hl3 : 2 * e33 + (e34 + 1) ≤ 3 * n3) (hl4 : (e34 + 1) + 2 * e44 ≤ 4 * n4)
    (hl4_old : e34 + 2 * (e44 + 1) ≤ 4 * n4) :
    (evalGreedyVec n3 n4 e33 e34 (e44 + 1) n2).eval M <
    (evalGreedyVec n3 n4 e33 (e34 + 1) e44 n2).eval M := by
  by_cases hn2 : n2 ≤ e44
  · have hdiff : RadVec.sub (evalGreedyVec n3 n4 e33 (e34 + 1) e44 n2)
        (evalGreedyVec n3 n4 e33 e34 (e44 + 1) n2) = cmp_step_base := by
      unfold evalGreedyVec cmp_step_base
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have hm1 : min n2 e44 = n2 := by omega
      have hm2 : min n2 (e44 + 1) = n2 := by omega
      have hm3 : n2 - n2 = 0 := Nat.sub_self n2
      apply radVec_ext <;> simp only [hm1, hm2, hm3] <;> omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_step_base_pos M
  · have hn2' : e44 + 1 ≤ n2 := by omega
    have hdiff : RadVec.sub (evalGreedyVec n3 n4 e33 (e34 + 1) e44 n2)
        (evalGreedyVec n3 n4 e33 e34 (e44 + 1) n2) = cmp_step_subdiv := by
      unfold evalGreedyVec cmp_step_subdiv
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have hm1 : min n2 e44 = e44 := by omega
      have hm2 : min n2 (e44 + 1) = e44 + 1 := by omega
      have hrem : n2 - e44 - (e34 + 1) = n2 - (e44 + 1) - e34 := by omega
      by_cases hs : n2 - (e44 + 1) ≤ e34
      · have hm3 : min (n2 - e44) (e34 + 1) = n2 - e44 := by omega
        have hm4 : min (n2 - (e44 + 1)) e34 = n2 - (e44 + 1) := by omega
        have hrem1 : n2 - e44 - (n2 - e44) = 0 := Nat.sub_self _
        have hrem2 : n2 - (e44 + 1) - (n2 - (e44 + 1)) = 0 := Nat.sub_self _
        apply radVec_ext <;> simp only [hm1, hm2, hm3, hm4, hrem1, hrem2] <;> omega
      · have hm3 : min (n2 - e44) (e34 + 1) = e34 + 1 := by omega
        have hm4 : min (n2 - (e44 + 1)) e34 = e34 := by omega
        apply radVec_ext <;> simp only [hm1, hm2, hm3, hm4, hrem] <;> omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_step_subdiv_pos M

private theorem greedy_e34_monotone (n3 n4 e33 n2 sumE : Nat) :
    ∀ d e34 : Nat, e34 + d ≤ sumE → 2 * e33 + (e34 + d) ≤ 3 * n3 →
    (e34 + d) + 2 * (sumE - (e34 + d)) ≤ 4 * n4 →
    e34 + 2 * (sumE - e34) ≤ 4 * n4 →
    (evalGreedyVec n3 n4 e33 e34 (sumE - e34) n2).eval M ≤
    (evalGreedyVec n3 n4 e33 (e34 + d) (sumE - (e34 + d)) n2).eval M := by
  intro d
  induction d with
  | zero => intro e34 _ _ _ _; simp; exact O.le_refl _
  | succ d ih =>
    intro e34 hle hl3 hl4_hi hl4_lo
    have hstep : (evalGreedyVec n3 n4 e33 e34 (sumE - e34) n2).eval M <
        (evalGreedyVec n3 n4 e33 (e34 + 1) (sumE - (e34 + 1)) n2).eval M := by
      have he44 : sumE - e34 = (sumE - (e34 + 1)) + 1 := by omega
      rw [he44]
      apply greedy_step_e34_e44 M n3 n4 e33 e34 (sumE - (e34 + 1)) n2 (by omega) (by omega) (by omega)
    have hrest := ih (e34 + 1) (by omega) (by omega) (by omega) (by omega)
    have heq1 : e34 + 1 + d = e34 + (d + 1) := by omega
    rw [heq1] at hrest
    exact O.le_trans _ _ _ (le_of_lt hstep) hrest

private theorem greedy_e34_strict_lt_of_lt (n3 n4 e33 n2 sumE e34 e34_hi : Nat)
    (hlt : e34 < e34_hi) (hle : e34_hi ≤ sumE) (hl3 : 2 * e33 + e34_hi ≤ 3 * n3)
    (hl4_hi : e34_hi + 2 * (sumE - e34_hi) ≤ 4 * n4)
    (hl4_lo : e34 + 2 * (sumE - e34) ≤ 4 * n4) :
    (evalGreedyVec n3 n4 e33 e34 (sumE - e34) n2).eval M <
    (evalGreedyVec n3 n4 e33 e34_hi (sumE - e34_hi) n2).eval M := by
  have hd : ∃ d, e34_hi = (e34 + 1) + d := ⟨e34_hi - e34 - 1, by omega⟩
  rcases hd with ⟨d, rfl⟩
  have hstep : (evalGreedyVec n3 n4 e33 e34 (sumE - e34) n2).eval M <
      (evalGreedyVec n3 n4 e33 (e34 + 1) (sumE - (e34 + 1)) n2).eval M := by
    have he44 : sumE - e34 = (sumE - (e34 + 1)) + 1 := by omega
    rw [he44]
    exact greedy_step_e34_e44 M n3 n4 e33 e34 (sumE - (e34 + 1)) n2 (by omega) (by omega) (by omega)
  have hrest := greedy_e34_monotone M n3 n4 e33 n2 sumE d (e34 + 1) (by omega) (by omega) (by omega) (by omega)
  exact lt_of_lt_of_le hstep hrest

private theorem optDecomp_ge5_eq_greedy (n k : Nat) (hk5 : 5 ≤ k) (hk_le : k + 1 ≤ n) :
    let D := optDecomp n k (by omega) hk_le
    D.euRadVec = evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1) := by
  dsimp only [optDecomp]
  unfold SegmentDecomp.euRadVec evalGreedyVec
  have hne3 : k ≠ 3 := by omega
  have hne4 : k ≠ 4 := by omega
  simp only [hne3, hne4, ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
  have hz : RadVec.smul ((0 : Nat) : Int) (euBasis 1 2) = RadVec.zero := by
    unfold RadVec.smul RadVec.zero; rfl
  have hza : ∀ v : RadVec, RadVec.add RadVec.zero v = v := by
    intro v; cases v; simp [RadVec.add, RadVec.zero]
  rw [hz, hza]

-- Compare Skeleton A (0, min 6 (t+1), (t+1) - min 6 (t+1)) and Skeleton B (1, min 4 t, t - min 4 t) for n3 = 2, n4 = t
private theorem cmp_n3_2_small_t (t n2 : Nat) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) :
    (evalGreedyVec 2 t 0 (t + 1) 0 n2).eval M < (evalGreedyVec 2 t 1 t 0 n2).eval M := by
  by_cases hn2 : n2 ≤ t
  · have hdiff : RadVec.sub (evalGreedyVec 2 t 1 t 0 n2) (evalGreedyVec 2 t 0 (t + 1) 0 n2) = cmp_BA_small := by
      unfold evalGreedyVec cmp_BA_small
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have m1 : min n2 0 = 0 := by omega
      have m2 : min (n2 - 0) t = n2 := by omega
      have m3 : min (n2 - 0) (t + 1) = n2 := by omega
      have m4 : min (n2 - 0 - n2) 1 = 0 := by omega
      have m5 : min (n2 - 0 - n2) 0 = 0 := by omega
      apply radVec_ext <;> simp only [m1, m2, m3, m4, m5] <;> omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_BA_small_pos M
  · have hn2' : t + 1 ≤ n2 := by omega
    have hdiff : RadVec.sub (evalGreedyVec 2 t 1 t 0 n2) (evalGreedyVec 2 t 0 (t + 1) 0 n2) = cmp_step_subdiv := by
      unfold evalGreedyVec cmp_step_subdiv
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have m1 : min n2 0 = 0 := by omega
      have m2 : min (n2 - 0) t = t := by omega
      have m3 : min (n2 - 0) (t + 1) = t + 1 := by omega
      have m4 : min (n2 - 0 - t) 1 = 1 := by omega
      have m5 : min (n2 - 0 - (t + 1)) 0 = 0 := by omega
      apply radVec_ext <;> simp only [m1, m2, m3, m4, m5] <;> omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_step_subdiv_pos M

private theorem cmp_n3_2_large_t (t n2 : Nat) (ht5 : 5 ≤ t) :
    (n2 ≤ t - 5 → (evalGreedyVec 2 t 1 4 (t - 4) n2).eval M < (evalGreedyVec 2 t 0 6 (t - 5) n2).eval M) ∧
    (t - 4 ≤ n2 → n2 ≤ t → (evalGreedyVec 2 t 0 6 (t - 5) n2).eval M < (evalGreedyVec 2 t 1 4 (t - 4) n2).eval M) ∧
    (t + 1 ≤ n2 → evalGreedyVec 2 t 0 6 (t - 5) n2 = evalGreedyVec 2 t 1 4 (t - 4) n2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hn2
    have hdiff : RadVec.sub (evalGreedyVec 2 t 0 6 (t - 5) n2) (evalGreedyVec 2 t 1 4 (t - 4) n2) = cmp_AB_unsub := by
      unfold evalGreedyVec cmp_AB_unsub
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have m1 : min n2 (t - 5) = n2 := by omega
      have m2 : min n2 (t - 4) = n2 := by omega
      apply radVec_ext <;> simp only [m1, m2] <;> omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_AB_unsub_pos M
  · intro hn2_lo hn2_hi
    have hdiff : RadVec.sub (evalGreedyVec 2 t 1 4 (t - 4) n2) (evalGreedyVec 2 t 0 6 (t - 5) n2) = cmp_BA_mid := by
      unfold evalGreedyVec cmp_BA_mid
      rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
      have m1 : min n2 (t - 4) = t - 4 := by omega
      have m2 : min n2 (t - 5) = t - 5 := by omega
      have m3 : min (n2 - (t - 4)) 4 = n2 - (t - 4) := by omega
      have m4 : min (n2 - (t - 5)) 6 = n2 - (t - 5) := by omega
      have m5 : n2 - (t - 4) - (n2 - (t - 4)) = 0 := Nat.sub_self _
      have m6 : n2 - (t - 5) - (n2 - (t - 5)) = 0 := Nat.sub_self _
      have m7 : min 0 1 = 0 := rfl
      have m8 : min 0 0 = 0 := rfl
      have hl4a : 4 * t - 2 * (t - 4) - 4 = 2 * t + 4 := by omega
      have hl4b : 4 * t - 2 * (t - 5) - 6 = 2 * t + 4 := by omega
      have hm44a : (t - 4) - (t - 4) = 0 := Nat.sub_self _
      have hm44b : (t - 5) - (t - 5) = 0 := Nat.sub_self _
      have hl3a : 3 * 2 - 2 * 1 - 4 = 0 := rfl
      apply radVec_ext <;>
        simp only [m1, m2, m3, m4, m5, m6, m7, m8, hl4a, hl4b, hm44a, hm44b, hl3a] <;>
        omega
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff]
    exact cmp_BA_mid_pos M
  · intro hn2
    unfold evalGreedyVec
    rw [euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
    unfold RadVec.add RadVec.smul
    have m1 : min n2 (t - 5) = t - 5 := by omega
    have m2 : min n2 (t - 4) = t - 4 := by omega
    have m3 : min (n2 - (t - 5)) 6 = 6 := by omega
    have m4 : min (n2 - (t - 4)) 4 = 4 := by omega
    have m5 : min (n2 - (t - 5) - 6) 0 = 0 := by omega
    have m6 : min (n2 - (t - 4) - 4) 1 = 1 := by omega
    have hl4a : 4 * t - 2 * (t - 4) - 4 = 2 * t + 4 := by omega
    have hl4b : 4 * t - 2 * (t - 5) - 6 = 2 * t + 4 := by omega
    have hm44a : (t - 4) - (t - 4) = 0 := Nat.sub_self _
    have hm44b : (t - 5) - (t - 5) = 0 := Nat.sub_self _
    apply radVec_ext <;> simp only [m1, m2, m3, m4, m5, m6, hl4a, hl4b, hm44a, hm44b] <;> omega

end Optimality
end SimpleGraph


namespace SimpleGraph
section Optimality2

open OCR
variable {R : Type} [O : OrderedCommRing R] (M : RadModel R)

private theorem decomp_le_greedy_k3 {n : Nat} (D : SegmentDecomp n 3) :
    D.euRadVec.eval M ≤ (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M ∧
    (D.euRadVec.eval M = (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M ↔
      D.s13 = min 1 (n - 3 - 1)) := by
  have hk_eq := D.hk_eq
  have hn34 : D.n3 = 1 ∧ D.n4 = 0 := by omega
  have he33_0 : D.e33 = 0 := by have := D.he33_le (by omega); omega
  have he44_0 : D.e44 = 0 := by have := D.he_sum; omega
  have he34_0 : D.e34 = 0 := by have := D.he_sum; omega
  have hs33_0 : D.s33 = 0 := by have := D.hs33_le; omega
  have hs34_0 : D.s34 = 0 := by have := D.hs34_le; omega
  have hs44_0 : D.s44 = 0 := by have := D.hs44_le; omega
  have hs14_0 : D.s14 = 0 := by have := D.hs14_le; omega
  have hs13_ge : min 1 (n - 3 - 1) ≤ D.s13 := by
    by_cases hn2 : n - 3 - 1 = 0
    · omega
    · have := D.hs_pos (by omega); omega
  let n2 := n - 3 - 1
  let s13_opt := min 1 n2
  have hc_nn : (0 : Int) ≤ (D.s13 : Int) - (s13_opt : Int) := by omega
  have hdiff : RadVec.sub (optDecomp n 3 (by omega) D.hk_le).euRadVec D.euRadVec =
      RadVec.smul ((D.s13 : Int) - (s13_opt : Int)) (RadVec.neg delta13) := by
    have hopt_s13 : (optDecomp n 3 (by omega) D.hk_le).s13 = s13_opt := rfl
    rw [segmentDecomp_decomp D, segmentDecomp_decomp (optDecomp n 3 (by omega) D.hk_le)]
    have hopt_n3 : (optDecomp n 3 (by omega) D.hk_le).n3 = 1 := rfl
    have hopt_n4 : (optDecomp n 3 (by omega) D.hk_le).n4 = 0 := rfl
    have hopt_e33 : (optDecomp n 3 (by omega) D.hk_le).e33 = 0 := by simp [optDecomp, optE33]
    have hopt_e34 : (optDecomp n 3 (by omega) D.hk_le).e34 = 0 := by simp [optDecomp, optE34]
    have hopt_e44 : (optDecomp n 3 (by omega) D.hk_le).e44 = 0 := by simp [optDecomp, optE44]
    have hopt_s14 : (optDecomp n 3 (by omega) D.hk_le).s14 = 0 := by simp [optDecomp]
    have hopt_s33 : (optDecomp n 3 (by omega) D.hk_le).s33 = 0 := by simp [optDecomp, optE33]
    have hopt_s34 : (optDecomp n 3 (by omega) D.hk_le).s34 = 0 := by simp [optDecomp, optE34]
    have hopt_s44 : (optDecomp n 3 (by omega) D.hk_le).s44 = 0 := by simp [optDecomp, optE44]
    rw [hn34.1, hn34.2, he33_0, he34_0, he44_0, hs14_0, hs33_0, hs34_0, hs44_0,
        hopt_n3, hopt_n4, hopt_e33, hopt_e34, hopt_e44, hopt_s13, hopt_s14, hopt_s33, hopt_s34, hopt_s44]
    simp only [baseBranchVec, delta13, delta14, delta33, delta34, delta44,
      RadVec.sub, RadVec.neg, RadVec.add, RadVec.smul]
    apply radVec_ext <;> simp only <;> omega
  have heval_diff : (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M =
      ofInt ((D.s13 : Int) - (s13_opt : Int)) * (-delta13.eval M) := by
    rw [← RadVec.eval_sub M, hdiff, RadVec.eval_smul, RadVec.eval_neg]
  have hd13 : (0 : R) < -delta13.eval M := by
    have := sub_pos_of_lt (delta_13_neg M)
    change (0 : R) < 0 + (-delta13.eval M) at this
    rwa [zero_add] at this
  have hnn : 0 ≤ (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M := by
    rw [heval_diff]; exact nonneg_int_mul_nonneg hc_nn (le_of_lt hd13)
  refine ⟨le_of_sub_nonneg hnn, ?_⟩
  constructor
  · intro heq
    have hz : (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M = 0 := by
      rw [heq]; exact add_neg_cancel _
    rw [heval_diff] at hz
    have hcz := nonneg_int_mul_pos_eq_zero hc_nn hd13 hz
    omega
  · intro h13
    have hcz : (D.s13 : Int) - (s13_opt : Int) = 0 := by omega
    have hzd : (optDecomp n 3 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M = 0 := by
      rw [heval_diff, hcz]; change (0 : R) * (-delta13.eval M) = 0; exact zero_mul _
    exact eq_of_sub_eq_zero_r hzd

private theorem decomp_le_greedy_k4 {n : Nat} (D : SegmentDecomp n 4) :
    D.euRadVec.eval M ≤ (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M ∧
    (D.euRadVec.eval M = (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M ↔
      D.s14 = min 1 (n - 4 - 1)) := by
  have hk_eq := D.hk_eq
  have hn34 : D.n3 = 0 ∧ D.n4 = 1 := by omega
  have he33_0 : D.e33 = 0 := by have := D.he_sum; omega
  have he44_0 : D.e44 = 0 := by have := D.he44_le (by omega); omega
  have he34_0 : D.e34 = 0 := by have := D.he_sum; omega
  have hs33_0 : D.s33 = 0 := by have := D.hs33_le; omega
  have hs34_0 : D.s34 = 0 := by have := D.hs34_le; omega
  have hs44_0 : D.s44 = 0 := by have := D.hs44_le; omega
  have hs13_0 : D.s13 = 0 := by have := D.hs13_le; omega
  have hs14_ge : min 1 (n - 4 - 1) ≤ D.s14 := by
    by_cases hn2 : n - 4 - 1 = 0
    · omega
    · have := D.hs_pos (by omega); omega
  let n2 := n - 4 - 1
  let s14_opt := min 1 n2
  have hc_nn : (0 : Int) ≤ (D.s14 : Int) - (s14_opt : Int) := by omega
  have hdiff : RadVec.sub (optDecomp n 4 (by omega) D.hk_le).euRadVec D.euRadVec =
      RadVec.smul ((D.s14 : Int) - (s14_opt : Int)) (RadVec.neg delta14) := by
    have hopt_s14 : (optDecomp n 4 (by omega) D.hk_le).s14 = s14_opt := rfl
    rw [segmentDecomp_decomp D, segmentDecomp_decomp (optDecomp n 4 (by omega) D.hk_le)]
    have hopt_n3 : (optDecomp n 4 (by omega) D.hk_le).n3 = 0 := rfl
    have hopt_n4 : (optDecomp n 4 (by omega) D.hk_le).n4 = 1 := rfl
    have hopt_e33 : (optDecomp n 4 (by omega) D.hk_le).e33 = 0 := by simp [optDecomp, optE33]
    have hopt_e34 : (optDecomp n 4 (by omega) D.hk_le).e34 = 0 := by simp [optDecomp, optE34]
    have hopt_e44 : (optDecomp n 4 (by omega) D.hk_le).e44 = 0 := by simp [optDecomp, optE44]
    have hopt_s13 : (optDecomp n 4 (by omega) D.hk_le).s13 = 0 := by simp [optDecomp]
    have hopt_s33 : (optDecomp n 4 (by omega) D.hk_le).s33 = 0 := by simp [optDecomp, optE33]
    have hopt_s34 : (optDecomp n 4 (by omega) D.hk_le).s34 = 0 := by simp [optDecomp, optE34]
    have hopt_s44 : (optDecomp n 4 (by omega) D.hk_le).s44 = 0 := by simp [optDecomp, optE44]
    rw [hn34.1, hn34.2, he33_0, he34_0, he44_0, hs13_0, hs33_0, hs34_0, hs44_0,
        hopt_n3, hopt_n4, hopt_e33, hopt_e34, hopt_e44, hopt_s13, hopt_s14, hopt_s33, hopt_s34, hopt_s44]
    simp only [baseBranchVec, delta13, delta14, delta33, delta34, delta44,
      RadVec.sub, RadVec.neg, RadVec.add, RadVec.smul]
    apply radVec_ext <;> simp only <;> omega
  have heval_diff : (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M =
      ofInt ((D.s14 : Int) - (s14_opt : Int)) * (-delta14.eval M) := by
    rw [← RadVec.eval_sub M, hdiff, RadVec.eval_smul, RadVec.eval_neg]
  have hd14 : (0 : R) < -delta14.eval M := by
    have := sub_pos_of_lt (delta_14_neg M)
    change (0 : R) < 0 + (-delta14.eval M) at this
    rwa [zero_add] at this
  have hnn : 0 ≤ (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M := by
    rw [heval_diff]; exact nonneg_int_mul_nonneg hc_nn (le_of_lt hd14)
  refine ⟨le_of_sub_nonneg hnn, ?_⟩
  constructor
  · intro heq
    have hz : (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M = 0 := by
      rw [heq]; exact add_neg_cancel _
    rw [heval_diff] at hz
    have hcz := nonneg_int_mul_pos_eq_zero hc_nn hd14 hz
    omega
  · intro h14
    have hcz : (D.s14 : Int) - (s14_opt : Int) = 0 := by omega
    have hzd : (optDecomp n 4 (by omega) D.hk_le).euRadVec.eval M - D.euRadVec.eval M = 0 := by
      rw [heval_diff, hcz]; change (0 : R) * (-delta14.eval M) = 0; exact zero_mul _
    exact eq_of_sub_eq_zero_r hzd

def IsOptSkel (n k n3 n4 e33 e34 e44 : Nat) : Prop :=
  let n2 := n - k - 1
  n3 = optN3 k ∧ n4 = optN4 k ∧
  if k ≤ 4 then e33 = 0 ∧ e34 = 0 ∧ e44 = 0
  else if (k - 1) % 3 = 0 then e33 = 0 ∧ e34 = 0 ∧ e44 = optN4 k - 1
  else if (k - 1) % 3 = 2 then e33 = 0 ∧ e34 = min 3 (optN4 k) ∧ e44 = optN4 k - min 3 (optN4 k)
  else
    let t := optN4 k
    if t ≤ 4 then e33 = 1 ∧ e34 = t ∧ e44 = 0
    else if n2 ≤ t - 5 then e33 = 0 ∧ e34 = 6 ∧ e44 = t - 5
    else if n2 ≤ t then e33 = 1 ∧ e34 = 4 ∧ e44 = t - 4
    else (e33 = 0 ∧ e34 = 6 ∧ e44 = t - 5) ∨ (e33 = 1 ∧ e34 = 4 ∧ e44 = t - 4)

def IsOptDecomp {n k : Nat} (D : SegmentDecomp n k) : Prop :=
  IsOptSkel n k D.n3 D.n4 D.e33 D.e34 D.e44 ∧
  if k = 3 then D.s13 = min 1 (n - k - 1) ∧ D.s14 = 0 ∧ D.s33 = 0 ∧ D.s34 = 0 ∧ D.s44 = 0
  else if k = 4 then D.s13 = 0 ∧ D.s14 = min 1 (n - k - 1) ∧ D.s33 = 0 ∧ D.s34 = 0 ∧ D.s44 = 0
  else D.s13 = 0 ∧ D.s14 = 0 ∧
    D.s44 = min (n - k - 1) D.e44 ∧
    D.s34 = min (n - k - 1 - min (n - k - 1) D.e44) D.e34 ∧
    D.s33 = min (n - k - 1 - min (n - k - 1) D.e44 - min (n - k - 1 - min (n - k - 1) D.e44) D.e34) D.e33

private theorem optSkel_greedy_ge5 {n k : Nat} (D : SegmentDecomp n k) (hk5 : 5 ≤ k)
    (hn3 : D.n3 = optN3 k) (hn4 : D.n4 = optN4 k) :
    (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M ≤
      (evalGreedyVec (optN3 k) (optN4 k) (optE33 n k) (optE34 n k) (optE44 n k) (n - k - 1)).eval M ∧
    ((evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M =
      (evalGreedyVec (optN3 k) (optN4 k) (optE33 n k) (optE34 n k) (optE44 n k) (n - k - 1)).eval M ↔
      IsOptSkel n k D.n3 D.n4 D.e33 D.e34 D.e44) := by
  have hp := optN34_props k (by omega)
  have hle4 : ¬ (k ≤ 4) := by omega
  have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
  let n2 := n - k - 1
  rcases hmod with hm | hm | hm
  · -- r = 0: n3 = 0, n4 = t >= 2
    have h0 := hp.2.2.2.2.1 hk5 hm
    have he33 : D.e33 = 0 := by have := D.hl3_ge; omega
    have he34 : D.e34 = 0 := by have := D.hl3_ge; omega
    have he44 : D.e44 = optN4 k - 1 := by have := D.he_sum; omega
    have hopt33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm]
    have hopt34 : optE34 n k = 0 := by dsimp [optE34]; simp [hle4, hm]
    have hopt44 : optE44 n k = optN4 k - 1 := by dsimp [optE44]; simp [hle4, hm]
    rw [hn3, hn4, he33, he34, he44, hopt33, hopt34, hopt44]
    refine ⟨O.le_refl _, ?_⟩
    constructor
    · intro _; dsimp [IsOptSkel]; simp [hle4, hm]
    · intro _; rfl
  · -- r = 1: n3 = 2, n4 = t
    have h1 := hp.2.2.2.2.2.2 hk5 hm
    have ht_eq : D.n4 = optN4 k := hn4
    have he33_le : D.e33 ≤ 1 := by have := D.he33_le (by omega); omega
    have h10 : (1 : Nat) ≠ 0 := by omega
    have h12 : (1 : Nat) ≠ 2 := by omega
    by_cases ht0 : optN4 k = 0
    · have he34 : D.e34 = 0 := by have := D.hl4_ge; omega
      have he44 : D.e44 = 0 := by have := D.hl4_ge; omega
      have he33 : D.e33 = 1 := by have := D.he_sum; omega
      have hopt33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht0]
      have hopt34 : optE34 n k = 0 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht0]
      have hopt44 : optE44 n k = 0 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht0]
      rw [hn3, hn4, he33, he34, he44, hopt33, hopt34, hopt44]
      refine ⟨O.le_refl _, ?_⟩
      constructor
      · intro _; dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht0]
      · intro _; rfl
    · by_cases ht4 : optN4 k ≤ 4
      · -- 1 <= t <= 4: B = (1, t, 0) strictly beats A = (0, t+1, 0) and everything else
        have hopt33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4]
        have hopt34 : optE34 n k = optN4 k := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4]
        have hopt44 : optE44 n k = 0 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4]
        have hlt_A : (evalGreedyVec 2 (optN4 k) 0 (optN4 k + 1) 0 n2).eval M <
            (evalGreedyVec 2 (optN4 k) 1 (optN4 k) 0 n2).eval M :=
          cmp_n3_2_small_t M (optN4 k) n2 (by omega) ht4
        rcases (show D.e33 = 0 ∨ D.e33 = 1 by omega) with he33_0 | he33_1
        · have he34_le : D.e34 ≤ optN4 k + 1 := by have := D.he_sum; omega
          have he44_eq : D.e44 = (optN4 k + 1) - D.e34 := by have := D.he_sum; omega
          have hl4 := D.hl4_ge
          have hle_A : (evalGreedyVec 2 (optN4 k) 0 D.e34 D.e44 n2).eval M ≤
              (evalGreedyVec 2 (optN4 k) 0 (optN4 k + 1) 0 n2).eval M := by
            rw [he44_eq]
            have := greedy_e34_monotone M 2 (optN4 k) 0 n2 (optN4 k + 1)
              (optN4 k + 1 - D.e34) D.e34 (by omega) (by omega) (by omega) (by omega)
            have hadd : D.e34 + (optN4 k + 1 - D.e34) = optN4 k + 1 := by omega
            have hsub0 : optN4 k + 1 - (optN4 k + 1) = 0 := Nat.sub_self _
            rwa [hadd, hsub0] at this
          have hlt_B : (evalGreedyVec 2 (optN4 k) 0 D.e34 D.e44 n2).eval M <
              (evalGreedyVec 2 (optN4 k) 1 (optN4 k) 0 n2).eval M := lt_of_le_of_lt hle_A hlt_A
          rw [hopt33, hopt34, hopt44, hn3, hn4, he33_0, h1]
          refine ⟨le_of_lt hlt_B, ?_⟩
          constructor
          · intro heq; exact False.elim (not_le_of_lt hlt_B (by rw [heq]; exact O.le_refl _))
          · intro hiso
            dsimp [IsOptSkel] at hiso
            simp only [hle4, hm, h10, h12, ht4, ↓reduceIte] at hiso
            have := hiso.2.2.1; omega
        · have he44_eq : D.e44 = optN4 k - D.e34 := by have := D.he_sum; omega
          have he34_le : D.e34 ≤ optN4 k := by have := D.he_sum; omega
          by_cases he34_eq : D.e34 = optN4 k
          · have he44_0 : D.e44 = 0 := by omega
            rw [hopt33, hopt34, hopt44, hn3, hn4, he33_1, he34_eq, he44_0, h1]
            refine ⟨O.le_refl _, ?_⟩
            constructor
            · intro _; dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht4, h1]
            · intro _; rfl
          · have hlt_B : (evalGreedyVec 2 (optN4 k) 1 D.e34 D.e44 n2).eval M <
                (evalGreedyVec 2 (optN4 k) 1 (optN4 k) 0 n2).eval M := by
              rw [he44_eq]
              have := greedy_e34_strict_lt_of_lt M 2 (optN4 k) 1 n2 (optN4 k) D.e34 (optN4 k)
                (by omega) (Nat.le_refl _) (by omega) (by omega) (by have := D.hl4_ge; omega)
              rwa [Nat.sub_self] at this
            rw [hopt33, hopt34, hopt44, hn3, hn4, he33_1, h1]
            refine ⟨le_of_lt hlt_B, ?_⟩
            constructor
            · intro heq; exact False.elim (not_le_of_lt hlt_B (by rw [heq]; exact O.le_refl _))
            · intro hiso
              dsimp [IsOptSkel] at hiso
              simp only [hle4, hm, h10, h12, ht4, ↓reduceIte] at hiso
              have := hiso.2.2.2.1; omega
      · -- 5 <= t
        have ht5 : 5 ≤ optN4 k := by omega
        have hcmp := cmp_n3_2_large_t M (optN4 k) n2 ht5
        have hle_A : ∀ e34 e44 : Nat, e34 ≤ 6 → e34 + e44 = optN4 k + 1 → e34 + 2 * e44 ≤ 4 * optN4 k →
            (evalGreedyVec 2 (optN4 k) 0 e34 e44 n2).eval M ≤
              (evalGreedyVec 2 (optN4 k) 0 6 (optN4 k - 5) n2).eval M ∧
            (e34 < 6 → (evalGreedyVec 2 (optN4 k) 0 e34 e44 n2).eval M <
              (evalGreedyVec 2 (optN4 k) 0 6 (optN4 k - 5) n2).eval M) := by
          intro e34 e44 h34le hsum hl4
          have he44_e : e44 = optN4 k + 1 - e34 := by omega
          have he44_6 : optN4 k + 1 - 6 = optN4 k - 5 := by omega
          rw [he44_e]
          refine ⟨?_, ?_⟩
          · have := greedy_e34_monotone M 2 (optN4 k) 0 n2 (optN4 k + 1) (6 - e34) e34
              (by omega) (by omega) (by omega) (by omega)
            have hadd : e34 + (6 - e34) = 6 := by omega
            rwa [hadd, he44_6] at this
          · intro hlt6
            have := greedy_e34_strict_lt_of_lt M 2 (optN4 k) 0 n2 (optN4 k + 1) e34 6
              hlt6 (by omega) (by omega) (by omega) (by omega)
            rwa [he44_6] at this
        have hle_B : ∀ e34 e44 : Nat, e34 ≤ 4 → e34 + e44 = optN4 k → e34 + 2 * e44 ≤ 4 * optN4 k →
            (evalGreedyVec 2 (optN4 k) 1 e34 e44 n2).eval M ≤
              (evalGreedyVec 2 (optN4 k) 1 4 (optN4 k - 4) n2).eval M ∧
            (e34 < 4 → (evalGreedyVec 2 (optN4 k) 1 e34 e44 n2).eval M <
              (evalGreedyVec 2 (optN4 k) 1 4 (optN4 k - 4) n2).eval M) := by
          intro e34 e44 h34le hsum hl4
          have he44_e : e44 = optN4 k - e34 := by omega
          rw [he44_e]
          refine ⟨?_, ?_⟩
          · have := greedy_e34_monotone M 2 (optN4 k) 1 n2 (optN4 k) (4 - e34) e34
              (by omega) (by omega) (by omega) (by omega)
            have hadd : e34 + (4 - e34) = 4 := by omega
            rwa [hadd] at this
          · intro hlt4
            exact greedy_e34_strict_lt_of_lt M 2 (optN4 k) 1 n2 (optN4 k) e34 4
              hlt4 (by omega) (by omega) (by omega) (by omega)
        by_cases hn2_a : n - k - 1 ≤ optN4 k - 5
        · have hopt33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4, hn2_a]
          have hopt34 : optE34 n k = 6 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4, hn2_a]
          have hopt44 : optE44 n k = optN4 k - 5 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4, hn2_a]
          have hAB := hcmp.1 hn2_a
          rcases (show D.e33 = 0 ∨ D.e33 = 1 by omega) with he33_0 | he33_1
          · have hA := hle_A D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
            rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_0]
            refine ⟨hA.1, ?_⟩
            constructor
            · intro heq
              have he34_6 : D.e34 = 6 := by
                apply Classical.byContradiction; intro hne
                have hlt := hA.2 (by have := D.hl3_ge; omega)
                exact not_le_of_lt hlt (by rw [heq]; exact O.le_refl _)
              have he44_5 : D.e44 = optN4 k - 5 := by have := D.he_sum; omega
              dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht4, hn2_a, h1, he34_6, he44_5]
            · intro hiso
              dsimp [IsOptSkel] at hiso
              simp only [hle4, hm, h10, h12, ht4, hn2_a, ↓reduceIte] at hiso
              rw [hiso.2.2.2.1, hiso.2.2.2.2]
          · have hB := hle_B D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
            have hlt : (evalGreedyVec 2 (optN4 k) 1 D.e34 D.e44 n2).eval M <
                (evalGreedyVec 2 (optN4 k) 0 6 (optN4 k - 5) n2).eval M := lt_of_le_of_lt hB.1 hAB
            rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_1]
            refine ⟨le_of_lt hlt, ?_⟩
            constructor
            · intro heq; exact False.elim (not_le_of_lt hlt (by rw [heq]; exact O.le_refl _))
            · intro hiso
              dsimp [IsOptSkel] at hiso
              simp only [hle4, hm, h10, h12, ht4, hn2_a, ↓reduceIte] at hiso
              exact False.elim hiso.2.2.1
        · by_cases hn2_b : n - k - 1 ≤ optN4 k
          · have hopt33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have hopt34 : optE34 n k = 4 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have hopt44 : optE44 n k = optN4 k - 4 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have hBA := hcmp.2.1 (by dsimp [n2]; omega) hn2_b
            rcases (show D.e33 = 0 ∨ D.e33 = 1 by omega) with he33_0 | he33_1
            · have hA := hle_A D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
              have hlt : (evalGreedyVec 2 (optN4 k) 0 D.e34 D.e44 n2).eval M <
                  (evalGreedyVec 2 (optN4 k) 1 4 (optN4 k - 4) n2).eval M := lt_of_le_of_lt hA.1 hBA
              rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_0]
              refine ⟨le_of_lt hlt, ?_⟩
              constructor
              · intro heq; exact False.elim (not_le_of_lt hlt (by rw [heq]; exact O.le_refl _))
              · intro hiso
                dsimp [IsOptSkel] at hiso
                simp only [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, ↓reduceIte] at hiso
                have := hiso.2.2.1; omega
            · have hB := hle_B D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
              rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_1]
              refine ⟨hB.1, ?_⟩
              constructor
              · intro heq
                have he34_4 : D.e34 = 4 := by
                  apply Classical.byContradiction; intro hne
                  have hlt := hB.2 (by have := D.hl3_ge; omega)
                  exact not_le_of_lt hlt (by rw [heq]; exact O.le_refl _)
                have he44_4 : D.e44 = optN4 k - 4 := by have := D.he_sum; omega
                dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, h1, he34_4, he44_4]
              · intro hiso
                dsimp [IsOptSkel] at hiso
                simp only [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, ↓reduceIte] at hiso
                rw [hiso.2.2.2.1, hiso.2.2.2.2]
          · -- n2 >= t + 1: exact tie between A and B!
            have hopt33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have hopt34 : optE34 n k = 4 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have hopt44 : optE44 n k = optN4 k - 4 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4, hn2_a]
            have htie := hcmp.2.2 (by dsimp [n2]; omega)
            rcases (show D.e33 = 0 ∨ D.e33 = 1 by omega) with he33_0 | he33_1
            · have hA := hle_A D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
              rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_0, ← htie]
              refine ⟨hA.1, ?_⟩
              constructor
              · intro heq
                have he34_6 : D.e34 = 6 := by
                  apply Classical.byContradiction; intro hne
                  have hlt := hA.2 (by have := D.hl3_ge; omega)
                  exact not_le_of_lt hlt (by rw [heq]; exact O.le_refl _)
                have he44_5 : D.e44 = optN4 k - 5 := by have := D.he_sum; omega
                dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, h1, he34_6, he44_5]
              · intro hiso
                dsimp [IsOptSkel] at hiso
                simp only [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, ↓reduceIte] at hiso
                rcases hiso.2.2 with hA' | hB'
                · rw [hA'.2.1, hA'.2.2]
                · have := hB'.1; omega
            · have hB := hle_B D.e34 D.e44 (by have := D.hl3_ge; omega) (by have := D.he_sum; omega) (by have := D.hl4_ge; omega)
              rw [hopt33, hopt34, hopt44, hn3, hn4, h1, he33_1]
              refine ⟨hB.1, ?_⟩
              constructor
              · intro heq
                have he34_4 : D.e34 = 4 := by
                  apply Classical.byContradiction; intro hne
                  have hlt := hB.2 (by have := D.hl3_ge; omega)
                  exact not_le_of_lt hlt (by rw [heq]; exact O.le_refl _)
                have he44_4 : D.e44 = optN4 k - 4 := by have := D.he_sum; omega
                dsimp [IsOptSkel]; simp [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, h1, he34_4, he44_4]
              · intro hiso
                dsimp [IsOptSkel] at hiso
                simp only [hle4, hm, h10, h12, ht4, hn2_a, hn2_b, ↓reduceIte] at hiso
                rcases hiso.2.2 with hA' | hB'
                · exact False.elim hA'.1
                · rw [hB'.2.1, hB'.2.2]
  · -- r = 2: n3 = 1, n4 = t >= 1
    have h2 := hp.2.2.2.2.2.1 hk5 hm
    have h20 : (2 : Nat) ≠ 0 := by omega
    have he33_0 : D.e33 = 0 := by have := D.he33_le (by omega); omega
    have hopt33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm, h20]
    have hopt34 : optE34 n k = min 3 (optN4 k) := by dsimp [optE34]; simp [hle4, hm, h20]
    have hopt44 : optE44 n k = optN4 k - min 3 (optN4 k) := by dsimp [optE44]; simp [hle4, hm, h20]
    rw [hopt33, hopt34, hopt44, hn3, hn4, h2.1, he33_0]
    have he44_eq : D.e44 = optN4 k - D.e34 := by have := D.he_sum; omega
    have he34_le : D.e34 ≤ min 3 (optN4 k) := by
      have := D.hl3_ge; have := D.he_sum; omega
    by_cases he34_eq : D.e34 = min 3 (optN4 k)
    · have he44_eq2 : D.e44 = optN4 k - min 3 (optN4 k) := by omega
      rw [he34_eq, he44_eq2]
      refine ⟨O.le_refl _, ?_⟩
      constructor
      · intro _; dsimp [IsOptSkel]; simp [hle4, hm, h20, h2.1]
      · intro _; rfl
    · have hlt : (evalGreedyVec 1 (optN4 k) 0 D.e34 D.e44 n2).eval M <
          (evalGreedyVec 1 (optN4 k) 0 (min 3 (optN4 k)) (optN4 k - min 3 (optN4 k)) n2).eval M := by
        rw [he44_eq]
        exact greedy_e34_strict_lt_of_lt M 1 (optN4 k) 0 n2 (optN4 k) D.e34 (min 3 (optN4 k))
          (by omega) (Nat.min_le_right _ _) (by have := Nat.min_le_left 3 (optN4 k); omega)
          (by have := Nat.min_le_left 3 (optN4 k); have := Nat.min_le_right 3 (optN4 k); omega)
          (by have := D.hl4_ge; omega)
      refine ⟨le_of_lt hlt, ?_⟩
      constructor
      · intro heq; exact False.elim (not_le_of_lt hlt (by rw [heq]; exact O.le_refl _))
      · intro hiso
        dsimp [IsOptSkel] at hiso
        simp only [hle4, hm, h20, ↓reduceIte] at hiso
        have := hiso.2.2.2.1; omega

private theorem three_mul_decomp_lp {n k : Nat} (D : SegmentDecomp n k) :
    let m13 := 3 * D.n3 - 2 * D.e33 - D.e34 - D.s13
    let m12 := D.s13 + D.s14
    let m23 := D.s13 + 2 * D.s33 + D.s34
    let m33 := D.e33 - D.s33
    RadVec.smul 3 D.euRadVec =
    RadVec.add (base3EU n k) (
    RadVec.add (RadVec.smul (D.n3 : Int) rcN3) (
    RadVec.add (RadVec.smul (m12 : Int) rc12) (
    RadVec.add (RadVec.smul (m13 : Int) rc13) (
    RadVec.add (RadVec.smul (D.m22 : Int) rc22) (
    RadVec.add (RadVec.smul (m23 : Int) rc23)
               (RadVec.smul (m33 : Int) rc33)))))) := by
  have hk_ge := D.hk_ge
  have hk_le := D.hk_le
  have hk_eq := D.hk_eq
  have he_sum := D.he_sum
  have hl3 := D.hl3_ge; have hl4 := D.hl4_ge
  have hs33 := D.hs33_le; have hs34 := D.hs34_le; have hs44 := D.hs44_le
  have hs13 := D.hs13_le; have hs14 := D.hs14_le; have hn2 := D.hn2_eq
  have h13_le : D.s13 + (3 * D.n3 - 2 * D.e33 - D.e34 - D.s13) = 3 * D.n3 - 2 * D.e33 - D.e34 := by omega
  have h14_le : D.s14 + (4 * D.n4 - 2 * D.e44 - D.e34 - D.s14) = 4 * D.n4 - 2 * D.e44 - D.e34 := by omega
  unfold SegmentDecomp.euRadVec base3EU rcN3 rc12 rc13 rc22 rc23 rc33
  rw [euBasis_12, euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

private theorem diff_lp_arith (n k n3D m12D m13D m22D m23D m33D n3O m13O m22O m23O m33O m : Nat) (d22 : Int)
    (hn3 : n3D = n3O + 3 * m) (hd22 : d22 = ((m12D + m22D + m : Nat) : Int) - (m22O : Int))
    (hm1 : 1 ≤ m) (hm13O : m13O ≤ 2) (hm23O : m23O ≤ 6) (hm33O : m33O ≤ 1) :
    let stepMarginVec : RadVec := RadVec.sub (RadVec.smul (-3) rcN3) (RadVec.neg rc22)
    RadVec.sub
      (RadVec.add (base3EU n k) (RadVec.add (RadVec.smul (n3O : Int) rcN3)
        (RadVec.add (RadVec.smul ((0 : Nat) : Int) rc12)
        (RadVec.add (RadVec.smul (m13O : Int) rc13)
        (RadVec.add (RadVec.smul (m22O : Int) rc22)
        (RadVec.add (RadVec.smul (m23O : Int) rc23) (RadVec.smul (m33O : Int) rc33)))))))
      (RadVec.add (base3EU n k) (RadVec.add (RadVec.smul (n3D : Int) rcN3)
        (RadVec.add (RadVec.smul (m12D : Int) rc12)
        (RadVec.add (RadVec.smul (m13D : Int) rc13)
        (RadVec.add (RadVec.smul (m22D : Int) rc22)
        (RadVec.add (RadVec.smul (m23D : Int) rc23) (RadVec.smul (m33D : Int) rc33))))))) =
    RadVec.add marginVec (
    RadVec.add (RadVec.smul ((m - 1 : Nat) : Int) stepMarginVec) (
    RadVec.add (RadVec.smul (m12D : Int) (RadVec.sub rc22 rc12)) (
    RadVec.add (RadVec.smul d22 (RadVec.neg rc22)) (
    RadVec.add (RadVec.smul (m13D : Int) (RadVec.neg rc13)) (
    RadVec.add (RadVec.smul (m23D : Int) (RadVec.neg rc23)) (
    RadVec.add (RadVec.smul (m33D : Int) (RadVec.neg rc33)) (
    RadVec.add (RadVec.smul ((2 - m13O : Nat) : Int) (RadVec.neg rc13)) (
    RadVec.add (RadVec.smul ((6 - m23O : Nat) : Int) (RadVec.neg rc23))
               (RadVec.smul ((1 - m33O : Nat) : Int) (RadVec.neg rc33)))))))))) := by
  dsimp only
  unfold marginVec base3EU rcN3 rc12 rc13 rc22 rc23 rc33
  unfold RadVec.sub RadVec.neg RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

private theorem decomp_n3_ge3_strict_lt_aux {n k : Nat} (D Dopt : SegmentDecomp n k)
    (hm_ex : ∃ m : Nat, 1 ≤ m ∧ D.n3 = Dopt.n3 + 3 * m ∧ Dopt.n4 = D.n4 + 2 * m)
    (hopt_n4 : 2 ≤ Dopt.n4)
    (hopt_s13 : Dopt.s13 = 0) (hopt_s14 : Dopt.s14 = 0)
    (hopt_m13_le : 3 * Dopt.n3 - 2 * Dopt.e33 - Dopt.e34 - Dopt.s13 ≤ 2)
    (hopt_m23_le : Dopt.s13 + 2 * Dopt.s33 + Dopt.s34 ≤ 6)
    (hopt_m33_le : Dopt.e33 - Dopt.s33 ≤ 1)
    (hopt_m22_eq : Dopt.m22 = (n - k - 1) - min (n - k - 1) (Dopt.n3 + Dopt.n4 - 1)) :
    D.euRadVec.eval M < Dopt.euRadVec.eval M := by
  rcases hm_ex with ⟨m, hm1, hn3_eq, hn4_eq⟩
  let m12D := D.s13 + D.s14
  let m13D := 3 * D.n3 - 2 * D.e33 - D.e34 - D.s13
  let m23D := D.s13 + 2 * D.s33 + D.s34
  let m33D := D.e33 - D.s33
  let m13O := 3 * Dopt.n3 - 2 * Dopt.e33 - Dopt.e34 - Dopt.s13
  let m23O := Dopt.s13 + 2 * Dopt.s33 + Dopt.s34
  let m33O := Dopt.e33 - Dopt.s33
  let d22 : Int := ((m12D + D.m22 + m : Nat) : Int) - (Dopt.m22 : Int)
  have hd22_nn : 0 ≤ d22 := by
    have hD_s344 : D.s33 + D.s34 + D.s44 ≤ D.n3 + D.n4 - 1 := by
      have := D.hs33_le; have := D.hs34_le; have := D.hs44_le; have := D.he_sum; omega
    have hD_m22 : D.m22 + m12D + (D.s33 + D.s34 + D.s44) = n - k - 1 := by have := D.hn2_eq; omega
    have h_sum_eq : D.n3 + D.n4 - 1 = (Dopt.n3 + Dopt.n4 - 1) + m := by omega
    have harith : ∀ (s344 m12D' m22D' sumD m22O' sumO m' n2' : Nat),
        s344 ≤ sumD → m22D' + m12D' + s344 = n2' →
        m22O' = n2' - min n2' sumO → sumD = sumO + m' →
        0 ≤ ((m12D' + m22D' + m' : Nat) : Int) - (m22O' : Int) := by
      intro s344 m12D' m22D' sumD m22O' sumO m' n2' h1 h2 h3 h4; omega
    exact harith (D.s33 + D.s34 + D.s44) m12D D.m22 (D.n3 + D.n4 - 1) Dopt.m22
      (Dopt.n3 + Dopt.n4 - 1) m (n - k - 1) hD_s344 hD_m22 hopt_m22_eq h_sum_eq
  let stepMarginVec : RadVec := RadVec.sub (RadVec.smul (-3) rcN3) (RadVec.neg rc22)
  have hdiff_rad : RadVec.sub (RadVec.smul 3 Dopt.euRadVec) (RadVec.smul 3 D.euRadVec) =
      RadVec.add marginVec (
      RadVec.add (RadVec.smul ((m - 1 : Nat) : Int) stepMarginVec) (
      RadVec.add (RadVec.smul (m12D : Int) (RadVec.sub rc22 rc12)) (
      RadVec.add (RadVec.smul d22 (RadVec.neg rc22)) (
      RadVec.add (RadVec.smul (m13D : Int) (RadVec.neg rc13)) (
      RadVec.add (RadVec.smul (m23D : Int) (RadVec.neg rc23)) (
      RadVec.add (RadVec.smul (m33D : Int) (RadVec.neg rc33)) (
      RadVec.add (RadVec.smul ((2 - m13O : Nat) : Int) (RadVec.neg rc13)) (
      RadVec.add (RadVec.smul ((6 - m23O : Nat) : Int) (RadVec.neg rc23))
                 (RadVec.smul ((1 - m33O : Nat) : Int) (RadVec.neg rc33)))))))))) := by
    rw [three_mul_decomp_lp Dopt, three_mul_decomp_lp D]
    have hm12O : Dopt.s13 + Dopt.s14 = 0 := by rw [hopt_s13, hopt_s14]
    have hwrap : RadVec.add (RadVec.smul ((Dopt.s13 + Dopt.s14 : Nat) : Int) rc12)
        (RadVec.add (RadVec.smul (m13O : Int) rc13)
        (RadVec.add (RadVec.smul (Dopt.m22 : Int) rc22)
        (RadVec.add (RadVec.smul (m23O : Int) rc23) (RadVec.smul (m33O : Int) rc33)))) =
        RadVec.add (RadVec.smul ((0 : Nat) : Int) rc12)
        (RadVec.add (RadVec.smul (m13O : Int) rc13)
        (RadVec.add (RadVec.smul (Dopt.m22 : Int) rc22)
        (RadVec.add (RadVec.smul (m23O : Int) rc23) (RadVec.smul (m33O : Int) rc33)))) := by
      rw [hm12O]
    rw [hwrap]
    exact diff_lp_arith n k D.n3 m12D m13D D.m22 m23D m33D Dopt.n3 m13O Dopt.m22 m23O m33O m d22
      hn3_eq rfl hm1 hopt_m13_le hopt_m23_le hopt_m33_le
  have hmargin_pos : (0 : R) < marginVec.eval M := marginVec_pos M
  have hstep_pos : (0 : R) < stepMarginVec.eval M := by
    have hstep_eq : stepMarginVec =
        RadVec.add marginVec (RadVec.add (RadVec.smul (-2) rc13) (RadVec.add (RadVec.smul (-6) rc23) (RadVec.neg rc33))) := by
      decide
    rw [hstep_eq, RadVec.eval_add, RadVec.eval_add, RadVec.eval_add,
        RadVec.eval_smul, RadVec.eval_smul, RadVec.eval_neg]
    have h13 : 0 ≤ ofInt (R := R) (-2) * rc13.eval M := by
      have := ofInt_mul_le_of_nonpos (O := O) (by decide : (-2 : Int) ≤ 0) (le_of_lt (rc13_neg M)); rwa [mul_zero] at this
    have h23 : 0 ≤ ofInt (R := R) (-6) * rc23.eval M := by
      have := ofInt_mul_le_of_nonpos (O := O) (by decide : (-6 : Int) ≤ 0) (le_of_lt (rc23_neg M)); rwa [mul_zero] at this
    have h33 : 0 ≤ -rc33.eval M := by
      have := sub_nonneg_of_le (le_of_lt (rc33_neg M)); change 0 ≤ 0 + (-rc33.eval M) at this; rwa [zero_add] at this
    exact lt_of_lt_of_le hmargin_pos (by
      have := add_le_add (O.le_refl (marginVec.eval M)) (add_nonneg_r h13 (add_nonneg_r h23 h33))
      rwa [add_zero] at this)
  have hpos_nn : ∀ {c : Int} {v : RadVec}, 0 ≤ c → (0 : R) < v.eval M → 0 ≤ ofInt c * v.eval M :=
    fun hc hv => nonneg_int_mul_nonneg hc (le_of_lt hv)
  have hneg_nn : ∀ {c : Int} {v : RadVec}, 0 ≤ c → v.eval M < 0 → 0 ≤ ofInt c * (RadVec.neg v).eval M := by
    intro c v hc hv
    rw [RadVec.eval_neg]
    have hv' : 0 ≤ -v.eval M := by
      have := sub_nonneg_of_le (le_of_lt hv); change 0 ≤ 0 + (-v.eval M) at this; rwa [zero_add] at this
    exact nonneg_int_mul_nonneg hc hv'
  have ht1 := hpos_nn (Int.natCast_nonneg (m - 1)) hstep_pos
  have ht2 := hpos_nn (Int.natCast_nonneg m12D) (by rw [RadVec.eval_sub M]; exact sub_pos_of_lt (rc12_lt_rc22 M))
  have ht3 := hneg_nn hd22_nn (rc22_neg M)
  have ht4 := hneg_nn (Int.natCast_nonneg m13D) (rc13_neg M)
  have ht5 := hneg_nn (Int.natCast_nonneg m23D) (rc23_neg M)
  have ht6 := hneg_nn (Int.natCast_nonneg m33D) (rc33_neg M)
  have ht7 := hneg_nn (Int.natCast_nonneg (2 - m13O)) (rc13_neg M)
  have ht8 := hneg_nn (Int.natCast_nonneg (6 - m23O)) (rc23_neg M)
  have ht9 := hneg_nn (Int.natCast_nonneg (1 - m33O)) (rc33_neg M)
  have htail : 0 ≤ (RadVec.add (RadVec.smul ((m - 1 : Nat) : Int) stepMarginVec) (
      RadVec.add (RadVec.smul (m12D : Int) (RadVec.sub rc22 rc12)) (
      RadVec.add (RadVec.smul d22 (RadVec.neg rc22)) (
      RadVec.add (RadVec.smul (m13D : Int) (RadVec.neg rc13)) (
      RadVec.add (RadVec.smul (m23D : Int) (RadVec.neg rc23)) (
      RadVec.add (RadVec.smul (m33D : Int) (RadVec.neg rc33)) (
      RadVec.add (RadVec.smul ((2 - m13O : Nat) : Int) (RadVec.neg rc13)) (
      RadVec.add (RadVec.smul ((6 - m23O : Nat) : Int) (RadVec.neg rc23))
                 (RadVec.smul ((1 - m33O : Nat) : Int) (RadVec.neg rc33)))))))))).eval M := by
    simp only [RadVec.eval_add, RadVec.eval_smul, RadVec.eval_sub] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ⊢
    exact add_nonneg_r ht1 (add_nonneg_r ht2 (add_nonneg_r ht3 (add_nonneg_r ht4
      (add_nonneg_r ht5 (add_nonneg_r ht6 (add_nonneg_r ht7 (add_nonneg_r ht8 ht9)))))))
  have h3_lt : (RadVec.smul 3 D.euRadVec).eval M < (RadVec.smul 3 Dopt.euRadVec).eval M := by
    apply lt_of_sub_pos
    rw [← RadVec.eval_sub M, hdiff_rad, RadVec.eval_add]
    exact lt_of_lt_of_le hmargin_pos (by
      have := add_le_add (O.le_refl (marginVec.eval M)) htail
      rwa [add_zero] at this)
  rw [RadVec.eval_smul, RadVec.eval_smul] at h3_lt
  have hof3 : ofInt (R := R) 3 = ofNat 3 := rfl
  rw [hof3] at h3_lt
  exact ofNat_succ_mul_lt_cancel 2 h3_lt

private theorem decomp_n3_ge3_strict_lt {n k : Nat} (D : SegmentDecomp n k)
    (hne : D.n3 ≠ optN3 k) :
    D.euRadVec.eval M < (optDecomp n k D.hk_ge D.hk_le).euRadVec.eval M := by
  have hp := optN34_props k D.hk_ge
  have hk_eq := D.hk_eq
  have hm_ex : ∃ m : Nat, 1 ≤ m ∧ D.n3 = optN3 k + 3 * m ∧ optN4 k = D.n4 + 2 * m := by
    have hdiff_n3 : 2 * D.n3 + 3 * D.n4 = 2 * optN3 k + 3 * optN4 k := by omega
    have hge : optN3 k ≤ D.n3 := by
      apply Classical.byContradiction; intro hlt
      have : optN3 k - D.n3 = 1 ∨ optN3 k - D.n3 = 2 := by omega
      omega
    have hd_mod : (D.n3 - optN3 k) % 3 = 0 := by omega
    refine ⟨(D.n3 - optN3 k) / 3, by omega, by omega, by omega⟩
  have hk5 : 5 ≤ k := by omega
  let Dopt := optDecomp n k D.hk_ge D.hk_le
  have hdn3 : Dopt.n3 = optN3 k := rfl
  have hdn4 : Dopt.n4 = optN4 k := rfl
  have hopt_n4 : 2 ≤ Dopt.n4 := by change 2 ≤ optN4 k; omega
  have hopt_s13 : Dopt.s13 = 0 := by dsimp [Dopt, optDecomp]; simp [show k ≠ 3 by omega]
  have hopt_s14 : Dopt.s14 = 0 := by dsimp [Dopt, optDecomp]; simp [show k ≠ 4 by omega]
  have hopt_m13_le : 3 * Dopt.n3 - 2 * Dopt.e33 - Dopt.e34 - Dopt.s13 ≤ 2 := by
    rw [hopt_s13]
    change 3 * optN3 k - 2 * optE33 n k - optE34 n k - 0 ≤ 2
    dsimp [optE33, optE34]
    have hle4 : ¬ (k ≤ 4) := by omega
    have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
    have h10 : (1 : Nat) ≠ 0 := by omega
    have h12 : (1 : Nat) ≠ 2 := by omega
    have h20 : (2 : Nat) ≠ 0 := by omega
    rcases hmod with h0 | h1 | h2
    · have := hp.2.2.2.2.1 hk5 h0; simp [hle4, h0, this.1]
    · have := hp.2.2.2.2.2.2 hk5 h1; simp only [hle4, h1, h10, h12, ↓reduceIte, this]
      by_cases ht4 : optN4 k ≤ 4
      · simp [ht4]; omega
      · by_cases hn2 : n - k - 1 ≤ optN4 k - 5 <;> simp [ht4, hn2]
    · have := hp.2.2.2.2.2.1 hk5 h2; simp [hle4, h2, h20, this.1]; omega
  have hopt_m23_le : Dopt.s13 + 2 * Dopt.s33 + Dopt.s34 ≤ 6 := by
    have := Dopt.hs33_le; have := Dopt.hs34_le; have := Dopt.hl3_ge
    change Dopt.s13 + 2 * Dopt.s33 + Dopt.s34 ≤ 6
    have hn3_le2 : Dopt.n3 ≤ 2 := hp.1
    omega
  have hopt_m33_le : Dopt.e33 - Dopt.s33 ≤ 1 := by
    have hs33 := Dopt.hs33_le
    change Dopt.e33 - Dopt.s33 ≤ 1
    by_cases h0 : Dopt.n3 = 0
    · have hl3 := Dopt.hl3_ge; omega
    · have he33 := Dopt.he33_le (Nat.pos_of_ne_zero h0)
      have hn3_le2 : Dopt.n3 ≤ 2 := by rw [hdn3]; exact hp.1
      omega
  have hopt_m22_eq : Dopt.m22 = (n - k - 1) - min (n - k - 1) (Dopt.n3 + Dopt.n4 - 1) := by
    have hsk := Dopt.he_sum
    have hk3ne : k ≠ 3 := by omega
    have hk4ne : k ≠ 4 := by omega
    have h1 : Dopt.s44 = min (n - k - 1) Dopt.e44 := by simp [Dopt, optDecomp, hk3ne, hk4ne]
    have h2 : Dopt.s34 = min ((n - k - 1) - Dopt.s44) Dopt.e34 := by simp [Dopt, optDecomp, hk3ne, hk4ne]
    have h3 : Dopt.s33 = min ((n - k - 1) - Dopt.s44 - Dopt.s34) Dopt.e33 := by simp [Dopt, optDecomp, hk3ne, hk4ne]
    have hm : Dopt.m22 = (n - k - 1) - Dopt.s44 - Dopt.s34 - Dopt.s33 := by have := Dopt.hn2_eq; omega
    have h4 : Dopt.s44 + Dopt.s34 + Dopt.s33 = min (n - k - 1) (Dopt.e44 + Dopt.e34 + Dopt.e33) := by
      have harith : ∀ n2' e44' e34' e33' s44' s34' s33' : Nat,
          s44' = min n2' e44' → s34' = min (n2' - s44') e34' → s33' = min (n2' - s44' - s34') e33' →
          s44' + s34' + s33' = min n2' (e44' + e34' + e33') := by
        intro a b c d e f g p1 p2 p3; omega
      exact harith (n - k - 1) Dopt.e44 Dopt.e34 Dopt.e33 Dopt.s44 Dopt.s34 Dopt.s33 h1 h2 h3
    have harith2 : ∀ n2' m22' s44' s34' s33' e33' e34' e44' n3' n4' : Nat,
        m22' = n2' - s44' - s34' - s33' → s44' + s34' + s33' = min n2' (e44' + e34' + e33') →
        e33' + e34' + e44' = n3' + n4' - 1 → m22' = n2' - min n2' (n3' + n4' - 1) := by
      intro a b c d e f g h i j p1 p2 p3; omega
    exact harith2 (n - k - 1) Dopt.m22 Dopt.s44 Dopt.s34 Dopt.s33 Dopt.e33 Dopt.e34 Dopt.e44 Dopt.n3 Dopt.n4 hm h4 hsk
  exact decomp_n3_ge3_strict_lt_aux M D Dopt
    (by rw [hdn3, hdn4]; exact hm_ex)
    hopt_n4 hopt_s13 hopt_s14 hopt_m13_le hopt_m23_le hopt_m33_le hopt_m22_eq

theorem segmentDecomp_opt_bound_and_iff {n k : Nat} (D : SegmentDecomp n k) :
    D.euRadVec.eval M ≤ (optEuRadVec n k).eval M ∧
    (D.euRadVec.eval M = (optEuRadVec n k).eval M ↔ IsOptDecomp D) := by
  have hk_ge := D.hk_ge
  have hk_le := D.hk_le
  have hk_ne1 : k ≠ 1 := by omega
  have hopt_eq : optEuRadVec n k = (optDecomp n k hk_ge hk_le).euRadVec := by
    unfold optEuRadVec; simp [hk_ne1, hk_ge, hk_le]
  rw [hopt_eq]
  by_cases hn3_eq : D.n3 = optN3 k
  · have hn4_eq : D.n4 = optN4 k := by
      have := D.hk_eq; have := (optN34_props k hk_ge).2.1; omega
    by_cases h3 : k = 3
    · subst h3
      have hres := decomp_le_greedy_k3 M D
      refine ⟨hres.1, ?_⟩
      rw [hres.2]
      dsimp [IsOptDecomp, IsOptSkel]
      have hd_n3 : D.n3 = 1 := by have := D.hk_eq; omega
      have hd_n4 : D.n4 = 0 := by have := D.hk_eq; omega
      have he33 : D.e33 = 0 := by have := D.he33_le (by omega); omega
      have he34 : D.e34 = 0 := by have := D.he_sum; omega
      have he44 : D.e44 = 0 := by have := D.he_sum; omega
      have hs14 : D.s14 = 0 := by have := D.hs14_le; omega
      have hs33 : D.s33 = 0 := by have := D.hs33_le; omega
      have hs34 : D.s34 = 0 := by have := D.hs34_le; omega
      have hs44 : D.s44 = 0 := by have := D.hs44_le; omega
      simp [hn3_eq, hn4_eq, he33, he34, he44, hs14, hs33, hs34, hs44]
    · by_cases h4 : k = 4
      · subst h4
        have hres := decomp_le_greedy_k4 M D
        refine ⟨hres.1, ?_⟩
        rw [hres.2]
        dsimp [IsOptDecomp, IsOptSkel]
        have hd_n3 : D.n3 = 0 := by have := D.hk_eq; omega
        have hd_n4 : D.n4 = 1 := by have := D.hk_eq; omega
        have he33 : D.e33 = 0 := by have := D.he_sum; omega
        have he34 : D.e34 = 0 := by have := D.he_sum; omega
        have he44 : D.e44 = 0 := by have := D.he44_le (by omega); omega
        have hs13 : D.s13 = 0 := by have := D.hs13_le; omega
        have hs33 : D.s33 = 0 := by have := D.hs33_le; omega
        have hs34 : D.s34 = 0 := by have := D.hs34_le; omega
        have hs44 : D.s44 = 0 := by have := D.hs44_le; omega
        simp [hn3_eq, hn4_eq, he33, he34, he44, hs13, hs33, hs34, hs44]
      · have hk5 : 5 ≤ k := by omega
        have hres1 := decomp_le_greedy_ge5 M D hk5
        have hres2 := optSkel_greedy_ge5 M D hk5 hn3_eq hn4_eq
        have hopt_g := optDecomp_ge5_eq_greedy n k hk5 hk_le
        dsimp only at hopt_g
        have hopt_n3 : (optDecomp n k hk_ge hk_le).n3 = optN3 k := rfl
        have hopt_n4 : (optDecomp n k hk_ge hk_le).n4 = optN4 k := rfl
        have hopt_e33 : (optDecomp n k hk_ge hk_le).e33 = optE33 n k := rfl
        have hopt_e34 : (optDecomp n k hk_ge hk_le).e34 = optE34 n k := rfl
        have hopt_e44 : (optDecomp n k hk_ge hk_le).e44 = optE44 n k := rfl
        rw [hopt_n3, hopt_n4, hopt_e33, hopt_e34, hopt_e44] at hopt_g
        rw [hopt_g]
        refine ⟨O.le_trans _ _ _ hres1.1 hres2.1, ?_⟩
        constructor
        · intro heq
          have heq1 : D.euRadVec.eval M = (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M :=
            O.le_antisymm _ _ hres1.1 (by rw [heq]; exact hres2.1)
          have heq2 : (evalGreedyVec D.n3 D.n4 D.e33 D.e34 D.e44 (n - k - 1)).eval M =
              (evalGreedyVec (optN3 k) (optN4 k) (optE33 n k) (optE34 n k) (optE44 n k) (n - k - 1)).eval M := by
            rw [← heq1, heq]
          have hs_iff := hres1.2.mp heq1
          have hsk_iff := hres2.2.mp heq2
          dsimp [IsOptDecomp]
          simp [h3, h4, hsk_iff, hs_iff]
        · intro hiso
          dsimp [IsOptDecomp] at hiso
          simp only [h3, h4, ↓reduceIte] at hiso
          have heq1 := hres1.2.mpr hiso.2
          have heq2 := hres2.2.mpr hiso.1
          exact heq1.trans heq2
  · have hlt := decomp_n3_ge3_strict_lt M D hn3_eq
    refine ⟨le_of_lt hlt, ?_⟩
    constructor
    · intro heq; exact False.elim (not_le_of_lt hlt (by rw [heq]; exact O.le_refl _))
    · intro hiso; exact False.elim (hn3_eq hiso.1.1)

/-- **Main Theorem resolving Open Problem (O1)**:
    For every chemical tree `G` of order `n ≥ 2`, `G.segCount ≠ 2`, and
    `EU(G) ≤ EU*(n, k)` holds in every ordered ring containing the radicals.
    Moreover, for `k = 1` every tree achieves equality (unique path `P_n`),
    and for `k ≥ 3` equality holds iff `G` admits an optimal `SegmentDecomp`. -/
theorem chemical_tree_segment_max {n : Nat} (G : SimpleGraph n) (hn : 2 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) :
    G.segCount ≠ 2 ∧
    G.euRadVec.eval M ≤ (optEuRadVec n G.segCount).eval M := by
  have hdegs := isTree_deg_and_seg_eqs G hn ht hchem
  refine ⟨hdegs.2.2.1, ?_⟩
  by_cases hk1 : G.segCount = 1
  · have hk1_eq := isTree_k1_eq G hn ht hchem hk1
    have hopt_k1 : optEuRadVec n G.segCount =
        if n = 2 then euBasis 1 1
        else RadVec.add (RadVec.smul 2 (euBasis 1 2)) (RadVec.smul ((n - 3 : Nat) : Int) (euBasis 2 2)) := by
      unfold optEuRadVec; simp [hk1]
    rw [hk1_eq, hopt_k1]
    exact O.le_refl _
  · have hk3 : 3 ≤ G.segCount := by omega
    have hn4 : 4 ≤ n := by omega
    obtain ⟨D, _, _, _, hvec⟩ := exists_segmentDecomp G hn4 ht hchem hk3
    rw [hvec]
    exact (segmentDecomp_opt_bound_and_iff M D).1

theorem chemical_tree_segment_max_iff {n : Nat} (G : SimpleGraph n) (hn : 4 ≤ n)
    (ht : G.IsTree) (hchem : G.IsChemical) (hk3 : 3 ≤ G.segCount) :
    G.euRadVec.eval M = (optEuRadVec n G.segCount).eval M ↔
    ∃ D : SegmentDecomp n G.segCount, G.euRadVec = D.euRadVec ∧ IsOptDecomp D := by
  obtain ⟨D, _, _, _, hvec⟩ := exists_segmentDecomp G hn ht hchem hk3
  have hiff := (segmentDecomp_opt_bound_and_iff M D).2
  constructor
  · intro heq
    rw [hvec] at heq
    exact ⟨D, hvec, hiff.mp heq⟩
  · rintro ⟨D', hvec', hiso'⟩
    rw [hvec']
    exact (segmentDecomp_opt_bound_and_iff M D').2.mpr hiso'

end Optimality2
end SimpleGraph

/-! ## Section 3D: Explicit Sharpness & Extremal Chemical Tree Constructions -/

namespace SimpleGraph

private theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [sumList, ih]

private theorem sumList_finRange_succ_last (m : Nat) (f : Fin (m + 1) → Nat) :
    sumList (List.finRange (m + 1)) f =
    sumList (List.finRange m) (fun i => f i.castSucc) + f (Fin.last m) := by
  induction m with
  | zero =>
    change f ⟨0, by omega⟩ + 0 = 0 + f ⟨0, by omega⟩
    omega
  | succ m ih =>
    rw [List.finRange_succ, sumList, sumList_map]
    rw [ih (fun x => f x.succ)]
    rw [List.finRange_succ, sumList, sumList_map]
    have h0 : f (Fin.castSucc 0) = f 0 := rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp [Fin.last]
    have hmid : (fun i : Fin m => f i.castSucc.succ) = (fun i : Fin m => f i.succ.castSucc) := by
      funext i; apply congrArg f; ext; simp
    rw [h0, hlast, hmid]
    omega

private theorem countP_finRange_succ_last (m : Nat) (p : Fin (m + 1) → Bool) :
    (List.finRange (m + 1)).countP p =
    (List.finRange m).countP (fun i => p i.castSucc) + (if p (Fin.last m) then 1 else 0) := by
  simp only [countP_eq_sumList]
  exact sumList_finRange_succ_last m (fun i => if p i then 1 else 0)

def parentGraph (n : Nat) (parent : Fin n → Nat) : SimpleGraph n where
  adj i j := decide ((0 < i.val ∧ parent i = j.val ∧ j.val < i.val) ∨
                     (0 < j.val ∧ parent j = i.val ∧ i.val < j.val))
  symm := by
    intro i j
    simp [or_comm]
  loopless := by
    intro i
    simp

theorem parentGraph_isConnected {n : Nat} (hn : 1 ≤ n) (parent : Fin n → Nat)
    (hp : ∀ i : Fin n, 0 < i.val → parent i < i.val) :
    (parentGraph n parent).IsConnected := by
  have hreach0 : ∀ bound : Nat, ∀ i : Fin n, i.val ≤ bound →
      (parentGraph n parent).Reachable i ⟨0, hn⟩ := by
    intro bound
    induction bound with
    | zero =>
      intro i hi
      have hi0 : i = ⟨0, hn⟩ := Fin.ext (by change i.val = 0; omega)
      rw [hi0]; exact Reachable.refl
    | succ b ih =>
      intro i hi
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, hn⟩ := Fin.ext hi0; rw [this]; exact Reachable.refl
      · have hpos : 0 < i.val := by omega
        have hpi := hp i hpos
        let p : Fin n := ⟨parent i, by omega⟩
        have hadj : (parentGraph n parent).adj i p = true := by
          simp [parentGraph, hpos, p, hpi]
        have hrp := ih p (by simp [p]; omega)
        exact Reachable.trans (Reachable.step Reachable.refl hadj) hrp
  intro u v
  exact Reachable.trans (hreach0 n u (by omega)) (Reachable.symm (hreach0 n v (by omega)))

theorem parentGraph_deg {n : Nat} (parent : Fin n → Nat)
    (hp : ∀ i : Fin n, 0 < i.val → parent i < i.val) (u : Fin n) :
    (parentGraph n parent).deg u =
    (if 0 < u.val then 1 else 0) +
    (List.finRange n).countP (fun j => decide (0 < j.val ∧ parent j = u.val)) := by
  unfold deg
  have hpart : ∀ j : Fin n,
      (if (parentGraph n parent).adj u j then 1 else 0) =
      (if decide (0 < u.val ∧ parent u = j.val) then 1 else 0) +
      (if decide (0 < j.val ∧ parent j = u.val) then 1 else 0) := by
    intro j
    by_cases h1 : 0 < u.val ∧ parent u = j.val
    · have hjlt : j.val < u.val := by have := hp u h1.1; omega
      have h2 : ¬ (0 < j.val ∧ parent j = u.val ∧ u.val < j.val) := by omega
      have h2' : ¬ (0 < j.val ∧ parent j = u.val) := by
        intro hc; have := hp j hc.1; omega
      simp [parentGraph, h1, hjlt, h2']
    · by_cases h2 : 0 < j.val ∧ parent j = u.val
      · have hult : u.val < j.val := by have := hp j h2.1; omega
        simp [parentGraph, h1, h2, hult]
      · have h1' : ¬ (0 < u.val ∧ parent u = j.val ∧ j.val < u.val) := fun h => h1 ⟨h.1, h.2.1⟩
        have h2' : ¬ (0 < j.val ∧ parent j = u.val ∧ u.val < j.val) := fun h => h2 ⟨h.1, h.2.1⟩
        simp [parentGraph, h1, h2, h1', h2']
  simp only [countP_eq_sumList]
  have hsum : sumList (List.finRange n) (fun j => if (parentGraph n parent).adj u j then 1 else 0) =
      sumList (List.finRange n) (fun j => if decide (0 < u.val ∧ parent u = j.val) then 1 else 0) +
      sumList (List.finRange n) (fun j => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0) := by
    have hpart' : (fun j : Fin n => if (parentGraph n parent).adj u j then 1 else 0) =
        (fun j : Fin n => (if decide (0 < u.val ∧ parent u = j.val) then 1 else 0) +
          (if decide (0 < j.val ∧ parent j = u.val) then 1 else 0)) := funext hpart
    rw [hpart', sumList_add]
  rw [hsum]
  congr 1
  by_cases hu : 0 < u.val
  · have hpu : parent u < n := by have := hp u hu; omega
    let p : Fin n := ⟨parent u, hpu⟩
    have hpeq : (fun j : Fin n => if decide (0 < u.val ∧ parent u = j.val) then 1 else 0) =
        (fun j : Fin n => if decide (j = p) then 1 else 0) := by
      funext j
      by_cases hje : j = p
      · subst hje; simp [hu, p]
      · have hne : j.val ≠ parent u := fun h => hje (Fin.ext h)
        simp [hu, hne.symm, hje]
    rw [hpeq, ← countP_eq_sumList, countP_finRange_eq_one p]
    simp [hu]
  · simp [hu]
    exact sumList_zero _

theorem parentGraph_isTree {n : Nat} (hn : 1 ≤ n) (parent : Fin n → Nat)
    (hp : ∀ i : Fin n, 0 < i.val → parent i < i.val) :
    (parentGraph n parent).IsTree := by
  refine ⟨parentGraph_isConnected hn parent hp, ?_⟩
  have h2e := (parentGraph n parent).two_mul_edgeCount_eq_sum_deg
  have hsum_deg : sumList (List.finRange n) (parentGraph n parent).deg = 2 * (n - 1) := by
    have hfn : sumList (List.finRange n) (parentGraph n parent).deg =
        sumList (List.finRange n) (fun u => if 0 < u.val then 1 else 0) +
        sumList (List.finRange n) (fun u =>
          sumList (List.finRange n) (fun j => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0)) := by
      have hpart' : (parentGraph n parent).deg = (fun u => (if 0 < u.val then 1 else 0) +
          sumList (List.finRange n) (fun j => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0)) := by
        funext u; rw [parentGraph_deg parent hp u, countP_eq_sumList]
      rw [hpart', sumList_add]
    rw [hfn]
    have h1 : sumList (List.finRange n) (fun u : Fin n => if 0 < u.val then 1 else 0) = n - 1 := by
      have hdec : (fun u : Fin n => if 0 < u.val then 1 else 0) =
          (fun u : Fin n => if decide (0 < u.val) = true then 1 else 0) := by
        funext u; simp
      rw [hdec, ← countP_eq_sumList]
      have hsplit : (List.finRange n).countP (fun u : Fin n => decide (0 < u.val)) +
          (List.finRange n).countP (fun u : Fin n => decide (u = ⟨0, hn⟩)) = n := by
        simp only [countP_eq_sumList]
        rw [← sumList_add]
        have hsum1 : (fun u : Fin n => (if decide (0 < u.val) then 1 else 0) +
            (if decide (u = ⟨0, hn⟩) then 1 else 0)) = (fun _ => 1) := by
          funext u
          by_cases hu0 : u.val = 0
          · have : u = ⟨0, hn⟩ := Fin.ext hu0; simp [this]
          · have hne : u ≠ ⟨0, hn⟩ := fun h => hu0 (congrArg Fin.val h)
            have hpos : 0 < u.val := by omega
            simp [hpos, hne]
        rw [hsum1]
        have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
          intro α l; induction l with | nil => rfl | cons _ _ ih => simp [sumList, ih]; omega
        rw [hlen, List.length_finRange]
      rw [countP_finRange_eq_one ⟨0, hn⟩] at hsplit
      omega
    have h2 : sumList (List.finRange n) (fun u =>
        sumList (List.finRange n) (fun j => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0)) = n - 1 := by
      rw [sumList_comm]
      have hinner : (fun j : Fin n =>
          sumList (List.finRange n) (fun u => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0)) =
          (fun j : Fin n => if 0 < j.val then 1 else 0) := by
        funext j
        by_cases hj : 0 < j.val
        · have hpj : parent j < n := by have := hp j hj; omega
          let p : Fin n := ⟨parent j, hpj⟩
          have heq : (fun u : Fin n => if decide (0 < j.val ∧ parent j = u.val) then 1 else 0) =
              (fun u : Fin n => if decide (u = p) then 1 else 0) := by
            funext u
            by_cases hup : u = p
            · subst hup; simp [hj, p]
            · have hne : parent j ≠ u.val := fun h => hup (Fin.ext h.symm)
              simp [hj, hne, hup]
          rw [heq, ← countP_eq_sumList, countP_finRange_eq_one p]
          simp [hj]
        · simp [hj]
          exact sumList_zero _
      rw [hinner, h1]
    rw [h1, h2]; omega
  omega

theorem parentGraph_edgeType_countP {n : Nat} (parent : Fin n → Nat)
    (hp : ∀ i : Fin n, 0 < i.val → parent i < i.val)
    (P : Fin n → Fin n → Bool) (hPsymm : ∀ u v : Fin n, P u v = P v u) :
    (parentGraph n parent).edgePairs.countP (fun p => P p.1 p.2) =
    (List.finRange n).countP (fun j =>
      if h : 0 < j.val then P ⟨parent j, by have := hp j h; omega⟩ j else false) := by
  have hs := (parentGraph n parent).sum_edgePairs_symm
    (fun u v => if P u v then 1 else 0)
  have h1 : sumList (parentGraph n parent).edgePairs (fun p => (if P p.1 p.2 then 1 else 0) + (if P p.2 p.1 then 1 else 0)) =
      2 * (parentGraph n parent).edgePairs.countP (fun p => P p.1 p.2) := by
    have hfun : (fun p : Fin n × Fin n => (if P p.1 p.2 then 1 else 0) + (if P p.2 p.1 then 1 else 0)) =
        (fun p : Fin n × Fin n => if P p.1 p.2 then 2 else 0) := by
      funext p; rw [hPsymm p.2 p.1]; cases P p.1 p.2 <;> simp
    rw [hfun, sumList_const_mul]
  rw [h1] at hs
  have hrhs : sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if (parentGraph n parent).adj u v then (if P u v then 1 else 0) else 0)) =
      sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if decide (0 < u.val ∧ parent u = v.val) && P u v then 1 else 0)) +
      sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if decide (0 < v.val ∧ parent v = u.val) && P u v then 1 else 0)) := by
    rw [← sumList_add]; congr 1; funext u; rw [← sumList_add]; congr 1; funext v
    by_cases h1a : 0 < u.val ∧ parent u = v.val
    · have hvlt : v.val < u.val := by have := hp u h1a.1; omega
      have h2a : ¬ (0 < v.val ∧ parent v = u.val) := by
        intro hc; have := hp v hc.1; omega
      simp [parentGraph, h1a, hvlt, h2a]
    · by_cases h2a : 0 < v.val ∧ parent v = u.val
      · have hult : u.val < v.val := by have := hp v h2a.1; omega
        simp [parentGraph, h1a, h2a, hult]
      · have h1a' : ¬ (0 < u.val ∧ parent u = v.val ∧ v.val < u.val) := fun h => h1a ⟨h.1, h.2.1⟩
        have h2a' : ¬ (0 < v.val ∧ parent v = u.val ∧ u.val < v.val) := fun h => h2a ⟨h.1, h.2.1⟩
        simp [parentGraph, h1a, h2a, h1a', h2a']
  rw [hrhs] at hs
  have ht1 : sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if decide (0 < u.val ∧ parent u = v.val) && P u v then 1 else 0)) =
      (List.finRange n).countP (fun j =>
        if h : 0 < j.val then P ⟨parent j, by have := hp j h; omega⟩ j else false) := by
    rw [countP_eq_sumList]
    congr 1; funext u
    by_cases hu : 0 < u.val
    · have hpu : parent u < n := by have := hp u hu; omega
      let p : Fin n := ⟨parent u, hpu⟩
      have hinner : (fun v : Fin n => if decide (0 < u.val ∧ parent u = v.val) && P u v then 1 else 0) =
          (fun v : Fin n => if decide (v = p) then (if P u p then 1 else 0) else 0) := by
        funext v
        by_cases hvp : v = p
        · subst hvp; simp [hu, p]
        · have hne : parent u ≠ v.val := fun h => hvp (Fin.ext h.symm)
          simp [hu, hne, hvp]
      rw [hinner, sumList_const_mul, countP_finRange_eq_one p]
      simp [hu]; rw [hPsymm p u]
    · have hinner : (fun v : Fin n => if decide (0 < u.val ∧ parent u = v.val) && P u v then 1 else 0) =
          (fun _ => 0) := by
        funext v; simp [hu]
      rw [hinner]; simp [hu, sumList_zero]
  have ht2 : sumList (List.finRange n) (fun u => sumList (List.finRange n)
        (fun v => if decide (0 < v.val ∧ parent v = u.val) && P u v then 1 else 0)) =
      (List.finRange n).countP (fun j =>
        if h : 0 < j.val then P ⟨parent j, by have := hp j h; omega⟩ j else false) := by
    rw [sumList_comm, countP_eq_sumList]
    congr 1; funext v
    by_cases hv : 0 < v.val
    · have hpv : parent v < n := by have := hp v hv; omega
      let p : Fin n := ⟨parent v, hpv⟩
      have hinner : (fun u : Fin n => if decide (0 < v.val ∧ parent v = u.val) && P u v then 1 else 0) =
          (fun u : Fin n => if decide (u = p) then (if P p v then 1 else 0) else 0) := by
        funext u
        by_cases hup : u = p
        · subst hup; simp [hv, p]
        · have hne : parent v ≠ u.val := fun h => hup (Fin.ext h.symm)
          simp [hv, hne, hup]
      rw [hinner, sumList_const_mul, countP_finRange_eq_one p]
      simp [hv]
      rfl
    · have hinner : (fun u : Fin n => if decide (0 < v.val ∧ parent v = u.val) && P u v then 1 else 0) =
          (fun _ => 0) := by
        funext u; simp [hv]
      rw [hinner]; simp [hv, sumList_zero]
  omega

def subdivideEdge {m : Nat} (G : SimpleGraph m) (a b : Fin m) : SimpleGraph (m + 1) where
  adj u v :=
    if hu : u.val < m then
      if hv : v.val < m then
        let u' : Fin m := ⟨u.val, hu⟩
        let v' : Fin m := ⟨v.val, hv⟩
        G.adj u' v' && !(decide ((u' = a ∧ v' = b) ∨ (u' = b ∧ v' = a)))
      else
        decide (u.val = a.val ∨ u.val = b.val)
    else
      if hv : v.val < m then
        decide (v.val = a.val ∨ v.val = b.val)
      else
        false
  symm := by
    intro u v
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · simp only [hu, hv, ↓reduceDIte]
      rw [G.symm]
      have hswap : ((⟨u.val, hu⟩ = a ∧ ⟨v.val, hv⟩ = b) ∨ (⟨u.val, hu⟩ = b ∧ ⟨v.val, hv⟩ = a)) ↔
          ((⟨v.val, hv⟩ = a ∧ ⟨u.val, hu⟩ = b) ∨ (⟨v.val, hv⟩ = b ∧ ⟨u.val, hu⟩ = a)) := by
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
      rw [decide_eq_decide.mpr hswap]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
    · simp only [hu, hv, ↓reduceDIte]
  loopless := by
    intro u
    by_cases hu : u.val < m
    · simp [hu, G.loopless]
    · simp [hu]

theorem subdivideEdge_adj_last {m : Nat} (G : SimpleGraph m) (a b : Fin m) :
    (subdivideEdge G a b).adj a.castSucc (Fin.last m) = true ∧
    (subdivideEdge G a b).adj (Fin.last m) b.castSucc = true := by
  have ha : a.castSucc.val < m := a.isLt
  have hb : b.castSucc.val < m := b.isLt
  have hl : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
  constructor
  · simp only [subdivideEdge, ha, hl, ↓reduceDIte, decide_eq_true_eq]
    left; rfl
  · simp only [subdivideEdge, hb, hl, ↓reduceDIte, decide_eq_true_eq]
    right; rfl

theorem subdivideEdge_adj_castSucc {m : Nat} (G : SimpleGraph m) (a b u v : Fin m)
    (hne1 : ¬ (u = a ∧ v = b)) (hne2 : ¬ (u = b ∧ v = a)) :
    (subdivideEdge G a b).adj u.castSucc v.castSucc = G.adj u v := by
  have hu : u.castSucc.val < m := u.isLt
  have hv : v.castSucc.val < m := v.isLt
  have hu' : (⟨u.castSucc.val, hu⟩ : Fin m) = u := Fin.ext rfl
  have hv' : (⟨v.castSucc.val, hv⟩ : Fin m) = v := Fin.ext rfl
  have hnot : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := fun h => by
    rcases h with h | h <;> contradiction
  simp only [subdivideEdge, hu, hv, ↓reduceDIte, hu', hv', decide_eq_false hnot,
    Bool.not_false, Bool.and_true]

theorem subdivideEdge_deg_last {m : Nat} (G : SimpleGraph m) (a b : Fin m) (hab : G.adj a b = true) :
    (subdivideEdge G a b).deg (Fin.last m) = 2 := by
  have hne : a ≠ b := by intro h; subst h; rw [G.loopless] at hab; contradiction
  unfold deg
  rw [countP_finRange_succ_last]
  have hnot : (subdivideEdge G a b).adj (Fin.last m) (Fin.last m) = false := (subdivideEdge G a b).loopless _
  rw [hnot]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hpred : (fun i : Fin m => (subdivideEdge G a b).adj (Fin.last m) i.castSucc) =
      (fun i : Fin m => decide (i = a) || decide (i = b)) := by
    funext i
    have hi : i.castSucc.val < m := i.isLt
    have hl : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
    have hi_eq : (i.castSucc.val = a.val ∨ i.castSucc.val = b.val) ↔ (i = a ∨ i = b) := by
      constructor
      · rintro (h | h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    simp only [subdivideEdge, hi, hl, ↓reduceDIte]
    rw [decide_eq_decide.mpr hi_eq, Bool.decide_or]
  rw [hpred]
  have hsplit : (List.finRange m).countP (fun i => decide (i = a) || decide (i = b)) =
      (List.finRange m).countP (fun i => decide (i = a)) +
      (List.finRange m).countP (fun i => decide (i = b)) := by
    simp only [countP_eq_sumList]
    rw [← sumList_add]
    congr 1; funext i
    by_cases hia : i = a
    · subst hia; simp [hne]
    · by_cases hib : i = b
      · subst hib; simp [hne.symm]
      · simp [hia, hib]
  rw [hsplit, countP_finRange_eq_one a, countP_finRange_eq_one b]

theorem subdivideEdge_deg_castSucc {m : Nat} (G : SimpleGraph m) (a b u : Fin m) (hab : G.adj a b = true) :
    (subdivideEdge G a b).deg u.castSucc = G.deg u := by
  have hne : a ≠ b := by intro h; subst h; rw [G.loopless] at hab; contradiction
  have hab' : G.adj b a = true := by rw [G.symm]; exact hab
  unfold deg
  rw [countP_finRange_succ_last]
  have hlast : (subdivideEdge G a b).adj u.castSucc (Fin.last m) = decide (u = a ∨ u = b) := by
    have hu : u.castSucc.val < m := u.isLt
    have hl : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
    have hueq : (u.castSucc.val = a.val ∨ u.castSucc.val = b.val) ↔ (u = a ∨ u = b) := by
      constructor
      · rintro (h | h)
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    simp only [subdivideEdge, hu, hl, ↓reduceDIte]
    exact decide_eq_decide.mpr hueq
  rw [hlast]
  by_cases hua : u = a
  · subst hua
    have hsum : (List.finRange m).countP (fun i => (subdivideEdge G u b).adj u.castSucc i.castSucc) + 1 =
        (List.finRange m).countP (G.adj u) := by
      have hpart : ∀ i : Fin m,
          (if (subdivideEdge G u b).adj u.castSucc i.castSucc then 1 else 0) +
          (if decide (i = b) then 1 else 0) = (if G.adj u i then 1 else 0) := by
        intro i
        by_cases hib : i = b
        · subst hib
          have hfalse : (subdivideEdge G u i).adj u.castSucc i.castSucc = false := by
            have hu : u.castSucc.val < m := u.isLt
            have hi : i.castSucc.val < m := i.isLt
            have hu' : (⟨u.castSucc.val, hu⟩ : Fin m) = u := Fin.ext rfl
            have hi' : (⟨i.castSucc.val, hi⟩ : Fin m) = i := Fin.ext rfl
            dsimp only [subdivideEdge]
            simp only [hu, hi, ↓reduceDIte, hu', hi']
            simp
          simp [hfalse, hab]
        · rw [subdivideEdge_adj_castSucc G u b u i (fun h => hib h.2) (fun h => hne h.1)]
          simp [hib]
      simp only [countP_eq_sumList]
      conv => lhs; arg 2; rw [← countP_finRange_eq_one b, countP_eq_sumList]
      rw [← sumList_add]
      congr 1; funext i; exact hpart i
    simp
    exact hsum
  · by_cases hub : u = b
    · subst hub
      have hsum : (List.finRange m).countP (fun i => (subdivideEdge G a u).adj u.castSucc i.castSucc) + 1 =
          (List.finRange m).countP (G.adj u) := by
        have hpart : ∀ i : Fin m,
            (if (subdivideEdge G a u).adj u.castSucc i.castSucc then 1 else 0) +
            (if decide (i = a) then 1 else 0) = (if G.adj u i then 1 else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia
            have hfalse : (subdivideEdge G i u).adj u.castSucc i.castSucc = false := by
              have hu : u.castSucc.val < m := u.isLt
              have hi : i.castSucc.val < m := i.isLt
              have hu' : (⟨u.castSucc.val, hu⟩ : Fin m) = u := Fin.ext rfl
              have hi' : (⟨i.castSucc.val, hi⟩ : Fin m) = i := Fin.ext rfl
              dsimp only [subdivideEdge]
              simp only [hu, hi, ↓reduceDIte, hu', hi']
              simp
            simp [hfalse, hab']
          · rw [subdivideEdge_adj_castSucc G a u u i (fun h => hne h.1.symm) (fun h => hia h.2)]
            simp [hia]
        simp only [countP_eq_sumList]
        conv => lhs; arg 2; rw [← countP_finRange_eq_one a, countP_eq_sumList]
        rw [← sumList_add]
        congr 1; funext i; exact hpart i
      simp
      exact hsum
    · have hor : ¬ (u = a ∨ u = b) := fun h => by rcases h with h | h <;> contradiction
      simp only [decide_eq_false hor, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      congr 1; funext i
      exact subdivideEdge_adj_castSucc G a b u i (fun h => hua h.1) (fun h => hub h.1)

theorem subdivideEdge_isTree {m : Nat} (G : SimpleGraph m) (a b : Fin m)
    (hab : G.adj a b = true) (ht : G.IsTree) :
    (subdivideEdge G a b).IsTree := by
  have hreach_cast : ∀ u v : Fin m, G.Reachable u v →
      (subdivideEdge G a b).Reachable u.castSucc v.castSucc := by
    intro u v h
    induction h with
    | refl => exact Reachable.refl
    | @step x y _ hxy ih =>
      by_cases hxy1 : x = a ∧ y = b
      · rcases hxy1 with ⟨rfl, rfl⟩
        exact Reachable.trans ih (Reachable.trans
          (Reachable.step Reachable.refl (subdivideEdge_adj_last G x y).1)
          (Reachable.step Reachable.refl (subdivideEdge_adj_last G x y).2))
      · by_cases hxy2 : x = b ∧ y = a
        · rcases hxy2 with ⟨rfl, rfl⟩
          have hadj1 : (subdivideEdge G y x).adj x.castSucc (Fin.last m) = true := by
            rw [(subdivideEdge G y x).symm]; exact (subdivideEdge_adj_last G y x).2
          have hadj2 : (subdivideEdge G y x).adj (Fin.last m) y.castSucc = true := by
            rw [(subdivideEdge G y x).symm]; exact (subdivideEdge_adj_last G y x).1
          exact Reachable.trans ih (Reachable.trans
            (Reachable.step Reachable.refl hadj1)
            (Reachable.step Reachable.refl hadj2))
        · exact Reachable.step ih (by rw [subdivideEdge_adj_castSucc G a b x y hxy1 hxy2]; exact hxy)
  have hconn : (subdivideEdge G a b).IsConnected := by
    have hfrom_u : ∀ u : Fin (m + 1), (subdivideEdge G a b).Reachable u a.castSucc := by
      intro u
      by_cases hu : u.val < m
      · have heq : u = (⟨u.val, hu⟩ : Fin m).castSucc := Fin.ext rfl
        rw [heq]; exact hreach_cast _ _ (ht.1 _ _)
      · have heq : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        rw [heq]
        have hadj : (subdivideEdge G a b).adj (Fin.last m) a.castSucc = true := by
          rw [(subdivideEdge G a b).symm]; exact (subdivideEdge_adj_last G a b).1
        exact Reachable.step Reachable.refl hadj
    intro u v
    exact Reachable.trans (hfrom_u u) (Reachable.symm (hfrom_u v))
  refine ⟨hconn, ?_⟩
  have h2e := (subdivideEdge G a b).two_mul_edgeCount_eq_sum_deg
  have h2eG := G.two_mul_edgeCount_eq_sum_deg
  have hsum : sumList (List.finRange (m + 1)) (subdivideEdge G a b).deg =
      sumList (List.finRange m) G.deg + 2 := by
    rw [sumList_finRange_succ_last, subdivideEdge_deg_last G a b hab]
    congr 1; congr 1; funext i
    exact subdivideEdge_deg_castSucc G a b i hab
  have ht2 := ht.2
  omega

theorem subdivideEdge_isChemical_and_seg {m : Nat} (G : SimpleGraph m) (a b : Fin m)
    (hab : G.adj a b = true) (hisoG : G.HasNoIsolated) (hchem : G.IsChemical) :
    (subdivideEdge G a b).IsChemical ∧
    (subdivideEdge G a b).HasNoIsolated ∧
    (subdivideEdge G a b).segCount = G.segCount ∧
    (subdivideEdge G a b).degCount 2 = G.degCount 2 + 1 := by
  have hch : (subdivideEdge G a b).IsChemical := by
    intro u
    by_cases hu : u.val < m
    · have heq : u = (⟨u.val, hu⟩ : Fin m).castSucc := Fin.ext rfl
      rw [heq, subdivideEdge_deg_castSucc G a b _ hab]; exact hchem _
    · have heq : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [heq, subdivideEdge_deg_last G a b hab]; omega
  have hiso : (subdivideEdge G a b).HasNoIsolated := by
    intro u
    by_cases hu : u.val < m
    · have heq : u = (⟨u.val, hu⟩ : Fin m).castSucc := Fin.ext rfl
      rw [heq, subdivideEdge_deg_castSucc G a b _ hab]; exact hisoG _
    · have heq : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
      rw [heq, subdivideEdge_deg_last G a b hab]; omega
  have hdc : ∀ d : Nat, (subdivideEdge G a b).degCount d =
      G.degCount d + (if d = 2 then 1 else 0) := by
    intro d
    unfold degCount
    rw [countP_finRange_succ_last]
    have hlast : (subdivideEdge G a b).deg (Fin.last m) = 2 := subdivideEdge_deg_last G a b hab
    have hcast : (fun i : Fin m => decide ((subdivideEdge G a b).deg i.castSucc = d)) =
        (fun i : Fin m => decide (G.deg i = d)) := by
      funext i; rw [subdivideEdge_deg_castSucc G a b i hab]
    rw [hcast, hlast]
    by_cases hd2 : d = 2
    · subst hd2; simp
    · have hne : ¬ (2 = d) := fun h => hd2 h.symm
      simp [hd2, hne]
  have hseg : (subdivideEdge G a b).segCount = G.segCount := by
    unfold segCount
    rw [hdc 1, hdc 3, hdc 4]
    simp
  exact ⟨hch, hiso, hseg, by simpa using hdc 2⟩

theorem subdivideEdge_edgeTypeCount {m : Nat} (G : SimpleGraph m) (a b : Fin m)
    (hab : G.adj a b = true) (i j : Nat) :
    (subdivideEdge G a b).edgeTypeCount i j +
      (if decide (min (G.deg a) (G.deg b) = min i j ∧ max (G.deg a) (G.deg b) = max i j) then 1 else 0) =
    G.edgeTypeCount i j +
      (if decide (min 2 (G.deg a) = min i j ∧ max 2 (G.deg a) = max i j) then 1 else 0) +
      (if decide (min 2 (G.deg b) = min i j ∧ max 2 (G.deg b) = max i j) then 1 else 0) := by
  have hne : a ≠ b := by intro h; subst h; rw [G.loopless] at hab; contradiction
  have hab' : G.adj b a = true := by rw [G.symm]; exact hab
  let G' := subdivideEdge G a b
  let P : Nat → Nat → Bool := fun x y => decide (min x y = min i j ∧ max x y = max i j)
  have hPsymm : ∀ x y, P x y = P y x := by
    intro x y; simp [P, Nat.min_comm, Nat.max_comm]
  have hsG : 2 * G.edgeTypeCount i j =
      sumList (List.finRange m) (fun u => sumList (List.finRange m)
        (fun v => if G.adj u v && P (G.deg u) (G.deg v) then 1 else 0)) := by
    have hs := G.sum_edgePairs_symm (fun u v => if P (G.deg u) (G.deg v) then 1 else 0)
    have h1 : sumList G.edgePairs (fun p =>
          (if P (G.deg p.1) (G.deg p.2) then 1 else 0) +
          (if P (G.deg p.2) (G.deg p.1) then 1 else 0)) =
        2 * G.edgeTypeCount i j := by
      unfold edgeTypeCount
      have hfun : (fun p : Fin m × Fin m =>
            (if P (G.deg p.1) (G.deg p.2) then 1 else 0) +
            (if P (G.deg p.2) (G.deg p.1) then 1 else 0)) =
          (fun p : Fin m × Fin m => if P (G.deg p.1) (G.deg p.2) then 2 else 0) := by
        funext p; rw [hPsymm (G.deg p.2) (G.deg p.1)]
        cases P (G.deg p.1) (G.deg p.2) <;> simp
      rw [hfun, sumList_const_mul]
    rw [h1] at hs
    rw [hs]
    congr 1; funext u; congr 1; funext v
    cases G.adj u v <;> cases P (G.deg u) (G.deg v) <;> simp
  have hsG' : 2 * G'.edgeTypeCount i j =
      sumList (List.finRange (m + 1)) (fun u => sumList (List.finRange (m + 1))
        (fun v => if G'.adj u v && P (G'.deg u) (G'.deg v) then 1 else 0)) := by
    have hs := G'.sum_edgePairs_symm (fun u v => if P (G'.deg u) (G'.deg v) then 1 else 0)
    have h1 : sumList G'.edgePairs (fun p =>
          (if P (G'.deg p.1) (G'.deg p.2) then 1 else 0) +
          (if P (G'.deg p.2) (G'.deg p.1) then 1 else 0)) =
        2 * G'.edgeTypeCount i j := by
      unfold edgeTypeCount
      have hfun : (fun p : Fin (m + 1) × Fin (m + 1) =>
            (if P (G'.deg p.1) (G'.deg p.2) then 1 else 0) +
            (if P (G'.deg p.2) (G'.deg p.1) then 1 else 0)) =
          (fun p : Fin (m + 1) × Fin (m + 1) => if P (G'.deg p.1) (G'.deg p.2) then 2 else 0) := by
        funext p; rw [hPsymm (G'.deg p.2) (G'.deg p.1)]
        cases P (G'.deg p.1) (G'.deg p.2) <;> simp
      rw [hfun, sumList_const_mul]
    rw [h1] at hs
    rw [hs]
    congr 1; funext u; congr 1; funext v
    cases G'.adj u v <;> cases P (G'.deg u) (G'.deg v) <;> simp
  rw [sumList_finRange_succ_last] at hsG'
  have hrow_last : sumList (List.finRange (m + 1))
      (fun v => if G'.adj (Fin.last m) v && P (G'.deg (Fin.last m)) (G'.deg v) then 1 else 0) =
      (if P 2 (G.deg a) then 1 else 0) + (if P 2 (G.deg b) then 1 else 0) := by
    rw [sumList_finRange_succ_last, G'.loopless]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hdegL : G'.deg (Fin.last m) = 2 := subdivideEdge_deg_last G a b hab
    have hfun : (fun v : Fin m =>
          if G'.adj (Fin.last m) v.castSucc && P (G'.deg (Fin.last m)) (G'.deg v.castSucc) then 1 else 0) =
        (fun v : Fin m =>
          (if decide (v = a) then (if P 2 (G.deg a) then 1 else 0) else 0) +
          (if decide (v = b) then (if P 2 (G.deg b) then 1 else 0) else 0)) := by
      funext v
      have hdv : G'.deg v.castSucc = G.deg v := subdivideEdge_deg_castSucc G a b v hab
      have hadj : G'.adj (Fin.last m) v.castSucc = (decide (v = a) || decide (v = b)) := by
        have hv : v.castSucc.val < m := v.isLt
        have hl : ¬ ((Fin.last m).val < m) := by simp [Fin.last]
        have hveq : (v.castSucc.val = a.val ∨ v.castSucc.val = b.val) ↔ (v = a ∨ v = b) := by
          constructor
          · rintro (h | h)
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          · rintro (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
        simp only [G', subdivideEdge, hv, hl, ↓reduceDIte]
        rw [decide_eq_decide.mpr hveq, Bool.decide_or]
      rw [hdv, hdegL, hadj]
      by_cases hva : v = a
      · subst hva; simp [hne]
      · by_cases hvb : v = b
        · subst hvb; simp [hne.symm]
        · simp [hva, hvb]
    rw [hfun, sumList_add, sumList_const_mul, sumList_const_mul,
        countP_finRange_eq_one a, countP_finRange_eq_one b]
    omega
  have hcol_last : sumList (List.finRange m) (fun u =>
      if G'.adj u.castSucc (Fin.last m) && P (G'.deg u.castSucc) (G'.deg (Fin.last m)) then 1 else 0) =
      (if P 2 (G.deg a) then 1 else 0) + (if P 2 (G.deg b) then 1 else 0) := by
    have hfun : (fun u : Fin m =>
          if G'.adj u.castSucc (Fin.last m) && P (G'.deg u.castSucc) (G'.deg (Fin.last m)) then 1 else 0) =
        (fun u : Fin m =>
          if G'.adj (Fin.last m) u.castSucc && P (G'.deg (Fin.last m)) (G'.deg u.castSucc) then 1 else 0) := by
      funext u; rw [G'.symm u.castSucc (Fin.last m), hPsymm (G'.deg u.castSucc) (G'.deg (Fin.last m))]
    rw [hfun]
    have hrow2 := hrow_last
    rw [sumList_finRange_succ_last, G'.loopless] at hrow2
    simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hrow2
  have hinner_split : sumList (List.finRange m) (fun u => sumList (List.finRange (m + 1))
      (fun v => if G'.adj u.castSucc v && P (G'.deg u.castSucc) (G'.deg v) then 1 else 0)) =
      sumList (List.finRange m) (fun u => sumList (List.finRange m)
        (fun v => if G'.adj u.castSucc v.castSucc && P (G.deg u) (G.deg v) then 1 else 0)) +
      ((if P 2 (G.deg a) then 1 else 0) + (if P 2 (G.deg b) then 1 else 0)) := by
    have h1 : (fun u : Fin m => sumList (List.finRange (m + 1))
          (fun v => if G'.adj u.castSucc v && P (G'.deg u.castSucc) (G'.deg v) then 1 else 0)) =
        (fun u : Fin m =>
          sumList (List.finRange m) (fun v => if G'.adj u.castSucc v.castSucc && P (G.deg u) (G.deg v) then 1 else 0) +
          (if G'.adj u.castSucc (Fin.last m) && P (G'.deg u.castSucc) (G'.deg (Fin.last m)) then 1 else 0)) := by
      funext u
      rw [sumList_finRange_succ_last]
      congr 1; congr 1; funext v
      rw [subdivideEdge_deg_castSucc G a b u hab, subdivideEdge_deg_castSucc G a b v hab]
    rw [h1, sumList_add, hcol_last]
  have hbulk : sumList (List.finRange m) (fun u => sumList (List.finRange m)
        (fun v => if G'.adj u.castSucc v.castSucc && P (G.deg u) (G.deg v) then 1 else 0)) +
      (2 * (if P (G.deg a) (G.deg b) then 1 else 0)) = 2 * G.edgeTypeCount i j := by
    rw [hsG]
    have hdiff : sumList (List.finRange m) (fun u => sumList (List.finRange m)
          (fun v => if G.adj u v && P (G.deg u) (G.deg v) then 1 else 0)) =
        sumList (List.finRange m) (fun u => sumList (List.finRange m)
          (fun v => if G'.adj u.castSucc v.castSucc && P (G.deg u) (G.deg v) then 1 else 0)) +
        sumList (List.finRange m) (fun u => sumList (List.finRange m)
          (fun v => if decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) && P (G.deg u) (G.deg v) then 1 else 0)) := by
      rw [← sumList_add]; congr 1; funext u; rw [← sumList_add]; congr 1; funext v
      by_cases h1 : u = a ∧ v = b
      · rw [h1.1, h1.2]
        have hf : G'.adj a.castSucc b.castSucc = false := by
          simp [G', subdivideEdge]
        simp [hf, hab]
      · by_cases h2 : u = b ∧ v = a
        · rw [h2.1, h2.2]
          have hf : G'.adj b.castSucc a.castSucc = false := by
            simp [G', subdivideEdge]
          simp [hf, hab', hPsymm (G.deg b) (G.deg a)]
        · rw [subdivideEdge_adj_castSucc G a b u v h1 h2]
          simp [h1, h2]
    have h2ab : sumList (List.finRange m) (fun u => sumList (List.finRange m)
          (fun v => if decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) && P (G.deg u) (G.deg v) then 1 else 0)) =
        2 * (if P (G.deg a) (G.deg b) then 1 else 0) := by
      have hinner : (fun u : Fin m => sumList (List.finRange m)
            (fun v => if decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) && P (G.deg u) (G.deg v) then 1 else 0)) =
          (fun u : Fin m =>
            (if decide (u = a) then (if P (G.deg a) (G.deg b) then 1 else 0) else 0) +
            (if decide (u = b) then (if P (G.deg a) (G.deg b) then 1 else 0) else 0)) := by
        funext u
        by_cases hua : u = a
        · subst hua
          have hfn : (fun v : Fin m =>
                if decide ((u = u ∧ v = b) ∨ (u = b ∧ v = u)) && P (G.deg u) (G.deg v) then 1 else 0) =
              (fun v : Fin m => if decide (v = b) then (if P (G.deg u) (G.deg b) then 1 else 0) else 0) := by
            funext v
            by_cases hvb : v = b
            · subst hvb; simp
            · simp [hvb, hne]
          rw [hfn, sumList_const_mul, countP_finRange_eq_one b]
          simp [hne]
        · by_cases hub : u = b
          · subst hub
            have hfn : (fun v : Fin m =>
                  if decide ((u = a ∧ v = u) ∨ (u = u ∧ v = a)) && P (G.deg u) (G.deg v) then 1 else 0) =
                (fun v : Fin m => if decide (v = a) then (if P (G.deg a) (G.deg u) then 1 else 0) else 0) := by
              funext v
              by_cases hva : v = a
              · subst hva; simp [hPsymm]
              · simp [hva, hne.symm]
            rw [hfn, sumList_const_mul, countP_finRange_eq_one a]
            simp [hne.symm]
          · have hfn : (fun v : Fin m =>
                  if decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) && P (G.deg u) (G.deg v) then 1 else 0) =
                (fun _ => 0) := by
              funext v; simp [hua, hub]
            rw [hfn, sumList_zero]
            simp [hua, hub]
      rw [hinner, sumList_add, sumList_const_mul, sumList_const_mul,
          countP_finRange_eq_one a, countP_finRange_eq_one b]
      omega
    omega
  rw [hrow_last, hinner_split] at hsG'
  dsimp only [G', P] at hsG' hrow_last hinner_split hbulk
  omega

private theorem sum_10_euBasis_indicator (x y : Nat)
    (hx1 : 1 ≤ x) (hx4 : x ≤ 4) (hy1 : 1 ≤ y) (hy4 : y ≤ 4) :
    let ind : Nat → Nat → Int := fun i j =>
      ((if decide (min x y = min i j ∧ max x y = max i j) then 1 else 0 : Nat) : Int)
    RadVec.add (RadVec.smul (ind 1 1) (euBasis 1 1)) (
    RadVec.add (RadVec.smul (ind 1 2) (euBasis 1 2)) (
    RadVec.add (RadVec.smul (ind 1 3) (euBasis 1 3)) (
    RadVec.add (RadVec.smul (ind 1 4) (euBasis 1 4)) (
    RadVec.add (RadVec.smul (ind 2 2) (euBasis 2 2)) (
    RadVec.add (RadVec.smul (ind 2 3) (euBasis 2 3)) (
    RadVec.add (RadVec.smul (ind 2 4) (euBasis 2 4)) (
    RadVec.add (RadVec.smul (ind 3 3) (euBasis 3 3)) (
    RadVec.add (RadVec.smul (ind 3 4) (euBasis 3 4))
               (RadVec.smul (ind 4 4) (euBasis 4 4)))))))))) = euBasis x y := by
  dsimp only
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl | rfl | rfl | rfl <;>
  rcases (show y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 by omega) with rfl | rfl | rfl | rfl <;>
  decide

theorem subdivideEdge_euRadVec {m : Nat} (G : SimpleGraph m) (a b : Fin m)
    (hab : G.adj a b = true) (hisoG : G.HasNoIsolated) (hchem : G.IsChemical) :
    RadVec.add (subdivideEdge G a b).euRadVec (euBasis (G.deg a) (G.deg b)) =
    RadVec.add G.euRadVec (RadVec.add (euBasis 2 (G.deg a)) (euBasis 2 (G.deg b))) := by
  have hprops := subdivideEdge_isChemical_and_seg G a b hab hisoG hchem
  rw [euRadVec_eq_counts (subdivideEdge G a b) hprops.2.1 hprops.1]
  rw [euRadVec_eq_counts G hisoG hchem]
  have ha1 := hisoG a; have ha4 := hchem a
  have hb1 := hisoG b; have hb4 := hchem b
  rw [← sum_10_euBasis_indicator (G.deg a) (G.deg b) ha1 ha4 hb1 hb4]
  rw [← sum_10_euBasis_indicator 2 (G.deg a) (by omega) (by omega) ha1 ha4]
  rw [← sum_10_euBasis_indicator 2 (G.deg b) (by omega) (by omega) hb1 hb4]
  have het := fun i j => subdivideEdge_edgeTypeCount G a b hab i j
  have h11 := het 1 1; have h12 := het 1 2; have h13 := het 1 3; have h14 := het 1 4
  have h22 := het 2 2; have h23 := het 2 3; have h24 := het 2 4
  have h33 := het 3 3; have h34 := het 3 4; have h44 := het 4 4
  rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
      euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

/-! ### Path Graph (`k = 1`) and Iterated Edge Subdivision -/

def pathGraph (n : Nat) : SimpleGraph n :=
  parentGraph n (fun i => i.val - 1)

theorem pathGraph_isTree {n : Nat} (hn : 2 ≤ n) : (pathGraph n).IsTree :=
  parentGraph_isTree (by omega) _ (fun i hi => by omega)

theorem pathGraph_deg {n : Nat} (u : Fin n) :
    (pathGraph n).deg u = (if 0 < u.val then 1 else 0) + (if u.val + 1 < n then 1 else 0) := by
  unfold pathGraph
  rw [parentGraph_deg _ (fun i hi => by omega) u]
  congr 1
  by_cases hu : u.val + 1 < n
  · let c : Fin n := ⟨u.val + 1, hu⟩
    have hpeq : (fun j : Fin n => decide (0 < j.val ∧ j.val - 1 = u.val)) =
        (fun j : Fin n => decide (j = c)) := by
      funext j
      by_cases hjc : j = c
      · subst hjc; simp [c]
      · have hne : ¬ (0 < j.val ∧ j.val - 1 = u.val) := by
          intro h; apply hjc; apply Fin.ext; simp [c]; omega
        simp [hne, hjc]
    rw [hpeq, countP_finRange_eq_one c]
    simp [hu]
  · have hzero : (fun j : Fin n => decide (0 < j.val ∧ j.val - 1 = u.val)) = (fun _ => false) := by
      funext j
      have hne : ¬ (0 < j.val ∧ j.val - 1 = u.val) := by
        intro h; have hj := j.isLt; omega
      simp [hne]
    rw [hzero]
    have hcz : ∀ l : List (Fin n), l.countP (fun _ => false) = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    rw [hcz]
    simp [hu]

theorem pathGraph_k1_props {n : Nat} (hn : 2 ≤ n) :
    (pathGraph n).IsTree ∧ (pathGraph n).IsChemical ∧ (pathGraph n).segCount = 1 ∧
    (pathGraph n).euRadVec = optEuRadVec n 1 := by
  have ht := pathGraph_isTree hn
  have hchem : (pathGraph n).IsChemical := by
    intro u; rw [pathGraph_deg]; split <;> split <;> omega
  have hdegs := isTree_deg_and_seg_eqs (pathGraph n) hn ht hchem
  have hn3 : (pathGraph n).degCount 3 = 0 := by
    unfold degCount
    have h0 : (fun u : Fin n => decide ((pathGraph n).deg u = 3)) = (fun _ => false) := by
      funext u; rw [pathGraph_deg]; split <;> split <;> simp
    rw [h0]
    clear h0
    induction (List.finRange n) with | nil => rfl | cons _ _ ih => simp [ih]
  have hn4 : (pathGraph n).degCount 4 = 0 := by
    unfold degCount
    have h0 : (fun u : Fin n => decide ((pathGraph n).deg u = 4)) = (fun _ => false) := by
      funext u; rw [pathGraph_deg]; split <;> split <;> simp
    rw [h0]
    clear h0
    induction (List.finRange n) with | nil => rfl | cons _ _ ih => simp [ih]
  have hk1 : (pathGraph n).segCount = 1 := by have := hdegs.2.2.2.2.2.mpr ⟨hn3, hn4⟩; exact this
  have heu := isTree_k1_eq (pathGraph n) hn ht hchem hk1
  have hopt : optEuRadVec n 1 =
      if n = 2 then euBasis 1 1
      else RadVec.add (RadVec.smul 2 (euBasis 1 2)) (RadVec.smul ((n - 3 : Nat) : Int) (euBasis 2 2)) := by
    unfold optEuRadVec; simp
  exact ⟨ht, hchem, hk1, by rw [heu, hopt]⟩

def deltaOfPair (d1 d2 : Nat) : RadVec :=
  let a := min d1 d2
  let b := max d1 d2
  if a = 1 ∧ b = 3 then delta13
  else if a = 1 ∧ b = 4 then delta14
  else if a = 3 ∧ b = 3 then delta33
  else if a = 3 ∧ b = 4 then delta34
  else if a = 4 ∧ b = 4 then delta44
  else RadVec.zero

private theorem subdivide_delta_identity (d1 d2 : Nat)
    (hd : (min d1 d2 = 1 ∧ max d1 d2 = 3) ∨ (min d1 d2 = 1 ∧ max d1 d2 = 4) ∨
          (min d1 d2 = 3 ∧ max d1 d2 = 3) ∨ (min d1 d2 = 3 ∧ max d1 d2 = 4) ∨
          (min d1 d2 = 4 ∧ max d1 d2 = 4)) :
    RadVec.sub (RadVec.add (euBasis 2 d1) (euBasis 2 d2)) (euBasis d1 d2) =
    RadVec.add (deltaOfPair d1 d2) (euBasis 2 2) := by
  have hd1 : d1 = 1 ∨ d1 = 3 ∨ d1 = 4 := by omega
  have hd2 : d2 = 1 ∨ d2 = 3 ∨ d2 = 4 := by omega
  rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl
  all_goals
    first
    | exact False.elim (by omega)
    | decide

def subdividePairs {m : Nat} (G : SimpleGraph m) (hm : 1 ≤ m) (L : List (Nat × Nat)) :
    SimpleGraph (m + L.length) :=
  match L with
  | [] => G
  | p :: ps =>
    let Gps := subdividePairs G hm ps
    if h : p.1 < m + ps.length ∧ p.2 < m + ps.length then
      subdivideEdge Gps ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
    else
      subdivideEdge Gps ⟨0, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩
        ⟨0, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩

private theorem radVec_add_assoc (a b c : RadVec) :
    RadVec.add (RadVec.add a b) c = RadVec.add a (RadVec.add b c) := by
  cases a; cases b; cases c; simp [RadVec.add]; omega

private theorem radVec_add_zero_r (a : RadVec) : RadVec.add a RadVec.zero = a := by
  cases a; simp [RadVec.add, RadVec.zero]

private theorem radVec_eq_of_add_eq {a b c d : RadVec}
    (h : RadVec.add a d = RadVec.add b (RadVec.add c d)) :
    a = RadVec.add b c := by
  cases a; cases b; cases c; cases d
  simp [RadVec.add] at h ⊢
  omega

private theorem radVec_eq_add_sub {a b x y z : RadVec}
    (h : RadVec.add a z = RadVec.add b (RadVec.add x y))
    (hd : RadVec.sub (RadVec.add x y) z = d) :
    a = RadVec.add b d := by
  cases a; cases b; cases x; cases y; cases z; cases d
  simp [RadVec.add, RadVec.sub, RadVec.neg] at h hd ⊢
  omega

theorem subdividePairs_props {m : Nat} (G : SimpleGraph m) (hm : 1 ≤ m)
    (ht : G.IsTree) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    ∀ L : List (Nat × Nat), L.Nodup →
    (∀ p ∈ L, p.1 < p.2 ∧ p.2 < m ∧
      (∃ h1 : p.1 < m, ∃ h2 : p.2 < m, G.adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ = true ∧
        ((min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4)))) →
    let G' := subdividePairs G hm L
    G'.IsTree ∧ G'.IsChemical ∧ G'.HasNoIsolated ∧ G'.segCount = G.segCount ∧
    (∀ u : Fin m, G'.deg ⟨u.val, by omega⟩ = G.deg u) ∧
    (∀ u v : Fin m, ¬ ((u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L) →
      G'.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = G.adj u v) ∧
    (∀ hpos : 0 < L.length, G'.deg ⟨m + (L.length - 1), by omega⟩ = 2 ∧
      ∃ p ∈ L, ∃ hp2 : p.2 < m + L.length,
        G'.adj ⟨m + (L.length - 1), by omega⟩ ⟨p.2, hp2⟩ = true) ∧
    G'.euRadVec = RadVec.add G.euRadVec
      (sumRadVec L (fun p => if h : p.1 < m ∧ p.2 < m then
        RadVec.add (deltaOfPair (G.deg ⟨p.1, h.1⟩) (G.deg ⟨p.2, h.2⟩)) (euBasis 2 2) else RadVec.zero)) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨ht, hchem, hiso, rfl, fun _ => rfl, fun _ _ _ => rfl, fun h => False.elim (by simp at h), ?_⟩
    simp [subdividePairs, sumRadVec, radVec_add_zero_r]
  | cons p ps ih =>
    intro hnd hL
    rw [List.nodup_cons] at hnd
    have hps_valid : ∀ q ∈ ps, q.1 < q.2 ∧ q.2 < m ∧
        (∃ h1 : q.1 < m, ∃ h2 : q.2 < m, G.adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ = true ∧ _) :=
      fun q hq => hL q (List.mem_cons_of_mem p hq)
    have ih' := ih hnd.2 hps_valid
    have hp := hL p List.mem_cons_self
    rcases hp with ⟨hp12, hp2m, h1, h2, hadjp, hdegp⟩
    have h1' : p.1 < m + ps.length := by omega
    have h2' : p.2 < m + ps.length := by omega
    have hpnot : ¬ ((((⟨p.1, h1⟩ : Fin m).val, (⟨p.2, h2⟩ : Fin m).val) ∈ ps) ∨
        ((⟨p.2, h2⟩ : Fin m).val, (⟨p.1, h1⟩ : Fin m).val) ∈ ps) := by
      rintro (hmem | hmem)
      · exact hnd.1 hmem
      · have := (hps_valid (p.2, p.1) hmem).1; simp at this; omega
    have hadj_ps : (subdividePairs G hm ps).adj ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ = true := by
      have := ih'.2.2.2.2.2.1 ⟨p.1, h1⟩ ⟨p.2, h2⟩ hpnot
      simpa [this] using hadjp
    let Gps := subdividePairs G hm ps
    let G' := subdividePairs G hm (p :: ps)
    have hG' : G' = subdivideEdge Gps ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ := by
      dsimp only [G', Gps, subdividePairs]; simp [h1', h2']
    have ht' : G'.IsTree := by rw [hG']; exact subdivideEdge_isTree Gps _ _ hadj_ps ih'.1
    have hprops := subdivideEdge_isChemical_and_seg Gps ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ hadj_ps ih'.2.2.1 ih'.2.1
    have hch' : G'.IsChemical := by rw [hG']; exact hprops.1
    have hiso' : G'.HasNoIsolated := by rw [hG']; exact hprops.2.1
    have hseg' : G'.segCount = G.segCount := by
      rw [hG', hprops.2.2.1, ih'.2.2.2.1]
    have hdeg' : ∀ u : Fin m, G'.deg ⟨u.val, by omega⟩ = G.deg u := by
      intro u
      have hu' : (⟨u.val, by omega⟩ : Fin (m + (ps.length + 1))) = (⟨u.val, by omega⟩ : Fin (m + ps.length)).castSucc :=
        Fin.ext rfl
      rw [hG', hu', subdivideEdge_deg_castSucc Gps _ _ _ hadj_ps, ih'.2.2.2.2.1 u]
    have hadj' : ∀ u v : Fin m, ¬ ((u.val, v.val) ∈ (p :: ps) ∨ (v.val, u.val) ∈ (p :: ps)) →
        G'.adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = G.adj u v := by
      intro u v hnot
      have hnot_ps : ¬ ((u.val, v.val) ∈ ps ∨ (v.val, u.val) ∈ ps) := by
        intro hc; apply hnot
        rcases hc with hc | hc
        · exact Or.inl (List.mem_cons_of_mem p hc)
        · exact Or.inr (List.mem_cons_of_mem p hc)
      have hne1 : ¬ ((⟨u.val, by omega⟩ : Fin (m + ps.length)) = ⟨p.1, h1'⟩ ∧
          (⟨v.val, by omega⟩ : Fin (m + ps.length)) = ⟨p.2, h2'⟩) := by
        intro hc; apply hnot; left
        have e1 : u.val = p.1 := congrArg Fin.val hc.1
        have e2 : v.val = p.2 := congrArg Fin.val hc.2
        have hp_eq : (u.val, v.val) = p := Prod.ext e1 e2
        rw [hp_eq]; exact List.mem_cons_self
      have hne2 : ¬ ((⟨u.val, by omega⟩ : Fin (m + ps.length)) = ⟨p.2, h2'⟩ ∧
          (⟨v.val, by omega⟩ : Fin (m + ps.length)) = ⟨p.1, h1'⟩) := by
        intro hc; apply hnot; right
        have e1 : u.val = p.2 := congrArg Fin.val hc.1
        have e2 : v.val = p.1 := congrArg Fin.val hc.2
        have hp_eq : (v.val, u.val) = p := Prod.ext e2 e1
        rw [hp_eq]; exact List.mem_cons_self
      have hu' : (⟨u.val, by omega⟩ : Fin (m + (ps.length + 1))) = (⟨u.val, by omega⟩ : Fin (m + ps.length)).castSucc :=
        Fin.ext rfl
      have hv' : (⟨v.val, by omega⟩ : Fin (m + (ps.length + 1))) = (⟨v.val, by omega⟩ : Fin (m + ps.length)).castSucc :=
        Fin.ext rfl
      rw [hG', hu', hv', subdivideEdge_adj_castSucc Gps _ _ _ _ hne1 hne2]
      exact ih'.2.2.2.2.2.1 u v hnot_ps
    have hlast' : ∀ hpos : 0 < (p :: ps).length,
        G'.deg ⟨m + ((p :: ps).length - 1), by omega⟩ = 2 ∧
        ∃ q ∈ (p :: ps), ∃ hq2 : q.2 < m + (p :: ps).length,
          G'.adj ⟨m + ((p :: ps).length - 1), by omega⟩ ⟨q.2, hq2⟩ = true := by
      intro _
      have hlen : m + ((p :: ps).length - 1) = m + ps.length := by simp [List.length_cons]
      have hlast_eq : (⟨m + ((p :: ps).length - 1), by omega⟩ : Fin (m + (p :: ps).length)) =
          Fin.last (m + ps.length) := Fin.ext (by simp [Fin.last])
      rw [hlast_eq, hG']
      refine ⟨subdivideEdge_deg_last Gps _ _ hadj_ps, p, List.mem_cons_self, by omega, ?_⟩
      have hp2_eq : (⟨p.2, by omega⟩ : Fin (m + ps.length + 1)) = (⟨p.2, h2'⟩ : Fin (m + ps.length)).castSucc :=
        Fin.ext rfl
      rw [hp2_eq]
      exact (subdivideEdge_adj_last Gps _ _).2
    have heu' : G'.euRadVec = RadVec.add G.euRadVec
        (sumRadVec (p :: ps) (fun q => if h : q.1 < m ∧ q.2 < m then
          RadVec.add (deltaOfPair (G.deg ⟨q.1, h.1⟩) (G.deg ⟨q.2, h.2⟩)) (euBasis 2 2) else RadVec.zero)) := by
      have hsub := subdivideEdge_euRadVec Gps ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ hadj_ps ih'.2.2.1 ih'.2.1
      rw [← hG'] at hsub
      have hd1 : Gps.deg ⟨p.1, h1'⟩ = G.deg ⟨p.1, h1⟩ := ih'.2.2.2.2.1 ⟨p.1, h1⟩
      have hd2 : Gps.deg ⟨p.2, h2'⟩ = G.deg ⟨p.2, h2⟩ := ih'.2.2.2.2.1 ⟨p.2, h2⟩
      rw [hd1, hd2, ih'.2.2.2.2.2.2.2] at hsub
      have hdel := subdivide_delta_identity (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) hdegp
      have heuq := radVec_eq_add_sub hsub hdel
      have hsum_cons : sumRadVec (p :: ps) (fun q => if h : q.1 < m ∧ q.2 < m then
            RadVec.add (deltaOfPair (G.deg ⟨q.1, h.1⟩) (G.deg ⟨q.2, h.2⟩)) (euBasis 2 2) else RadVec.zero) =
          RadVec.add
            (RadVec.add (deltaOfPair (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩)) (euBasis 2 2))
            (sumRadVec ps (fun q => if h : q.1 < m ∧ q.2 < m then
              RadVec.add (deltaOfPair (G.deg ⟨q.1, h.1⟩) (G.deg ⟨q.2, h.2⟩)) (euBasis 2 2) else RadVec.zero)) := by
        simp [sumRadVec, h1, h2]
      rw [heuq, hsum_cons]
      cases G.euRadVec; cases deltaOfPair (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩); cases euBasis 2 2
      cases sumRadVec ps (fun q => if h : q.1 < m ∧ q.2 < m then
        RadVec.add (deltaOfPair (G.deg ⟨q.1, h.1⟩) (G.deg ⟨q.2, h.2⟩)) (euBasis 2 2) else RadVec.zero)
      apply radVec_ext <;> simp only [RadVec.add] <;> omega
    exact ⟨ht', hch', hiso', hseg', hdeg', hadj', hlast', heu'⟩

theorem subdividePairs_deg2_witness {m : Nat} (G : SimpleGraph m) (hm : 1 ≤ m)
    (ht : G.IsTree) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    ∀ L : List (Nat × Nat), L.Nodup →
    (∀ p ∈ L, p.1 < p.2 ∧ p.2 < m ∧
      (∃ h1 : p.1 < m, ∃ h2 : p.2 < m, G.adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ = true ∧
        ((min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4)))) →
    ∀ q ∈ L, ∃ w : Fin (m + L.length), m ≤ w.val ∧
      (subdividePairs G hm L).deg w = 2 ∧
      (∃ h1 : q.1 < m + L.length, (subdividePairs G hm L).adj w ⟨q.1, h1⟩ = true) ∧
      (∃ h2 : q.2 < m + L.length, (subdividePairs G hm L).adj w ⟨q.2, h2⟩ = true) := by
  intro L
  induction L with
  | nil => intro _ _ q hq; cases hq
  | cons p ps ih =>
    intro hnd hL q hq
    rw [List.nodup_cons] at hnd
    have hps_valid : ∀ r ∈ ps, r.1 < r.2 ∧ r.2 < m ∧
        (∃ h1 : r.1 < m, ∃ h2 : r.2 < m, G.adj ⟨r.1, h1⟩ ⟨r.2, h2⟩ = true ∧ _) :=
      fun r hr => hL r (List.mem_cons_of_mem p hr)
    have hp := hL p List.mem_cons_self
    rcases hp with ⟨hp12, hp2m, h1, h2, hadjp, _⟩
    have h1' : p.1 < m + ps.length := by omega
    have h2' : p.2 < m + ps.length := by omega
    have ih_ps := subdividePairs_props G hm ht hiso hchem ps hnd.2 hps_valid
    have hpnot : ¬ ((((⟨p.1, h1⟩ : Fin m).val, (⟨p.2, h2⟩ : Fin m).val) ∈ ps) ∨
        ((⟨p.2, h2⟩ : Fin m).val, (⟨p.1, h1⟩ : Fin m).val) ∈ ps) := by
      rintro (hmem | hmem)
      · exact hnd.1 hmem
      · have := (hps_valid (p.2, p.1) hmem).1; simp at this; omega
    have hadj_ps : (subdividePairs G hm ps).adj ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ = true := by
      have := ih_ps.2.2.2.2.2.1 ⟨p.1, h1⟩ ⟨p.2, h2⟩ hpnot
      simpa [this] using hadjp
    let Gps := subdividePairs G hm ps
    have hG' : subdividePairs G hm (p :: ps) = subdivideEdge Gps ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ := by
      dsimp only [Gps, subdividePairs]; simp [h1', h2']
    rw [List.mem_cons] at hq
    rcases hq with rfl | hqps
    · refine ⟨Fin.last (m + ps.length), by simp [Fin.last], ?_, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · rw [hG']; exact subdivideEdge_deg_last Gps _ _ hadj_ps
      · have h1_eq : (⟨q.1, by omega⟩ : Fin (m + (q :: ps).length)) = (⟨q.1, h1'⟩ : Fin (m + ps.length)).castSucc :=
          Fin.ext rfl
        rw [hG', show (Fin.last (m + ps.length) : Fin (m + (q :: ps).length)) = Fin.last (m + ps.length) from rfl, h1_eq,
            (subdivideEdge Gps _ _).symm]
        exact (subdivideEdge_adj_last Gps ⟨q.1, h1'⟩ ⟨q.2, h2'⟩).1
      · have h2_eq : (⟨q.2, by omega⟩ : Fin (m + (q :: ps).length)) = (⟨q.2, h2'⟩ : Fin (m + ps.length)).castSucc :=
          Fin.ext rfl
        rw [hG', h2_eq]
        exact (subdivideEdge_adj_last Gps ⟨q.1, h1'⟩ ⟨q.2, h2'⟩).2
    · obtain ⟨w0, hwm, hdeg0, ⟨hq1, hadj1⟩, ⟨hq2, hadj2⟩⟩ := ih hnd.2 hps_valid q hqps
      have hlen_p : (p :: ps).length = ps.length + 1 := rfl
      have hne1 : w0 ≠ ⟨p.1, h1'⟩ := fun heq => by
        have hv : w0.val = p.1 := congrArg Fin.val heq
        omega
      have hne2 : w0 ≠ ⟨p.2, h2'⟩ := fun heq => by
        have hv : w0.val = p.2 := congrArg Fin.val heq
        omega
      refine ⟨w0.castSucc, by simpa [Fin.castSucc] using hwm, ?_, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · rw [hG']; exact (subdivideEdge_deg_castSucc Gps _ _ w0 hadj_ps).trans hdeg0
      · have h1e : (⟨q.1, by omega⟩ : Fin (m + (p :: ps).length)) = (⟨q.1, hq1⟩ : Fin (m + ps.length)).castSucc :=
          Fin.ext rfl
        rw [hG', h1e, subdivideEdge_adj_castSucc Gps _ _ w0 _ (fun h => hne1 h.1) (fun h => hne2 h.1)]
        exact hadj1
      · have h2e : (⟨q.2, by omega⟩ : Fin (m + (p :: ps).length)) = (⟨q.2, hq2⟩ : Fin (m + ps.length)).castSucc :=
          Fin.ext rfl
        rw [hG', h2e, subdivideEdge_adj_castSucc Gps _ _ w0 _ (fun h => hne1 h.1) (fun h => hne2 h.1)]
        exact hadj2

theorem subdividePairs_deg2_nbrs {m : Nat} (G : SimpleGraph m) (hm : 1 ≤ m)
    (ht : G.IsTree) (hiso : G.HasNoIsolated) (hchem : G.IsChemical)
    (hno2 : ∀ u : Fin m, G.deg u ≠ 2) :
    ∀ L : List (Nat × Nat), L.Nodup →
    (∀ p ∈ L, p.1 < p.2 ∧ p.2 < m ∧
      (∃ h1 : p.1 < m, ∃ h2 : p.2 < m, G.adj ⟨p.1, h1⟩ ⟨p.2, h2⟩ = true ∧
        ((min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 1 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 3 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4) ∨
         (min (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4 ∧ max (G.deg ⟨p.1, h1⟩) (G.deg ⟨p.2, h2⟩) = 4)))) →
    ∀ w : Fin (m + L.length), (subdividePairs G hm L).deg w = 2 →
      ∃ p ∈ L, ∀ z : Fin (m + L.length),
        (subdividePairs G hm L).adj w z = true → z.val = p.1 ∨ z.val = p.2 := by
  intro L
  induction L with
  | nil =>
    intro _ _ w hw
    exact False.elim (hno2 w hw)
  | cons p ps ih =>
    intro hnd hL w hw
    rw [List.nodup_cons] at hnd
    have hps_valid : ∀ r ∈ ps, r.1 < r.2 ∧ r.2 < m ∧
        (∃ h1 : r.1 < m, ∃ h2 : r.2 < m, G.adj ⟨r.1, h1⟩ ⟨r.2, h2⟩ = true ∧ _) :=
      fun r hr => hL r (List.mem_cons_of_mem p hr)
    have hp := hL p List.mem_cons_self
    rcases hp with ⟨hp12, hp2m, h1, h2, hadjp, _⟩
    have h1' : p.1 < m + ps.length := by omega
    have h2' : p.2 < m + ps.length := by omega
    have ih_ps := subdividePairs_props G hm ht hiso hchem ps hnd.2 hps_valid
    have hpnot : ¬ ((((⟨p.1, h1⟩ : Fin m).val, (⟨p.2, h2⟩ : Fin m).val) ∈ ps) ∨
        ((⟨p.2, h2⟩ : Fin m).val, (⟨p.1, h1⟩ : Fin m).val) ∈ ps) := by
      rintro (hmem | hmem)
      · exact hnd.1 hmem
      · have := (hps_valid (p.2, p.1) hmem).1; simp at this; omega
    have hadj_ps : (subdividePairs G hm ps).adj ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ = true := by
      have := ih_ps.2.2.2.2.2.1 ⟨p.1, h1⟩ ⟨p.2, h2⟩ hpnot
      simpa [this] using hadjp
    let Gps := subdividePairs G hm ps
    have hG' : subdividePairs G hm (p :: ps) = subdivideEdge Gps ⟨p.1, h1'⟩ ⟨p.2, h2'⟩ := by
      dsimp only [Gps, subdividePairs]; simp [h1', h2']
    by_cases hlast : w.val = m + ps.length
    · have hw_eq : w = Fin.last (m + ps.length) := Fin.ext (by simp [Fin.last, hlast])
      subst hw_eq
      refine ⟨p, List.mem_cons_self, ?_⟩
      intro z hadj
      rw [hG'] at hadj
      by_cases hz_lt : z.val < m + ps.length
      · have hl : ¬ ((Fin.last (m + ps.length)).val < m + ps.length) := by simp [Fin.last]
        simp only [subdivideEdge, hz_lt, hl, ↓reduceDIte, decide_eq_true_eq] at hadj
        exact hadj
      · have hz_eq : z = Fin.last (m + ps.length) := by
          apply Fin.ext; simp only [Fin.last]
          have := z.isLt; simp only [List.length_cons] at this; omega
        subst hz_eq
        rw [(subdivideEdge Gps _ _).loopless] at hadj
        contradiction
    · have hw_lt : w.val < m + ps.length := by
        have := w.isLt; simp only [List.length_cons] at this; omega
      let w0 : Fin (m + ps.length) := ⟨w.val, hw_lt⟩
      have hw_cast : w = w0.castSucc := Fin.ext rfl
      rw [hw_cast, hG', subdivideEdge_deg_castSucc Gps _ _ w0 hadj_ps] at hw
      have hwm : m ≤ w0.val := by
        by_cases hlt : w0.val < m
        · have hd := ih_ps.2.2.2.2.1 ⟨w0.val, hlt⟩
          have hw0_eq : w0 = ⟨w0.val, by omega⟩ := Fin.ext rfl
          rw [hw0_eq, hd] at hw
          exact False.elim (hno2 ⟨w0.val, hlt⟩ hw)
        · omega
      obtain ⟨q, hq_mem, hqnbr⟩ := ih hnd.2 hps_valid w0 hw
      refine ⟨q, List.mem_cons_of_mem p hq_mem, ?_⟩
      intro z hadj
      rw [hw_cast, hG'] at hadj
      by_cases hz_last : z.val = m + ps.length
      · have hz_eq : z = Fin.last (m + ps.length) := Fin.ext (by simp [Fin.last, hz_last])
        subst hz_eq
        have hw0_lt : w0.castSucc.val < m + ps.length := hw_lt
        have hl : ¬ ((Fin.last (m + ps.length)).val < m + ps.length) := by simp [Fin.last]
        simp only [subdivideEdge, hw0_lt, hl, ↓reduceDIte, decide_eq_true_eq] at hadj
        rcases hadj with h | h <;> (change w0.val = _ at h; omega)
      · have hz_lt : z.val < m + ps.length := by
          have := z.isLt; simp only [List.length_cons] at this; omega
        let z0 : Fin (m + ps.length) := ⟨z.val, hz_lt⟩
        have hz_cast : z = z0.castSucc := Fin.ext rfl
        have hne1 : w0 ≠ ⟨p.1, h1'⟩ := fun h => by
          have hv : w0.val = p.1 := congrArg Fin.val h; omega
        have hne2 : w0 ≠ ⟨p.2, h2'⟩ := fun h => by
          have hv : w0.val = p.2 := congrArg Fin.val h; omega
        rw [hz_cast, subdivideEdge_adj_castSucc Gps _ _ w0 z0 (fun h => hne1 h.1) (fun h => hne2 h.1)] at hadj
        exact hqnbr z0 hadj

def subdivideDeg2Chain {m : Nat} (G : SimpleGraph m) (hm : 1 ≤ m) (a b : Nat) :
    (c : Nat) → SimpleGraph (m + c)
  | 0 => G
  | c + 1 =>
    let Gc := subdivideDeg2Chain G hm a b c
    let a' := if c = 0 then a else m + (c - 1)
    if h : a' < m + c ∧ b < m + c then
      subdivideEdge Gc ⟨a', h.1⟩ ⟨b, h.2⟩
    else
      subdivideEdge Gc ⟨0, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩
        ⟨0, Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)⟩

theorem subdivideDeg2Chain_props {m : Nat} (G : SimpleGraph m) (a b : Nat)
    (ha : a < m) (hb : b < m) (hab : G.adj ⟨a, ha⟩ ⟨b, hb⟩ = true)
    (hdeg_a : G.deg ⟨a, ha⟩ = 2)
    (ht : G.IsTree) (hiso : G.HasNoIsolated) (hchem : G.IsChemical) :
    ∀ c : Nat,
    let hm : 1 ≤ m := by omega
    let Gc := subdivideDeg2Chain G hm a b c
    Gc.IsTree ∧ Gc.IsChemical ∧ Gc.HasNoIsolated ∧ Gc.segCount = G.segCount ∧
    Gc.deg ⟨b, by omega⟩ = G.deg ⟨b, hb⟩ ∧
    (∀ hc : 0 < c, Gc.deg ⟨m + (c - 1), by omega⟩ = 2 ∧
      Gc.adj ⟨m + (c - 1), by omega⟩ ⟨b, by omega⟩ = true) ∧
    Gc.euRadVec = RadVec.add G.euRadVec (RadVec.smul (c : Int) (euBasis 2 2)) := by
  intro c
  have hm : 1 ≤ m := by omega
  induction c with
  | zero =>
    refine ⟨ht, hchem, hiso, rfl, rfl, fun h => False.elim (by omega), ?_⟩
    simp [subdivideDeg2Chain, RadVec.smul, RadVec.add]
  | succ c ih =>
    let a' := if c = 0 then a else m + (c - 1)
    have ha'_lt : a' < m + c := by by_cases hc : c = 0 <;> simp [a', hc] <;> omega
    have hb_lt : b < m + c := by omega
    have hG' : subdivideDeg2Chain G hm a b (c + 1) =
        subdivideEdge (subdivideDeg2Chain G hm a b c) ⟨a', ha'_lt⟩ ⟨b, hb_lt⟩ := by
      dsimp only [subdivideDeg2Chain]
      have hcond : a' < m + c ∧ b < m + c := ⟨ha'_lt, hb_lt⟩
      simp [a', hcond]
    have hadj_c : (subdivideDeg2Chain G hm a b c).adj ⟨a', ha'_lt⟩ ⟨b, hb_lt⟩ = true := by
      by_cases hc : c = 0
      · subst hc; change G.adj ⟨a, _⟩ ⟨b, _⟩ = true; simpa using hab
      · have hcpos : 0 < c := by omega
        have ha'_eq : (⟨a', ha'_lt⟩ : Fin (m + c)) = ⟨m + (c - 1), by omega⟩ := Fin.ext (by simp [a', hc])
        have hb_eq : (⟨b, hb_lt⟩ : Fin (m + c)) = ⟨b, by omega⟩ := Fin.ext rfl
        rw [ha'_eq, hb_eq]
        exact (ih.2.2.2.2.2.1 hcpos).2
    have hdeg_a' : (subdivideDeg2Chain G hm a b c).deg ⟨a', ha'_lt⟩ = 2 := by
      by_cases hc : c = 0
      · subst hc; change G.deg ⟨a, _⟩ = 2; simpa using hdeg_a
      · have hcpos : 0 < c := by omega
        have ha'_eq : (⟨a', ha'_lt⟩ : Fin (m + c)) = ⟨m + (c - 1), by omega⟩ := Fin.ext (by simp [a', hc])
        rw [ha'_eq]
        exact (ih.2.2.2.2.2.1 hcpos).1
    have ht' : (subdivideDeg2Chain G hm a b (c + 1)).IsTree := by
      rw [hG']; exact subdivideEdge_isTree _ _ _ hadj_c ih.1
    have hprops := subdivideEdge_isChemical_and_seg (subdivideDeg2Chain G hm a b c)
      ⟨a', ha'_lt⟩ ⟨b, hb_lt⟩ hadj_c ih.2.2.1 ih.2.1
    have hch' : (subdivideDeg2Chain G hm a b (c + 1)).IsChemical := by rw [hG']; exact hprops.1
    have hiso' : (subdivideDeg2Chain G hm a b (c + 1)).HasNoIsolated := by rw [hG']; exact hprops.2.1
    have hseg' : (subdivideDeg2Chain G hm a b (c + 1)).segCount = G.segCount := by
      rw [hG', hprops.2.2.1, ih.2.2.2.1]
    have hdegb' : (subdivideDeg2Chain G hm a b (c + 1)).deg ⟨b, by omega⟩ = G.deg ⟨b, hb⟩ := by
      have hbe : (⟨b, by omega⟩ : Fin (m + (c + 1))) = (⟨b, hb_lt⟩ : Fin (m + c)).castSucc := Fin.ext rfl
      rw [hG', hbe, subdivideEdge_deg_castSucc _ _ _ _ hadj_c, ih.2.2.2.2.1]
    have hlast' : ∀ hc : 0 < c + 1,
        (subdivideDeg2Chain G hm a b (c + 1)).deg ⟨m + ((c + 1) - 1), by omega⟩ = 2 ∧
        (subdivideDeg2Chain G hm a b (c + 1)).adj ⟨m + ((c + 1) - 1), by omega⟩ ⟨b, by omega⟩ = true := by
      intro _
      have hl_eq : (⟨m + ((c + 1) - 1), by omega⟩ : Fin (m + (c + 1))) = Fin.last (m + c) :=
        Fin.ext (by simp [Fin.last])
      have hb_eq : (⟨b, by omega⟩ : Fin (m + (c + 1))) = (⟨b, hb_lt⟩ : Fin (m + c)).castSucc :=
        Fin.ext rfl
      rw [hG', hl_eq, hb_eq]
      exact ⟨subdivideEdge_deg_last _ _ _ hadj_c, (subdivideEdge_adj_last _ _ _).2⟩
    have heu' : (subdivideDeg2Chain G hm a b (c + 1)).euRadVec =
        RadVec.add G.euRadVec (RadVec.smul ((c + 1 : Nat) : Int) (euBasis 2 2)) := by
      have hsub := subdivideEdge_euRadVec (subdivideDeg2Chain G hm a b c) ⟨a', ha'_lt⟩ ⟨b, hb_lt⟩
        hadj_c ih.2.2.1 ih.2.1
      rw [← hG', hdeg_a', ih.2.2.2.2.2.2] at hsub
      have heq_cancel : RadVec.add (RadVec.add G.euRadVec (RadVec.smul (c : Int) (euBasis 2 2)))
            (RadVec.add (euBasis 2 2) (euBasis 2 ((subdivideDeg2Chain G hm a b c).deg ⟨b, hb_lt⟩))) =
          RadVec.add (RadVec.add G.euRadVec (RadVec.smul ((c + 1 : Nat) : Int) (euBasis 2 2)))
            (euBasis 2 ((subdivideDeg2Chain G hm a b c).deg ⟨b, hb_lt⟩)) := by
        rw [euBasis_22]
        apply radVec_ext <;> simp only [RadVec.add, RadVec.smul] <;> omega
      rw [heq_cancel] at hsub
      have hcancel : ∀ x y z : RadVec, RadVec.add x z = RadVec.add y z → x = y := by
        intro x y z h; cases x; cases y; cases z; simp [RadVec.add] at h ⊢; omega
      exact hcancel _ _ _ hsub
    exact ⟨ht', hch', hiso', hseg', hdegb', hlast', heu'⟩

/-! ### Branching Skeleton Specifications (`BranchSpec`) and Full Extremal Realization -/

structure BranchSpec where
  b : Nat
  hb_pos : 1 ≤ b
  bParent : Fin b → Nat
  hp_lt : ∀ i : Fin b, 0 < i.val → bParent i < i.val
  targetDeg : Fin b → Nat
  htd_range : ∀ i : Fin b, targetDeg i = 3 ∨ targetDeg i = 4
  hbDeg_le : ∀ i : Fin b, (parentGraph b bParent).deg i ≤ targetDeg i

private theorem sumList_finRange_add (a b : Nat) (f : Fin (a + b) → Nat) :
    sumList (List.finRange (a + b)) f =
    sumList (List.finRange a) (fun i => f ⟨i.val, by omega⟩) +
    sumList (List.finRange b) (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    have hf : (fun i : Fin a => f ⟨i.val, by omega⟩) = f := by
      funext i; rfl
    change sumList (List.finRange a) f = sumList (List.finRange a) (fun i => f ⟨i.val, by omega⟩) + 0
    rw [hf, Nat.add_zero]
  | succ b ih =>
    change sumList (List.finRange ((a + b) + 1)) (fun x => f ⟨x.val, x.isLt⟩) = _
    rw [sumList_finRange_succ_last (a + b)]
    rw [ih (fun x => f ⟨x.castSucc.val, by omega⟩)]
    rw [sumList_finRange_succ_last b]
    have hleft : (fun i : Fin a => f ⟨(⟨i.val, by omega⟩ : Fin (a + b)).castSucc.val, by omega⟩) =
        (fun i : Fin a => f ⟨i.val, by omega⟩) := rfl
    have hmid : (fun j : Fin b => f ⟨(⟨a + j.val, by omega⟩ : Fin (a + b)).castSucc.val, by omega⟩) =
        (fun j : Fin b => f ⟨a + j.castSucc.val, by omega⟩) := rfl
    have hlast : f ⟨(Fin.last (a + b)).val, (Fin.last (a + b)).isLt⟩ =
        f ⟨a + (Fin.last b).val, by simp [Fin.last]⟩ := by
      apply congrArg f; ext; simp [Fin.last]
    rw [hleft, hmid, hlast]
    omega

private theorem countP_finRange_add (a b : Nat) (p : Fin (a + b) → Bool) :
    (List.finRange (a + b)).countP p =
    (List.finRange a).countP (fun i => p ⟨i.val, by omega⟩) +
    (List.finRange b).countP (fun j => p ⟨a + j.val, by omega⟩) := by
  simp only [countP_eq_sumList]
  exact sumList_finRange_add a b (fun x => if p x then 1 else 0)

private theorem countP_false {α : Type} (l : List α) : l.countP (fun _ => false) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

private theorem getD_mem_of_lt (l : List Nat) (k d : Nat) (hk : k < l.length) :
    l.getD k d ∈ l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => exact List.mem_cons_self
    | succ k' =>
      simp only [List.getD, List.getElem?_cons_succ]
      exact List.mem_cons_of_mem x (ih k' (by simp [List.length_cons] at hk; omega))

private theorem countP_finRange_getD (l : List Nat) (p : Nat → Bool) :
    (List.finRange l.length).countP (fun idx => p (l.getD idx.val 0)) = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.finRange_succ, List.countP_cons, List.countP_cons]
    have h0 : (xs.cons x).getD (0 : Fin (xs.length + 1)).val 0 = x := rfl
    have hmap : (List.map Fin.succ (List.finRange xs.length)).countP (fun idx => p ((xs.cons x).getD idx.val 0)) =
        (List.finRange xs.length).countP (fun idx => p (xs.getD idx.val 0)) := by
      clear ih
      induction (List.finRange xs.length) with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, List.countP_cons]
        have hy : (xs.cons x).getD y.succ.val 0 = xs.getD y.val 0 := rfl
        rw [hy, ihy]
    rw [h0, hmap, ih]

private theorem countP_flatMap {α β : Type} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).countP p = sumList l (fun x => (g x).countP p) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.countP_append, sumList, ih]

private theorem countP_replicate (c a : Nat) (p : Nat → Bool) :
    (List.replicate c a).countP p = if p a then c else 0 := by
  induction c with
  | zero => simp [List.replicate]
  | succ c ih =>
    simp only [List.replicate, List.countP_cons, ih]
    cases p a <;> simp <;> omega

private theorem length_flatMap {α β : Type} (l : List α) (g : α → List β) :
    (l.flatMap g).length = sumList l (fun x => (g x).length) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, sumList, ih]

private theorem sumList_finRange_single (b : Nat) (u : Fin b) (f : Fin b → Nat) :
    sumList (List.finRange b) (fun i => if i.val = u.val then f i else 0) = f u := by
  have h1 : ∀ l : List (Fin b), l.Nodup →
      (u ∈ l → sumList l (fun i => if i.val = u.val then f i else 0) = f u) ∧
      (u ∉ l → sumList l (fun i => if i.val = u.val then f i else 0) = 0) := by
    intro l hnd
    induction l with
    | nil => simp [sumList]
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      simp only [sumList, List.mem_cons]
      by_cases hxu : x = u
      · subst hxu
        simp [ih'.2 hnd.1]
      · have hne : x.val ≠ u.val := fun h => hxu (Fin.ext h)
        simp only [hne, ↓reduceIte, Nat.zero_add]
        constructor
        · intro hm
          rcases hm with rfl | hm
          · exact False.elim (hxu rfl)
          · exact ih'.1 hm
        · intro hnm
          exact ih'.2 (fun h => hnm (Or.inr h))
  exact (h1 (List.finRange b) (List.nodup_finRange b)).1 (List.mem_finRange u)

def BranchSpec.deficit (S : BranchSpec) (i : Fin S.b) : Nat :=
  S.targetDeg i - (parentGraph S.b S.bParent).deg i

def BranchSpec.leafTargets (S : BranchSpec) : List Nat :=
  (List.finRange S.b).flatMap (fun i => List.replicate (S.deficit i) i.val)

theorem BranchSpec.leafTargets_mem_lt (S : BranchSpec) {x : Nat} (hx : x ∈ S.leafTargets) :
    x < S.b := by
  unfold leafTargets at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨i, _, hi⟩
  have hxeq := List.eq_of_mem_replicate hi
  rw [hxeq]
  exact i.isLt

theorem BranchSpec.leafTargets_countP (S : BranchSpec) (u : Fin S.b) :
    S.leafTargets.countP (fun x => decide (x = u.val)) = S.deficit u := by
  unfold leafTargets
  rw [countP_flatMap]
  have hfn : (fun i : Fin S.b => (List.replicate (S.deficit i) i.val).countP (fun x => decide (x = u.val))) =
      (fun i : Fin S.b => if i.val = u.val then S.deficit i else 0) := by
    funext i
    rw [countP_replicate]
    by_cases heq : i.val = u.val <;> simp [heq]
  rw [hfn, sumList_finRange_single S.b u S.deficit]

def BranchSpec.n3 (S : BranchSpec) : Nat :=
  (List.finRange S.b).countP (fun i => decide (S.targetDeg i = 3))

def BranchSpec.n4 (S : BranchSpec) : Nat :=
  (List.finRange S.b).countP (fun i => decide (S.targetDeg i = 4))

def BranchSpec.nTotal (S : BranchSpec) : Nat :=
  S.b + S.leafTargets.length

theorem BranchSpec.nTotal_eq (S : BranchSpec) :
    S.nTotal = 2 + 2 * S.n3 + 3 * S.n4 := by
  unfold nTotal leafTargets
  rw [length_flatMap]
  have hlen_rep : (fun i : Fin S.b => (List.replicate (S.deficit i) i.val).length) = S.deficit := by
    funext i; exact List.length_replicate
  rw [hlen_rep]
  have hsum_deg : sumList (List.finRange S.b) (parentGraph S.b S.bParent).deg = 2 * (S.b - 1) := by
    have ht := parentGraph_isTree S.hb_pos S.bParent S.hp_lt
    have h2e := (parentGraph S.b S.bParent).two_mul_edgeCount_eq_sum_deg
    have ht2 := ht.2
    omega
  have hsum_td : sumList (List.finRange S.b) S.targetDeg = 3 * S.n3 + 4 * S.n4 := by
    unfold n3 n4
    rw [← sumList_const_mul, ← sumList_const_mul, ← sumList_add]
    congr 1; funext i
    rcases S.htd_range i with h | h <;> simp [h]
  have hb_eq : S.n3 + S.n4 = S.b := by
    unfold n3 n4
    simp only [countP_eq_sumList]
    rw [← sumList_add]
    have h1 : (fun i : Fin S.b => (if decide (S.targetDeg i = 3) then 1 else 0) +
        (if decide (S.targetDeg i = 4) then 1 else 0)) = (fun _ => 1) := by
      funext i; rcases S.htd_range i with h | h <;> simp [h]
    have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
      intro α l; induction l with | nil => rfl | cons _ _ ih => simp [sumList, ih]; omega
    rw [h1, hlen, List.length_finRange]
  have hdef : sumList (List.finRange S.b) S.deficit +
      sumList (List.finRange S.b) (parentGraph S.b S.bParent).deg =
      sumList (List.finRange S.b) S.targetDeg := by
    rw [← sumList_add]
    congr 1; funext i
    unfold deficit
    have hle := S.hbDeg_le i
    omega
  have hb1 := S.hb_pos
  omega

theorem BranchSpec.n3_add_n4 (S : BranchSpec) : S.n3 + S.n4 = S.b := by
  unfold n3 n4
  simp only [countP_eq_sumList]
  rw [← sumList_add]
  have h1 : (fun i : Fin S.b => (if decide (S.targetDeg i = 3) then 1 else 0) +
      (if decide (S.targetDeg i = 4) then 1 else 0)) = (fun _ => 1) := by
    funext i; rcases S.htd_range i with h | h <;> simp [h]
  have hlen : ∀ {α : Type} (l : List α), sumList l (fun _ => 1) = l.length := by
    intro α l; induction l with | nil => rfl | cons _ _ ih => simp [sumList, ih]; omega
  rw [h1, hlen, List.length_finRange]

private theorem countP_finRange_nTotal (S : BranchSpec) (p : Fin S.nTotal → Bool) :
    (List.finRange S.nTotal).countP p =
    (List.finRange S.b).countP (fun i => p ⟨i.val, by unfold BranchSpec.nTotal; omega⟩) +
    (List.finRange S.leafTargets.length).countP (fun idx => p ⟨S.b + idx.val, by unfold BranchSpec.nTotal; omega⟩) :=
  countP_finRange_add S.b S.leafTargets.length p

def BranchSpec.parent (S : BranchSpec) (j : Fin S.nTotal) : Nat :=
  if h : j.val < S.b then S.bParent ⟨j.val, h⟩
  else S.leafTargets.getD (j.val - S.b) 0

theorem BranchSpec.parent_lt (S : BranchSpec) :
    ∀ j : Fin S.nTotal, 0 < j.val → S.parent j < j.val := by
  intro j hj
  unfold parent
  by_cases h : j.val < S.b
  · simp only [h, ↓reduceDIte]
    exact S.hp_lt ⟨j.val, h⟩ hj
  · simp only [h, ↓reduceDIte]
    have hlt_len : j.val - S.b < S.leafTargets.length := by
      have hjlt := j.isLt
      unfold nTotal at hjlt
      omega
    have hmem := getD_mem_of_lt S.leafTargets (j.val - S.b) 0 hlt_len
    have hlt_b := S.leafTargets_mem_lt hmem
    omega

def BranchSpec.skelGraph (S : BranchSpec) : SimpleGraph S.nTotal :=
  parentGraph S.nTotal S.parent

theorem BranchSpec.skelGraph_deg_internal (S : BranchSpec) (u : Fin S.b) :
    S.skelGraph.deg ⟨u.val, by unfold nTotal; omega⟩ = S.targetDeg u := by
  unfold skelGraph
  rw [parentGraph_deg S.parent S.parent_lt]
  have hu_lt : u.val < S.b := u.isLt
  have hb_deg := parentGraph_deg S.bParent S.hp_lt u
  rw [countP_finRange_nTotal S]
  have h1 : (List.finRange S.b).countP (fun i =>
      decide (0 < (⟨i.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val ∧
        S.parent ⟨i.val, by unfold nTotal; omega⟩ = u.val)) =
      (List.finRange S.b).countP (fun i => decide (0 < i.val ∧ S.bParent i = u.val)) := by
    congr 1; funext i
    have hi : i.val < S.b := i.isLt
    simp only [parent, hi, ↓reduceDIte]
  have h2 : (List.finRange S.leafTargets.length).countP (fun idx =>
      decide (0 < (⟨S.b + idx.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val ∧
        S.parent ⟨S.b + idx.val, by unfold nTotal; omega⟩ = u.val)) =
      S.deficit u := by
    have hfn : (fun idx : Fin S.leafTargets.length =>
          decide (0 < (⟨S.b + idx.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val ∧
            S.parent ⟨S.b + idx.val, by unfold nTotal; omega⟩ = u.val)) =
        (fun idx : Fin S.leafTargets.length => decide (S.leafTargets.getD idx.val 0 = u.val)) := by
      funext idx
      have hb1 := S.hb_pos
      have hge : ¬ (S.b + idx.val < S.b) := by omega
      simp only [parent, hge, ↓reduceDIte]
      have hpos : 0 < S.b + idx.val := by omega
      have hsub : S.b + idx.val - S.b = idx.val := by omega
      simp [hpos, hsub]
    rw [hfn, countP_finRange_getD S.leafTargets (fun x => decide (x = u.val)), S.leafTargets_countP u]
  change (if 0 < u.val then 1 else 0) + _ = S.targetDeg u
  rw [h1, h2]
  have hle := S.hbDeg_le u
  unfold deficit at *
  omega

theorem BranchSpec.skelGraph_deg_leaf (S : BranchSpec) (idx : Fin S.leafTargets.length) :
    S.skelGraph.deg ⟨S.b + idx.val, by unfold nTotal; omega⟩ = 1 := by
  unfold skelGraph
  rw [parentGraph_deg S.parent S.parent_lt]
  have hb1 := S.hb_pos
  have hpos : 0 < S.b + idx.val := by omega
  have h0 : (List.finRange S.nTotal).countP
      (fun j => decide (0 < j.val ∧ S.parent j = S.b + idx.val)) = 0 := by
    have hfalse : (fun j : Fin S.nTotal => decide (0 < j.val ∧ S.parent j = S.b + idx.val)) =
        (fun _ => false) := by
      funext j
      have hne : ¬ (0 < j.val ∧ S.parent j = S.b + idx.val) := by
        intro hc
        unfold parent at hc
        by_cases hj : j.val < S.b
        · simp only [hj, ↓reduceDIte] at hc
          have := S.hp_lt ⟨j.val, hj⟩ hc.1
          omega
        · simp only [hj, ↓reduceDIte] at hc
          have hjlt := j.isLt
          unfold nTotal at hjlt
          have hmem := getD_mem_of_lt S.leafTargets (j.val - S.b) 0 (by omega)
          have hlt := S.leafTargets_mem_lt hmem
          omega
      simp [hne]
    rw [hfalse, countP_false]
  change (if 0 < S.b + idx.val then 1 else 0) + _ = 1
  rw [h0]
  simp [hpos]

def BranchSpec.e33 (S : BranchSpec) : Nat :=
  (List.finRange S.b).countP (fun i =>
    if h : 0 < i.val then
      let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
      decide (min (S.targetDeg p) (S.targetDeg i) = 3 ∧ max (S.targetDeg p) (S.targetDeg i) = 3)
    else false)

def BranchSpec.e34 (S : BranchSpec) : Nat :=
  (List.finRange S.b).countP (fun i =>
    if h : 0 < i.val then
      let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
      decide (min (S.targetDeg p) (S.targetDeg i) = 3 ∧ max (S.targetDeg p) (S.targetDeg i) = 4)
    else false)

def BranchSpec.e44 (S : BranchSpec) : Nat :=
  (List.finRange S.b).countP (fun i =>
    if h : 0 < i.val then
      let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
      decide (min (S.targetDeg p) (S.targetDeg i) = 4 ∧ max (S.targetDeg p) (S.targetDeg i) = 4)
    else false)

theorem BranchSpec.skelGraph_props (S : BranchSpec) :
    S.skelGraph.IsTree ∧ S.skelGraph.IsChemical ∧ S.skelGraph.HasNoIsolated ∧
    S.skelGraph.degCount 2 = 0 ∧
    S.skelGraph.degCount 3 = S.n3 ∧
    S.skelGraph.degCount 4 = S.n4 ∧
    S.skelGraph.segCount = 1 + 2 * S.n3 + 3 * S.n4 ∧
    S.skelGraph.edgeTypeCount 3 3 = S.e33 ∧
    S.skelGraph.edgeTypeCount 3 4 = S.e34 ∧
    S.skelGraph.edgeTypeCount 4 4 = S.e44 ∧
    S.skelGraph.euRadVec = baseBranchVec S.n3 S.n4 S.e33 S.e34 S.e44 0 := by
  have ht : S.skelGraph.IsTree := parentGraph_isTree (by unfold nTotal; have := S.hb_pos; omega) S.parent S.parent_lt
  have hdeg_all : ∀ j : Fin S.nTotal,
      (if h : j.val < S.b then S.skelGraph.deg j = S.targetDeg ⟨j.val, h⟩ else S.skelGraph.deg j = 1) := by
    intro j
    by_cases hj : j.val < S.b
    · simp only [hj, ↓reduceDIte]
      exact S.skelGraph_deg_internal ⟨j.val, hj⟩
    · simp only [hj, ↓reduceDIte]
      have hjlt := j.isLt
      unfold nTotal at hjlt
      have heq : (⟨S.b + (j.val - S.b), by unfold nTotal; omega⟩ : Fin S.nTotal) = j :=
        Fin.ext (by simp; omega)
      have hl := S.skelGraph_deg_leaf ⟨j.val - S.b, by omega⟩
      rwa [heq] at hl
  have hchem : S.skelGraph.IsChemical := by
    intro j
    have hd := hdeg_all j
    by_cases hj : j.val < S.b
    · simp only [hj, ↓reduceDIte] at hd
      rw [hd]; rcases S.htd_range ⟨j.val, hj⟩ with h3 | h4 <;> omega
    · simp only [hj, ↓reduceDIte] at hd; omega
  have hiso : S.skelGraph.HasNoIsolated := by
    intro j
    have hd := hdeg_all j
    by_cases hj : j.val < S.b
    · simp only [hj, ↓reduceDIte] at hd
      rw [hd]; rcases S.htd_range ⟨j.val, hj⟩ with h3 | h4 <;> omega
    · simp only [hj, ↓reduceDIte] at hd; omega
  have hdc2 : S.skelGraph.degCount 2 = 0 := by
    unfold degCount
    change (List.finRange S.nTotal).countP (fun j => decide (S.skelGraph.deg j = 2)) = 0
    have h0 : (fun j : Fin S.nTotal => decide (S.skelGraph.deg j = 2)) = (fun _ => false) := by
      funext j
      have hd := hdeg_all j
      by_cases hj : j.val < S.b
      · simp only [hj, ↓reduceDIte] at hd
        rw [hd]; rcases S.htd_range ⟨j.val, hj⟩ with h | h <;> simp [h]
      · simp only [hj, ↓reduceDIte] at hd; simp [hd]
    rw [h0, countP_false]
  have hdc_b : ∀ d : Nat, d = 3 ∨ d = 4 →
      S.skelGraph.degCount d = (List.finRange S.b).countP (fun i => decide (S.targetDeg i = d)) := by
    intro d hd_34
    unfold degCount
    rw [countP_finRange_nTotal S]
    have ha : (List.finRange S.b).countP (fun i => decide (S.skelGraph.deg ⟨i.val, by unfold nTotal; omega⟩ = d)) =
        (List.finRange S.b).countP (fun i => decide (S.targetDeg i = d)) := by
      congr 1; funext i; rw [S.skelGraph_deg_internal i]
    have hb : (List.finRange S.leafTargets.length).countP (fun idx =>
        decide (S.skelGraph.deg ⟨S.b + idx.val, by unfold nTotal; omega⟩ = d)) = 0 := by
      have h0 : (fun idx : Fin S.leafTargets.length =>
          decide (S.skelGraph.deg ⟨S.b + idx.val, by unfold nTotal; omega⟩ = d)) = (fun _ => false) := by
        funext idx; rw [S.skelGraph_deg_leaf idx]; rcases hd_34 with rfl | rfl <;> decide
      rw [h0, countP_false]
    rw [ha, hb, Nat.add_zero]
  have hdc3 : S.skelGraph.degCount 3 = S.n3 := hdc_b 3 (Or.inl rfl)
  have hdc4 : S.skelGraph.degCount 4 = S.n4 := hdc_b 4 (Or.inr rfl)
  have hn34_b : S.n3 + S.n4 = S.b := S.n3_add_n4
  have hn_ge3 : 3 ≤ S.nTotal := by
    rw [S.nTotal_eq]; have := S.hb_pos; omega
  have hdegs := isTree_deg_and_seg_eqs S.skelGraph (by omega) ht hchem
  have hseg : S.skelGraph.segCount = 1 + 2 * S.n3 + 3 * S.n4 := by
    rw [hdegs.2.1, hdc3, hdc4]
  have het_helper : ∀ (a b : Nat), 3 ≤ a → a ≤ b → b ≤ 4 →
      S.skelGraph.edgeTypeCount a b = (List.finRange S.b).countP (fun i =>
        if h : 0 < i.val then
          let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
          decide (min (S.targetDeg p) (S.targetDeg i) = a ∧ max (S.targetDeg p) (S.targetDeg i) = b)
        else false) := by
    intro a b ha3 hab hb4
    unfold edgeTypeCount skelGraph
    let P : Fin S.nTotal → Fin S.nTotal → Bool := fun u v =>
      decide (min ((parentGraph S.nTotal S.parent).deg u) ((parentGraph S.nTotal S.parent).deg v) = min a b ∧
        max ((parentGraph S.nTotal S.parent).deg u) ((parentGraph S.nTotal S.parent).deg v) = max a b)
    have hPsymm : ∀ u v, P u v = P v u := by
      intro u v; simp [P, Nat.min_comm, Nat.max_comm]
    change (parentGraph S.nTotal S.parent).edgePairs.countP (fun p => P p.1 p.2) = _
    rw [parentGraph_edgeType_countP S.parent S.parent_lt P hPsymm]
    rw [countP_finRange_nTotal S]
    have hleft : (List.finRange S.b).countP (fun i =>
        if h : 0 < (⟨i.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val then
          P ⟨S.parent ⟨i.val, by unfold nTotal; omega⟩, by have := S.parent_lt _ h; omega⟩
            ⟨i.val, by unfold nTotal; omega⟩
        else false) =
        (List.finRange S.b).countP (fun i =>
          if h : 0 < i.val then
            let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
            decide (min (S.targetDeg p) (S.targetDeg i) = a ∧ max (S.targetDeg p) (S.targetDeg i) = b)
          else false) := by
      congr 1; funext i
      by_cases hi0 : 0 < i.val
      · have hi_b : i.val < S.b := i.isLt
        have hp_lt := S.hp_lt i hi0
        have hp_eq : S.parent ⟨i.val, by unfold nTotal; omega⟩ = S.bParent i := by
          simp [parent, hi_b]
        have hdp : S.skelGraph.deg ⟨S.parent ⟨i.val, by unfold nTotal; omega⟩,
              by have := S.parent_lt ⟨i.val, by unfold nTotal; omega⟩ hi0; omega⟩ =
            S.targetDeg ⟨S.bParent i, by omega⟩ := by
          have heq : (⟨S.parent ⟨i.val, by unfold nTotal; omega⟩,
                by have := S.parent_lt ⟨i.val, by unfold nTotal; omega⟩ hi0; omega⟩ : Fin S.nTotal) =
              ⟨(⟨S.bParent i, by omega⟩ : Fin S.b).val, by unfold nTotal; omega⟩ := Fin.ext hp_eq
          change S.skelGraph.deg _ = _
          rw [heq, S.skelGraph_deg_internal]
        have hdi : S.skelGraph.deg ⟨i.val, by unfold nTotal; omega⟩ = S.targetDeg i := S.skelGraph_deg_internal i
        have hmin : min a b = a := Nat.min_eq_left hab
        have hmax : max a b = b := Nat.max_eq_right hab
        simp only [hi0, ↓reduceDIte]
        change decide (min (S.skelGraph.deg _) (S.skelGraph.deg _) = min a b ∧
            max (S.skelGraph.deg _) (S.skelGraph.deg _) = max a b) = _
        rw [hdp, hdi, hmin, hmax]
      · simp only [hi0, ↓reduceDIte]
    have hright : (List.finRange S.leafTargets.length).countP (fun idx =>
        if h : 0 < (⟨S.b + idx.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val then
          P ⟨S.parent ⟨S.b + idx.val, by unfold nTotal; omega⟩, by have := S.parent_lt _ h; omega⟩
            ⟨S.b + idx.val, by unfold nTotal; omega⟩
        else false) = 0 := by
      have h0 : (fun idx : Fin S.leafTargets.length =>
          if h : 0 < (⟨S.b + idx.val, by unfold nTotal; omega⟩ : Fin S.nTotal).val then
            P ⟨S.parent ⟨S.b + idx.val, by unfold nTotal; omega⟩, by have := S.parent_lt _ h; omega⟩
              ⟨S.b + idx.val, by unfold nTotal; omega⟩
          else false) = (fun _ => false) := by
        funext idx
        have hb1 := S.hb_pos
        have hpos : 0 < S.b + idx.val := by omega
        simp only [hpos, ↓reduceDIte]
        have hdl : S.skelGraph.deg ⟨S.b + idx.val, by unfold nTotal; omega⟩ = 1 := S.skelGraph_deg_leaf idx
        change decide (min _ (S.skelGraph.deg _) = min a b ∧ max _ (S.skelGraph.deg _) = max a b) = false
        rw [hdl, decide_eq_false_iff_not]
        intro hcontra
        have hle1 : min (S.skelGraph.deg ⟨S.parent ⟨S.b + idx.val, by unfold nTotal; omega⟩, by
          have := S.parent_lt ⟨S.b + idx.val, by unfold nTotal; omega⟩ hpos; omega⟩) 1 ≤ 1 := Nat.min_le_right _ _
        have hmin_eq : min a b = a := Nat.min_eq_left hab
        omega
      rw [h0, countP_false]
    rw [hleft, hright, Nat.add_zero]
  have he33 : S.skelGraph.edgeTypeCount 3 3 = S.e33 := by
    rw [het_helper 3 3 (by omega) (by omega) (by omega)]
    rfl
  have he34 : S.skelGraph.edgeTypeCount 3 4 = S.e34 := by
    rw [het_helper 3 4 (by omega) (by omega) (by omega)]
    rfl
  have he44 : S.skelGraph.edgeTypeCount 4 4 = S.e44 := by
    rw [het_helper 4 4 (by omega) (by omega) (by omega)]
    rfl
  have he11 : S.skelGraph.edgeTypeCount 1 1 = 0 :=
    isTree_no_deg1_deg1_when_n_ge3 S.skelGraph hn_ge3 ht
  have he12 : S.skelGraph.edgeTypeCount 1 2 = 0 := by
    have := S.skelGraph.deg2_type_eq hiso hchem; omega
  have he22 : S.skelGraph.edgeTypeCount 2 2 = 0 := by
    have := S.skelGraph.deg2_type_eq hiso hchem; omega
  have he23 : S.skelGraph.edgeTypeCount 2 3 = 0 := by
    have := S.skelGraph.deg2_type_eq hiso hchem; omega
  have he24 : S.skelGraph.edgeTypeCount 2 4 = 0 := by
    have := S.skelGraph.deg2_type_eq hiso hchem; omega
  have he13 : S.skelGraph.edgeTypeCount 1 3 = 3 * S.n3 - 2 * S.e33 - S.e34 := by
    have := S.skelGraph.deg3_type_eq hiso hchem; omega
  have he14 : S.skelGraph.edgeTypeCount 1 4 = 4 * S.n4 - 2 * S.e44 - S.e34 := by
    have := S.skelGraph.deg4_type_eq hiso hchem; omega
  have heu : S.skelGraph.euRadVec = baseBranchVec S.n3 S.n4 S.e33 S.e34 S.e44 0 := by
    rw [S.skelGraph.euRadVec_eq_counts hiso hchem]
    rw [he11, he12, he13, he14, he22, he23, he24, he33, he34, he44]
    unfold baseBranchVec
    rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
        euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
    unfold RadVec.add RadVec.smul
    apply radVec_ext <;> simp only <;> omega
  exact ⟨ht, hchem, hiso, hdc2, hdc3, hdc4, hseg, he33, he34, he44, heu⟩

def BranchSpec.branchEdgesWith (S : BranchSpec) (a b : Nat) : List (Nat × Nat) :=
  ((List.finRange S.b).filter (fun i =>
    if h : 0 < i.val then
      let p : Fin S.b := ⟨S.bParent i, by have := S.hp_lt i h; omega⟩
      decide (min (S.targetDeg p) (S.targetDeg i) = a ∧ max (S.targetDeg p) (S.targetDeg i) = b)
    else false)).map (fun i => (S.bParent i, i.val))

private theorem filter_length_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih]

private theorem mem_map_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → β) {y : β} :
    y ∈ (l.filter p).map f ↔ ∃ x ∈ l, p x = true ∧ f x = y := by
  simp only [List.mem_map, List.mem_filter, and_assoc]

private theorem nodup_filter {α : Type} (l : List α) (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem nodup_map_of_inj_on {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self heq
    subst hxy
    exact hnd.1 hy

private theorem nodup_append_disjoint {α : Type} (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x, x ∈ l1 → x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons y ys ih =>
    rw [List.nodup_cons] at h1
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem y hx))⟩
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with hy | hy
    · exact h1.1 hy
    · exact hdisj y List.mem_cons_self hy

private theorem take_nodup {α : Type} (l : List α) (n : Nat) (h : l.Nodup) : (l.take n).Nodup := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [List.nodup_cons] at h
      simp only [List.take, List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_of_mem_take hmem), ih k h.2⟩

private theorem length_take_of_le {α : Type} (l : List α) (n : Nat) (h : n ≤ l.length) :
    (l.take n).length = n := by
  rw [List.length_take]
  omega

private theorem sumRadVec_const {α : Type} (l : List α) (v : RadVec) :
    sumRadVec l (fun _ => v) = RadVec.smul (l.length : Int) v := by
  induction l with
  | nil => simp [sumRadVec, RadVec.smul, RadVec.zero]
  | cons x xs ih =>
    simp only [sumRadVec, ih, List.length_cons]
    cases v
    simp only [RadVec.add, RadVec.smul]
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast]
    congr 1 <;> rw [Int.add_mul, Int.one_mul, Int.add_comm]

private theorem sumRadVec_append {α : Type} (l1 l2 : List α) (f : α → RadVec) :
    sumRadVec (l1 ++ l2) f = RadVec.add (sumRadVec l1 f) (sumRadVec l2 f) := by
  induction l1 with
  | nil => simp [sumRadVec, RadVec.add, RadVec.zero]
  | cons x xs ih =>
    simp only [List.cons_append, sumRadVec, ih, radVec_add_assoc]

private theorem sumRadVec_congr {α : Type} (l : List α) (f g : α → RadVec)
    (h : ∀ x ∈ l, f x = g x) :
    sumRadVec l f = sumRadVec l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumRadVec]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem BranchSpec.branchEdgesWith_props (S : BranchSpec) (a b : Nat) (ha3 : 3 ≤ a) (hab : a ≤ b) (hb4 : b ≤ 4) :
    (S.branchEdgesWith a b).Nodup ∧
    (∀ q ∈ S.branchEdgesWith a b,
      q.1 < q.2 ∧ q.2 < S.b ∧
      (∃ h1 : q.1 < S.nTotal, ∃ h2 : q.2 < S.nTotal,
        S.skelGraph.adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ = true ∧
        min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = a ∧
        max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = b)) := by
  unfold branchEdgesWith
  refine ⟨?_, ?_⟩
  · apply nodup_map_of_inj_on
    · exact nodup_filter _ _ (List.nodup_finRange S.b)
    · intro x y _ _ heq
      have hv : x.val = y.val := congrArg Prod.snd heq
      exact Fin.ext hv
  · intro q hq
    rw [mem_map_filter] at hq
    rcases hq with ⟨i, _, hp, rfl⟩
    have hi0 : 0 < i.val := by
      by_cases h0 : 0 < i.val
      · exact h0
      · simp [h0] at hp
    have hplt := S.hp_lt i hi0
    have hi_n : i.val < S.nTotal := by unfold nTotal; omega
    have hp_n : S.bParent i < S.nTotal := by omega
    refine ⟨hplt, i.isLt, hp_n, hi_n, ?_, ?_, ?_⟩
    · simp only [skelGraph, parentGraph, decide_eq_true_eq]
      right
      refine ⟨hi0, ?_, hplt⟩
      simp [parent, i.isLt]
    · simp only [hi0, ↓reduceDIte, decide_eq_true_eq] at hp
      have hdp : S.skelGraph.deg ⟨S.bParent i, hp_n⟩ = S.targetDeg ⟨S.bParent i, by omega⟩ := by
        exact S.skelGraph_deg_internal ⟨S.bParent i, by omega⟩
      have hdi : S.skelGraph.deg ⟨i.val, hi_n⟩ = S.targetDeg i := by
        exact S.skelGraph_deg_internal i
      rw [hdp, hdi]; exact hp.1
    · simp only [hi0, ↓reduceDIte, decide_eq_true_eq] at hp
      have hdp : S.skelGraph.deg ⟨S.bParent i, hp_n⟩ = S.targetDeg ⟨S.bParent i, by omega⟩ := by
        exact S.skelGraph_deg_internal ⟨S.bParent i, by omega⟩
      have hdi : S.skelGraph.deg ⟨i.val, hi_n⟩ = S.targetDeg i := by
        exact S.skelGraph_deg_internal i
      rw [hdp, hdi]; exact hp.2

theorem BranchSpec.exists_greedy_tree (S : BranchSpec) (n2 : Nat)
    (hl3 : 2 * S.e33 + S.e34 ≤ 3 * S.n3)
    (hl4 : S.e34 + 2 * S.e44 ≤ 4 * S.n4)
    (he_pos : 0 < n2 → 0 < S.e44 + S.e34 + S.e33) :
    ∃ G : SimpleGraph (S.nTotal + n2),
      G.IsTree ∧ G.IsChemical ∧ G.segCount = 1 + 2 * S.n3 + 3 * S.n4 ∧
      G.euRadVec = evalGreedyVec S.n3 S.n4 S.e33 S.e34 S.e44 n2 := by
  have hsp := S.skelGraph_props
  let s44 := min n2 S.e44
  let s34 := min (n2 - s44) S.e34
  let s33 := min (n2 - s44 - s34) S.e33
  let m22 := n2 - s44 - s34 - s33
  let L44 := (S.branchEdgesWith 4 4).take s44
  let L34 := (S.branchEdgesWith 3 4).take s34
  let L33 := (S.branchEdgesWith 3 3).take s33
  let L := L44 ++ L34 ++ L33
  have hlen44_full : (S.branchEdgesWith 4 4).length = S.e44 := by
    unfold branchEdgesWith e44; rw [List.length_map, filter_length_eq_countP]
  have hlen34_full : (S.branchEdgesWith 3 4).length = S.e34 := by
    unfold branchEdgesWith e34; rw [List.length_map, filter_length_eq_countP]
  have hlen33_full : (S.branchEdgesWith 3 3).length = S.e33 := by
    unfold branchEdgesWith e33; rw [List.length_map, filter_length_eq_countP]
  have hlen44 : L44.length = s44 := length_take_of_le _ _ (by rw [hlen44_full]; exact Nat.min_le_right _ _)
  have hlen34 : L34.length = s34 := length_take_of_le _ _ (by rw [hlen34_full]; exact Nat.min_le_right _ _)
  have hlen33 : L33.length = s33 := length_take_of_le _ _ (by rw [hlen33_full]; exact Nat.min_le_right _ _)
  have hlenL : L.length = s44 + s34 + s33 := by
    simp only [L, List.length_append, hlen44, hlen34, hlen33]
  have hp44 := S.branchEdgesWith_props 4 4 (by omega) (by omega) (by omega)
  have hp34 := S.branchEdgesWith_props 3 4 (by omega) (by omega) (by omega)
  have hp33 := S.branchEdgesWith_props 3 3 (by omega) (by omega) (by omega)
  have hndL : L.Nodup := by
    have hnd44 : L44.Nodup := take_nodup _ _ hp44.1
    have hnd34 : L34.Nodup := take_nodup _ _ hp34.1
    have hnd33 : L33.Nodup := take_nodup _ _ hp33.1
    have hdisj_44_34 : ∀ q, q ∈ L44 → q ∉ L34 := by
      intro q hq1 hq2
      have h1 := hp44.2 q (List.mem_of_mem_take hq1)
      have h2 := hp34.2 q (List.mem_of_mem_take hq2)
      rcases h1 with ⟨_, _, a1, b1, _, hmin1, _⟩
      rcases h2 with ⟨_, _, a2, b2, _, hmin2, _⟩
      omega
    have hnd4434 : (L44 ++ L34).Nodup := nodup_append_disjoint L44 L34 hnd44 hnd34 hdisj_44_34
    have hdisj_4434_33 : ∀ q, q ∈ L44 ++ L34 → q ∉ L33 := by
      intro q hq1 hq2
      have h2 := hp33.2 q (List.mem_of_mem_take hq2)
      rcases h2 with ⟨_, _, a2, b2, _, _, hmax2⟩
      rw [List.mem_append] at hq1
      rcases hq1 with hq44 | hq34
      · have h1 := hp44.2 q (List.mem_of_mem_take hq44)
        rcases h1 with ⟨_, _, a1, b1, _, _, hmax1⟩
        omega
      · have h1 := hp34.2 q (List.mem_of_mem_take hq34)
        rcases h1 with ⟨_, _, a1, b1, _, _, hmax1⟩
        omega
    exact nodup_append_disjoint (L44 ++ L34) L33 hnd4434 hnd33 hdisj_4434_33
  have hvalidL : ∀ q ∈ L, q.1 < q.2 ∧ q.2 < S.nTotal ∧
      (∃ h1 : q.1 < S.nTotal, ∃ h2 : q.2 < S.nTotal, S.skelGraph.adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ = true ∧
        ((min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 4 ∧
          max (S.skelGraph.deg ⟨q.1, h1⟩) (S.skelGraph.deg ⟨q.2, h2⟩) = 4))) := by
    intro q hq
    simp only [L, List.mem_append] at hq
    rcases hq with (hq44 | hq34) | hq33
    · rcases hp44.2 q (List.mem_of_mem_take hq44) with ⟨h12, h2b, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inr (Or.inr ⟨hmin, hmax⟩)))⟩
    · rcases hp34.2 q (List.mem_of_mem_take hq34) with ⟨h12, h2b, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inr (Or.inl ⟨hmin, hmax⟩)))⟩
    · rcases hp33.2 q (List.mem_of_mem_take hq33) with ⟨h12, h2b, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inl ⟨hmin, hmax⟩))⟩
  have hnT1 : 1 ≤ S.nTotal := by unfold BranchSpec.nTotal; have := S.hb_pos; omega
  have hsub := subdividePairs_props S.skelGraph hnT1 hsp.1 hsp.2.2.1 hsp.2.1 L hndL hvalidL
  let Gsub := subdividePairs S.skelGraph hnT1 L
  let fsum : Nat × Nat → RadVec := fun q =>
    if h : q.1 < S.nTotal ∧ q.2 < S.nTotal then
      RadVec.add (deltaOfPair (S.skelGraph.deg ⟨q.1, h.1⟩) (S.skelGraph.deg ⟨q.2, h.2⟩)) (euBasis 2 2)
    else RadVec.zero
  have hsumL : sumRadVec L fsum =
      RadVec.add (RadVec.smul (s44 : Int) (RadVec.add delta44 (euBasis 2 2))) (
      RadVec.add (RadVec.smul (s34 : Int) (RadVec.add delta34 (euBasis 2 2)))
                 (RadVec.smul (s33 : Int) (RadVec.add delta33 (euBasis 2 2)))) := by
    have h44 : sumRadVec L44 fsum = RadVec.smul (s44 : Int) (RadVec.add delta44 (euBasis 2 2)) := by
      rw [sumRadVec_congr L44 fsum (fun _ => RadVec.add delta44 (euBasis 2 2)) (fun q hq => by
        rcases hp44.2 q (List.mem_of_mem_take hq) with ⟨h12, _, a1, b1, _, hmin, hmax⟩
        simp only [fsum, a1, b1, deltaOfPair, hmin, hmax]
        decide)]
      rw [sumRadVec_const, hlen44]
    have h34 : sumRadVec L34 fsum = RadVec.smul (s34 : Int) (RadVec.add delta34 (euBasis 2 2)) := by
      rw [sumRadVec_congr L34 fsum (fun _ => RadVec.add delta34 (euBasis 2 2)) (fun q hq => by
        rcases hp34.2 q (List.mem_of_mem_take hq) with ⟨h12, _, a1, b1, _, hmin, hmax⟩
        simp only [fsum, a1, b1, deltaOfPair, hmin, hmax]
        decide)]
      rw [sumRadVec_const, hlen34]
    have h33 : sumRadVec L33 fsum = RadVec.smul (s33 : Int) (RadVec.add delta33 (euBasis 2 2)) := by
      rw [sumRadVec_congr L33 fsum (fun _ => RadVec.add delta33 (euBasis 2 2)) (fun q hq => by
        rcases hp33.2 q (List.mem_of_mem_take hq) with ⟨h12, _, a1, b1, _, hmin, hmax⟩
        simp only [fsum, a1, b1, deltaOfPair, hmin, hmax]
        decide)]
      rw [sumRadVec_const, hlen33]
    simp only [L, sumRadVec_append, h44, h34, h33, radVec_add_assoc]
  have heu_sub : Gsub.euRadVec =
      RadVec.add (baseBranchVec S.n3 S.n4 S.e33 S.e34 S.e44 0)
        (RadVec.add (RadVec.smul (s44 : Int) (RadVec.add delta44 (euBasis 2 2))) (
         RadVec.add (RadVec.smul (s34 : Int) (RadVec.add delta34 (euBasis 2 2)))
                    (RadVec.smul (s33 : Int) (RadVec.add delta33 (euBasis 2 2))))) := by
    have h1 := hsub.2.2.2.2.2.2.2
    change Gsub.euRadVec = RadVec.add S.skelGraph.euRadVec (sumRadVec L fsum) at h1
    rw [h1, hsp.2.2.2.2.2.2.2.2.2.2, hsumL]
  by_cases hLpos : 0 < L.length
  · obtain ⟨hdeg_w, q, _, hq2, hadj_w⟩ := hsub.2.2.2.2.2.2.1 hLpos
    have hchain := subdivideDeg2Chain_props Gsub (S.nTotal + (L.length - 1)) q.2
      (by omega) hq2 hadj_w hdeg_w hsub.1 hsub.2.2.1 hsub.2.1 m22
    have hdim : S.nTotal + L.length + m22 = S.nTotal + n2 := by omega
    have heu_final : (subdivideDeg2Chain Gsub (by omega) (S.nTotal + (L.length - 1)) q.2 m22).euRadVec =
        evalGreedyVec S.n3 S.n4 S.e33 S.e34 S.e44 n2 := by
      rw [hchain.2.2.2.2.2.2, heu_sub, evalGreedyVec_decomp S.n3 S.n4 S.e33 S.e34 S.e44 n2 hl3 hl4]
      dsimp only [s44, s34, s33] at *
      have he44_s : min n2 S.e44 = s44 := rfl
      have he34_s : min (n2 - s44) S.e34 = s34 := rfl
      have he33_s : min (n2 - s44 - s34) S.e33 = s33 := rfl
      unfold baseBranchVec delta33 delta34 delta44
      rw [euBasis_22]
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> simp only <;> omega
    have hseg_final : (subdivideDeg2Chain Gsub (by omega) (S.nTotal + (L.length - 1)) q.2 m22).segCount =
        1 + 2 * S.n3 + 3 * S.n4 := by
      rw [hchain.2.2.2.1, hsub.2.2.2.1, hsp.2.2.2.2.2.2.1]
    rw [← hdim]
    exact ⟨subdivideDeg2Chain Gsub (by omega) (S.nTotal + (L.length - 1)) q.2 m22,
      hchain.1, hchain.2.1, hseg_final, heu_final⟩
  · have hn2_0 : n2 = 0 := by
      apply Classical.byContradiction
      intro hne
      have hpos : 0 < n2 := Nat.pos_of_ne_zero hne
      have hep := he_pos hpos
      have hL0 : L.length = 0 := by omega
      rw [hlenL] at hL0
      dsimp only [s44, s34, s33] at hL0
      omega
    subst hn2_0
    have hL0 : L.length = 0 := by
      rw [hlenL]; dsimp only [s44, s34, s33]; simp
    have hdim : S.nTotal + L.length = S.nTotal + 0 := by omega
    have heu0 : Gsub.euRadVec = evalGreedyVec S.n3 S.n4 S.e33 S.e34 S.e44 0 := by
      rw [heu_sub, evalGreedyVec_decomp S.n3 S.n4 S.e33 S.e34 S.e44 0 hl3 hl4]
      have hs0 : s44 = 0 ∧ s34 = 0 ∧ s33 = 0 := by dsimp only [s44, s34, s33]; simp
      rw [hs0.1, hs0.2.1, hs0.2.2]
      simp only [Nat.zero_min, Nat.sub_zero]
      unfold baseBranchVec delta33 delta34 delta44
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> simp only <;> omega
    have hseg0 : Gsub.segCount = 1 + 2 * S.n3 + 3 * S.n4 := by
      rw [hsub.2.2.2.1, hsp.2.2.2.2.2.2.1]
    rw [← hdim]
    exact ⟨Gsub, hsub.1, hsub.2.1, hseg0, heu0⟩

private def castGraph {m n : Nat} (h : m = n) (G : SimpleGraph m) : SimpleGraph n := h ▸ G

private theorem castGraph_props {m n : Nat} (h : m = n) (G : SimpleGraph m) :
    ((castGraph h G).IsTree ↔ G.IsTree) ∧
    ((castGraph h G).IsChemical ↔ G.IsChemical) ∧
    (castGraph h G).segCount = G.segCount ∧
    (castGraph h G).euRadVec = G.euRadVec := by
  subst h; exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩

private theorem castGraph_deg {m n : Nat} (h : m = n) (G : SimpleGraph m) (u : Fin m) :
    (castGraph h G).deg ⟨u.val, by omega⟩ = G.deg u := by
  subst h; rfl

private theorem castGraph_adj {m n : Nat} (h : m = n) (G : SimpleGraph m) (u v : Fin m) :
    (castGraph h G).adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = G.adj u v := by
  subst h; rfl

def starGraph (d : Nat) : SimpleGraph (d + 1) :=
  parentGraph (d + 1) (fun _ => 0)

private theorem star3_chem : (starGraph 3).IsChemical := by unfold IsChemical; decide
private theorem star3_iso : (starGraph 3).HasNoIsolated := by unfold HasNoIsolated; decide
private theorem star3_seg : (starGraph 3).segCount = 3 := by decide
private theorem star3_deg0 : (starGraph 3).deg ⟨0, by decide⟩ = 3 := by decide
private theorem star3_deg1 : (starGraph 3).deg ⟨1, by decide⟩ = 1 := by decide
private theorem star3_adj01 : (starGraph 3).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide
private theorem star3_heu : (starGraph 3).euRadVec = RadVec.smul 3 (euBasis 1 3) := by decide

private theorem star4_chem : (starGraph 4).IsChemical := by unfold IsChemical; decide
private theorem star4_iso : (starGraph 4).HasNoIsolated := by unfold HasNoIsolated; decide
private theorem star4_seg : (starGraph 4).segCount = 4 := by decide
private theorem star4_deg0 : (starGraph 4).deg ⟨0, by decide⟩ = 4 := by decide
private theorem star4_deg1 : (starGraph 4).deg ⟨1, by decide⟩ = 1 := by decide
private theorem star4_adj01 : (starGraph 4).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide
private theorem star4_heu : (starGraph 4).euRadVec = RadVec.smul 4 (euBasis 1 4) := by decide

theorem exists_k3_tree (n : Nat) (hn : 4 ≤ n) :
    ∃ G : SimpleGraph n, G.IsTree ∧ G.IsChemical ∧ G.segCount = 3 ∧ G.euRadVec = optEuRadVec n 3 := by
  have ht3 : (starGraph 3).IsTree := parentGraph_isTree (by omega) _ (fun _ _ => by omega)
  by_cases hn4 : n = 4
  · subst hn4
    have hopt : optEuRadVec 4 3 = RadVec.smul 3 (euBasis 1 3) := by
      unfold optEuRadVec optDecomp SegmentDecomp.euRadVec optN3 optN4 optE33 optE34 optE44
      rw [euBasis_12, euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24,
          euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> decide
    exact ⟨starGraph 3, ht3, star3_chem, star3_seg, star3_heu.trans hopt.symm⟩
  · have hn5 : 5 ≤ n := by omega
    have hsub := subdividePairs_props (starGraph 3) (by omega) ht3 star3_iso star3_chem [(0, 1)]
      (by decide) (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        refine ⟨by omega, by omega, by omega, by omega, star3_adj01, Or.inl ?_⟩
        rw [star3_deg0, star3_deg1]; constructor <;> decide)
    let G1 := subdividePairs (starGraph 3) (by omega) [(0, 1)]
    have hlast := hsub.2.2.2.2.2.2.1 (by simp)
    rcases hlast with ⟨hdeg_w, q, hq_mem, hq2, hadj_w⟩
    let c := n - 5
    have hchain := subdivideDeg2Chain_props G1 (4 + ([(0, 1)].length - 1)) q.2
      (by simp) hq2 hadj_w hdeg_w hsub.1 hsub.2.2.1 hsub.2.1 c
    have hdim : 4 + ([(0, 1)] : List (Nat × Nat)).length + c = n := by simp [c]; omega
    have hseg : (subdivideDeg2Chain G1 (by omega) (4 + ([(0, 1)].length - 1)) q.2 c).segCount = 3 := by
      rw [hchain.2.2.2.1, hsub.2.2.2.1, star3_seg]
    have heu : (subdivideDeg2Chain G1 (by omega) (4 + ([(0, 1)].length - 1)) q.2 c).euRadVec =
        optEuRadVec n 3 := by
      rw [hchain.2.2.2.2.2.2, hsub.2.2.2.2.2.2.2, star3_heu]
      have hopt : optEuRadVec n 3 =
          RadVec.add (RadVec.smul 1 (euBasis 1 2)) (
          RadVec.add (RadVec.smul 2 (euBasis 1 3)) (
          RadVec.add (RadVec.smul (c : Int) (euBasis 2 2)) (RadVec.smul 1 (euBasis 2 3)))) := by
        have hne1 : (3 : Nat) ≠ 1 := by omega
        have hok : 3 ≤ 3 ∧ 3 + 1 ≤ n := by omega
        have hopt_def : optEuRadVec n 3 = (optDecomp n 3 hok.1 hok.2).euRadVec := by
          unfold optEuRadVec
          simp only [eq_true hok, ↓reduceDIte, eq_false hne1, ↓reduceIte]
        rw [hopt_def]
        let D3 := optDecomp n 3 hok.1 hok.2
        rw [segmentDecomp_decomp D3]
        have hn3 : D3.n3 = 1 := rfl
        have hn4 : D3.n4 = 0 := rfl
        have he33 : D3.e33 = 0 := by simp [D3, optDecomp, optE33]
        have he34 : D3.e34 = 0 := by simp [D3, optDecomp, optE34]
        have he44 : D3.e44 = 0 := by simp [D3, optDecomp, optE44]
        have hs13 : D3.s13 = 1 := by
          have : min 1 (n - 3 - 1) = 1 := by omega
          simp [D3, optDecomp, this]
        have hs14 : D3.s14 = 0 := by simp [D3, optDecomp]
        have hs33 : D3.s33 = 0 := by simp [D3, optDecomp, optE33]
        have hs34 : D3.s34 = 0 := by simp [D3, optDecomp, optE34]
        have hs44 : D3.s44 = 0 := by simp [D3, optDecomp, optE44]
        rw [hn3, hn4, he33, he34, he44, hs13, hs14, hs33, hs34, hs44]
        simp only [baseBranchVec, delta13, delta14, delta33, delta34, delta44,
          euBasis_12, euBasis_13, euBasis_22, euBasis_23]
        unfold RadVec.add RadVec.smul
        apply radVec_ext <;> simp only <;> omega
      rw [hopt]
      have hterm2 : (if h : (0 : Nat) < 3 + 1 ∧ (1 : Nat) < 3 + 1 then
            RadVec.add (deltaOfPair ((starGraph 3).deg ⟨0, h.1⟩) ((starGraph 3).deg ⟨1, h.2⟩)) (euBasis 2 2)
          else RadVec.zero) = RadVec.add delta13 (euBasis 2 2) := by decide
      change RadVec.add (RadVec.add (RadVec.smul 3 (euBasis 1 3))
          (RadVec.add (if h : (0 : Nat) < 3 + 1 ∧ (1 : Nat) < 3 + 1 then
            RadVec.add (deltaOfPair ((starGraph 3).deg ⟨0, h.1⟩) ((starGraph 3).deg ⟨1, h.2⟩)) (euBasis 2 2)
          else RadVec.zero) RadVec.zero)) (RadVec.smul (c : Int) (euBasis 2 2)) = _
      rw [hterm2, radVec_add_zero_r]
      rw [euBasis_12, euBasis_13, euBasis_22, euBasis_23, show delta13 = ⟨-2, 1, -1, 1, 0, 0⟩ from rfl]
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> simp only <;> omega
    have hcp := castGraph_props hdim (subdivideDeg2Chain G1 (by omega) (4 + ([(0, 1)].length - 1)) q.2 c)
    exact ⟨castGraph hdim _, hcp.1.mpr hchain.1, hcp.2.1.mpr hchain.2.1, hcp.2.2.1.trans hseg, hcp.2.2.2.trans heu⟩

theorem exists_k4_tree (n : Nat) (hn : 5 ≤ n) :
    ∃ G : SimpleGraph n, G.IsTree ∧ G.IsChemical ∧ G.segCount = 4 ∧ G.euRadVec = optEuRadVec n 4 := by
  have ht4 : (starGraph 4).IsTree := parentGraph_isTree (by omega) _ (fun _ _ => by omega)
  by_cases hn5 : n = 5
  · subst hn5
    have hopt : optEuRadVec 5 4 = RadVec.smul 4 (euBasis 1 4) := by
      unfold optEuRadVec optDecomp SegmentDecomp.euRadVec optN3 optN4 optE33 optE34 optE44
      rw [euBasis_12, euBasis_13, euBasis_14, euBasis_22, euBasis_23, euBasis_24,
          euBasis_33, euBasis_34, euBasis_44]
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> decide
    exact ⟨starGraph 4, ht4, star4_chem, star4_seg, star4_heu.trans hopt.symm⟩
  · have hn6 : 6 ≤ n := by omega
    have hsub := subdividePairs_props (starGraph 4) (by omega) ht4 star4_iso star4_chem [(0, 1)]
      (by decide) (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        refine ⟨by omega, by omega, by omega, by omega, star4_adj01, Or.inr (Or.inl ?_)⟩
        rw [star4_deg0, star4_deg1]; constructor <;> decide)
    let G1 := subdividePairs (starGraph 4) (by omega) [(0, 1)]
    have hlast := hsub.2.2.2.2.2.2.1 (by simp)
    rcases hlast with ⟨hdeg_w, q, hq_mem, hq2, hadj_w⟩
    let c := n - 6
    have hchain := subdivideDeg2Chain_props G1 (5 + ([(0, 1)].length - 1)) q.2
      (by simp) hq2 hadj_w hdeg_w hsub.1 hsub.2.2.1 hsub.2.1 c
    have hdim : 5 + ([(0, 1)] : List (Nat × Nat)).length + c = n := by simp [c]; omega
    have hseg : (subdivideDeg2Chain G1 (by omega) (5 + ([(0, 1)].length - 1)) q.2 c).segCount = 4 := by
      rw [hchain.2.2.2.1, hsub.2.2.2.1, star4_seg]
    have heu : (subdivideDeg2Chain G1 (by omega) (5 + ([(0, 1)].length - 1)) q.2 c).euRadVec =
        optEuRadVec n 4 := by
      rw [hchain.2.2.2.2.2.2, hsub.2.2.2.2.2.2.2, star4_heu]
      have hopt : optEuRadVec n 4 =
          RadVec.add (RadVec.smul 1 (euBasis 1 2)) (
          RadVec.add (RadVec.smul 3 (euBasis 1 4)) (
          RadVec.add (RadVec.smul (c : Int) (euBasis 2 2)) (RadVec.smul 1 (euBasis 2 4)))) := by
        have hne1 : (4 : Nat) ≠ 1 := by omega
        have hok : 3 ≤ 4 ∧ 4 + 1 ≤ n := by omega
        have hopt_def : optEuRadVec n 4 = (optDecomp n 4 hok.1 hok.2).euRadVec := by
          unfold optEuRadVec
          simp only [eq_true hok, ↓reduceDIte, eq_false hne1, ↓reduceIte]
        rw [hopt_def]
        let D4 := optDecomp n 4 hok.1 hok.2
        rw [segmentDecomp_decomp D4]
        have hn3 : D4.n3 = 0 := rfl
        have hn4 : D4.n4 = 1 := rfl
        have he33 : D4.e33 = 0 := by simp [D4, optDecomp, optE33]
        have he34 : D4.e34 = 0 := by simp [D4, optDecomp, optE34]
        have he44 : D4.e44 = 0 := by simp [D4, optDecomp, optE44]
        have hs13 : D4.s13 = 0 := by simp [D4, optDecomp]
        have hs14 : D4.s14 = 1 := by
          have : min 1 (n - 4 - 1) = 1 := by omega
          simp [D4, optDecomp, this]
        have hs33 : D4.s33 = 0 := by simp [D4, optDecomp, optE33]
        have hs34 : D4.s34 = 0 := by simp [D4, optDecomp, optE34]
        have hs44 : D4.s44 = 0 := by simp [D4, optDecomp, optE44]
        rw [hn3, hn4, he33, he34, he44, hs13, hs14, hs33, hs34, hs44]
        simp only [baseBranchVec, delta13, delta14, delta33, delta34, delta44,
          euBasis_12, euBasis_14, euBasis_22, euBasis_24]
        unfold RadVec.add RadVec.smul
        apply radVec_ext <;> simp only <;> omega
      rw [hopt]
      have hterm2 : (if h : (0 : Nat) < 4 + 1 ∧ (1 : Nat) < 4 + 1 then
            RadVec.add (deltaOfPair ((starGraph 4).deg ⟨0, h.1⟩) ((starGraph 4).deg ⟨1, h.2⟩)) (euBasis 2 2)
          else RadVec.zero) = RadVec.add delta14 (euBasis 2 2) := by decide
      change RadVec.add (RadVec.add (RadVec.smul 4 (euBasis 1 4))
          (RadVec.add (if h : (0 : Nat) < 4 + 1 ∧ (1 : Nat) < 4 + 1 then
            RadVec.add (deltaOfPair ((starGraph 4).deg ⟨0, h.1⟩) ((starGraph 4).deg ⟨1, h.2⟩)) (euBasis 2 2)
          else RadVec.zero) RadVec.zero)) (RadVec.smul (c : Int) (euBasis 2 2)) = _
      rw [hterm2, radVec_add_zero_r]
      rw [euBasis_12, euBasis_14, euBasis_22, euBasis_24, show delta14 = ⟨-2, 3, 0, 0, -1, 0⟩ from rfl]
      unfold RadVec.add RadVec.smul
      apply radVec_ext <;> simp only <;> omega
    have hcp := castGraph_props hdim (subdivideDeg2Chain G1 (by omega) (5 + ([(0, 1)].length - 1)) q.2 c)
    exact ⟨castGraph hdim _, hcp.1.mpr hchain.1, hcp.2.1.mpr hchain.2.1, hcp.2.2.1.trans hseg, hcp.2.2.2.trans heu⟩

/-! ### Explicit Optimal Skeleton Families (`k ≥ 5`), Global Achievability, and Tie Witness -/

private theorem countP_finRange_le_of_sub {n : Nat} (p q : Fin n → Bool)
    (h : ∀ i : Fin n, p i = true → q i = true) :
    (List.finRange n).countP p ≤ (List.finRange n).countP q := by
  simp only [countP_eq_sumList]
  have hle : ∀ l : List (Fin n),
      sumList l (fun x => if p x then 1 else 0) ≤ sumList l (fun x => if q x then 1 else 0) := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [sumList]
      by_cases hpx : p x = true
      · have hqx := h x hpx
        simp [hpx, hqx]; omega
      · have hpf := Bool.eq_false_iff.mpr hpx
        simp [hpf]; cases q x <;> simp <;> omega
  exact hle (List.finRange n)

private theorem countP_finRange_le_one (n a : Nat) (p : Fin n → Bool)
    (hp : ∀ i : Fin n, p i = true → i.val = a) :
    (List.finRange n).countP p ≤ 1 := by
  by_cases ha : a < n
  · have hle := countP_finRange_le_of_sub p (fun i => decide (i = ⟨a, ha⟩)) (fun i hpi => by
      have hi : i = ⟨a, ha⟩ := Fin.ext (hp i hpi)
      simp [hi])
    rw [countP_finRange_eq_one ⟨a, ha⟩] at hle
    exact hle
  · have h0 : p = fun _ => false := by
      funext i
      by_cases hpi : p i = true
      · have := hp i hpi; omega
      · exact Bool.eq_false_iff.mpr hpi
    rw [h0, countP_false]; omega

private theorem countP_finRange_range (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) :
    (List.finRange n).countP (fun i => decide (lo ≤ i.val ∧ i.val < hi)) = hi - lo := by
  induction n generalizing lo hi with
  | zero =>
    have : lo = 0 ∧ hi = 0 := by omega
    simp [this.1, this.2]
  | succ m ih =>
    rw [countP_finRange_succ_last]
    by_cases hhm : hi ≤ m
    · have hfalse : ¬ (lo ≤ (Fin.last m).val ∧ (Fin.last m).val < hi) := by
        simp [Fin.last]; omega
      simp only [decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih lo hi hlo hhm
    · have hi_eq : hi = m + 1 := by omega
      subst hi_eq
      by_cases hlom : lo ≤ m
      · have htrue : lo ≤ (Fin.last m).val ∧ (Fin.last m).val < m + 1 := by
          simp [Fin.last]; omega
        simp only [decide_eq_true htrue, ↓reduceIte]
        have heq : (fun i : Fin m => decide (lo ≤ i.castSucc.val ∧ i.castSucc.val < m + 1)) =
            (fun i : Fin m => decide (lo ≤ i.val ∧ i.val < m)) := by
          funext i; have := i.isLt; simp [Fin.castSucc]; omega
        rw [heq, ih lo m hlom (Nat.le_refl m)]
        omega
      · have lo_eq : lo = m + 1 := by omega
        subst lo_eq
        have hfalse : ¬ (m + 1 ≤ (Fin.last m).val ∧ (Fin.last m).val < m + 1) := by
          simp [Fin.last]
        simp only [decide_eq_false hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hz : (fun i : Fin m => decide (m + 1 ≤ i.castSucc.val ∧ i.castSucc.val < m + 1)) =
            (fun _ => false) := by
          funext i; have := i.isLt; simp only [Fin.castSucc]; exact decide_eq_false (by omega)
        rw [hz, countP_false]; omega

def spec_r0 (t : Nat) (ht2 : 2 ≤ t) : BranchSpec where
  b := t
  hb_pos := by omega
  bParent i := i.val - 1
  hp_lt := fun i hi => by omega
  targetDeg _ := 4
  htd_range _ := Or.inr rfl
  hbDeg_le := fun u => by
    rw [parentGraph_deg _ (fun i hi => by omega) u]
    have hch : (List.finRange t).countP (fun j => decide (0 < j.val ∧ j.val - 1 = u.val)) ≤ 1 := by
      apply countP_finRange_le_one t (u.val + 1)
      intro j hj; simp only [decide_eq_true_eq] at hj; omega
    split <;> omega

theorem spec_r0_counts (t : Nat) (ht2 : 2 ≤ t) :
    (spec_r0 t ht2).n3 = 0 ∧ (spec_r0 t ht2).n4 = t ∧
    (spec_r0 t ht2).e33 = 0 ∧ (spec_r0 t ht2).e34 = 0 ∧ (spec_r0 t ht2).e44 = t - 1 := by
  have hn3 : (spec_r0 t ht2).n3 = 0 := by
    unfold BranchSpec.n3 spec_r0
    have h0 : (fun _ : Fin t => decide ((4 : Nat) = 3)) = (fun _ => false) := rfl
    rw [h0, countP_false]
  have hn4 : (spec_r0 t ht2).n4 = t := by
    unfold BranchSpec.n4 spec_r0
    have heq : (fun i : Fin t => decide ((4 : Nat) = 4)) =
        (fun i : Fin t => decide (0 ≤ i.val ∧ i.val < t)) := by
      funext i; have := i.isLt; simp [this]
    rw [heq, countP_finRange_range t 0 t (by omega) (by omega)]; omega
  have he33 : (spec_r0 t ht2).e33 = 0 := by
    unfold BranchSpec.e33 spec_r0
    have h0 : (fun i : Fin t => if h : 0 < i.val then decide (min 4 4 = 3 ∧ max 4 4 = 3) else false) =
        (fun _ => false) := by
      funext i; by_cases hi : 0 < i.val <;> simp [hi]
    rw [h0, countP_false]
  have he34 : (spec_r0 t ht2).e34 = 0 := by
    unfold BranchSpec.e34 spec_r0
    have h0 : (fun i : Fin t => if h : 0 < i.val then decide (min 4 4 = 3 ∧ max 4 4 = 4) else false) =
        (fun _ => false) := by
      funext i; by_cases hi : 0 < i.val <;> simp [hi]
    rw [h0, countP_false]
  have he44 : (spec_r0 t ht2).e44 = t - 1 := by
    unfold BranchSpec.e44 spec_r0
    have heq : (fun i : Fin t => if h : 0 < i.val then decide (min 4 4 = 4 ∧ max 4 4 = 4) else false) =
        (fun i : Fin t => decide (1 ≤ i.val ∧ i.val < t)) := by
      funext i; have := i.isLt; by_cases hi : 0 < i.val <;> simp [hi]; omega; omega
    rw [heq, countP_finRange_range t 1 t (by omega) (by omega)]
  exact ⟨hn3, hn4, he33, he34, he44⟩

def spec_r2 (t : Nat) (ht1 : 1 ≤ t) : BranchSpec where
  b := 1 + t
  hb_pos := by omega
  bParent i := if i.val ≤ 3 then 0 else i.val - 1
  hp_lt := fun i hi => by by_cases h3 : i.val ≤ 3 <;> simp [h3] <;> omega
  targetDeg i := if i.val = 0 then 3 else 4
  htd_range i := by by_cases h0 : i.val = 0 <;> simp [h0]
  hbDeg_le := fun u => by
    rw [parentGraph_deg _ (fun i hi => by by_cases h3 : i.val ≤ 3 <;> simp [h3] <;> omega) u]
    by_cases hu0 : u.val = 0
    · have hch : (List.finRange (1 + t)).countP (fun j =>
          decide (0 < j.val ∧ (if j.val ≤ 3 then 0 else j.val - 1) = 0)) ≤
          (List.finRange (1 + t)).countP (fun j => decide (1 ≤ j.val ∧ j.val < min (1 + t) 4)) := by
        apply countP_finRange_le_of_sub
        intro j hj; simp only [decide_eq_true_eq] at hj ⊢
        by_cases hj3 : j.val ≤ 3
        · have := j.isLt; omega
        · simp [hj3] at hj; omega
      have hrng := countP_finRange_range (1 + t) 1 (min (1 + t) 4) (by omega) (Nat.min_le_left _ _)
      rw [show (if 0 < u.val then 1 else 0) = 0 from by split <;> omega]
      simp only [hu0, ↓reduceIte]
      have := Nat.min_le_right (1 + t) 4; omega
    · by_cases hu3 : u.val < 3
      · have hch : (List.finRange (1 + t)).countP (fun j =>
            decide (0 < j.val ∧ (if j.val ≤ 3 then 0 else j.val - 1) = u.val)) = 0 := by
          have h0 : (fun j : Fin (1 + t) =>
              decide (0 < j.val ∧ (if j.val ≤ 3 then 0 else j.val - 1) = u.val)) = (fun _ => false) := by
            funext j; by_cases hj3 : j.val ≤ 3
            · exact decide_eq_false (by simp [hj3]; omega)
            · exact decide_eq_false (by simp [hj3]; omega)
          rw [h0, countP_false]
        simp only [hu0, ↓reduceIte]
        rw [hch]; split <;> omega
      · have hch : (List.finRange (1 + t)).countP (fun j =>
            decide (0 < j.val ∧ (if j.val ≤ 3 then 0 else j.val - 1) = u.val)) ≤ 1 := by
          apply countP_finRange_le_one (1 + t) (u.val + 1)
          intro j hj; simp only [decide_eq_true_eq] at hj
          by_cases hj3 : j.val ≤ 3
          · simp [hj3] at hj; omega
          · simp [hj3] at hj; omega
        simp only [hu0, ↓reduceIte]
        split <;> omega

theorem spec_r2_counts (t : Nat) (ht1 : 1 ≤ t) :
    (spec_r2 t ht1).n3 = 1 ∧ (spec_r2 t ht1).n4 = t ∧
    (spec_r2 t ht1).e33 = 0 ∧ (spec_r2 t ht1).e34 = min 3 t ∧ (spec_r2 t ht1).e44 = t - min 3 t := by
  have hn3 : (spec_r2 t ht1).n3 = 1 := by
    unfold BranchSpec.n3 spec_r2
    have heq : (fun i : Fin (1 + t) => decide ((if i.val = 0 then 3 else 4) = 3)) =
        (fun i : Fin (1 + t) => decide (0 ≤ i.val ∧ i.val < 1)) := by
      funext i; by_cases h0 : i.val = 0 <;> simp [h0]
    rw [heq, countP_finRange_range (1 + t) 0 1 (by omega) (by omega)]
  have hn4 : (spec_r2 t ht1).n4 = t := by
    unfold BranchSpec.n4 spec_r2
    have heq : (fun i : Fin (1 + t) => decide ((if i.val = 0 then 3 else 4) = 4)) =
        (fun i : Fin (1 + t) => decide (1 ≤ i.val ∧ i.val < 1 + t)) := by
      funext i; have := i.isLt; by_cases h0 : i.val = 0 <;> simp [h0]; omega
    rw [heq, countP_finRange_range (1 + t) 1 (1 + t) (by omega) (by omega)]; omega
  have he33 : (spec_r2 t ht1).e33 = 0 := by
    unfold BranchSpec.e33 spec_r2
    have h0 : (fun i : Fin (1 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 3 ∧
                max (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 3) else false) = (fun _ => false) := by
      funext i; by_cases hi : 0 < i.val
      · have hne : i.val ≠ 0 := by omega
        simp [hi, hne]; split <;> decide
      · simp [hi]
    rw [h0, countP_false]
  have he34 : (spec_r2 t ht1).e34 = min 3 t := by
    unfold BranchSpec.e34 spec_r2
    have heq : (fun i : Fin (1 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 3 ∧
                max (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 4) else false) =
        (fun i : Fin (1 + t) => decide (1 ≤ i.val ∧ i.val < 1 + min 3 t)) := by
      funext i; have := i.isLt
      by_cases hi : 0 < i.val
      · have hne : i.val ≠ 0 := by omega
        by_cases hi3 : i.val ≤ 3
        · simp [hi, hne, hi3, Nat.min_def]; split <;> omega
        · have hp0 : i.val - 1 ≠ 0 := by omega
          simp [hi, hne, hi3, hp0, Nat.min_def]; split <;> omega
      · simp [hi]; omega
    rw [heq, countP_finRange_range (1 + t) 1 (1 + min 3 t) (by omega) (by omega)]; omega
  have he44 : (spec_r2 t ht1).e44 = t - min 3 t := by
    unfold BranchSpec.e44 spec_r2
    have heq : (fun i : Fin (1 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 4 ∧
                max (if (if i.val ≤ 3 then 0 else i.val - 1) = 0 then 3 else 4)
                    (if i.val = 0 then 3 else 4) = 4) else false) =
        (fun i : Fin (1 + t) => decide (1 + min 3 t ≤ i.val ∧ i.val < 1 + t)) := by
      funext i; have := i.isLt
      by_cases hi : 0 < i.val
      · have hne : i.val ≠ 0 := by omega
        by_cases hi3 : i.val ≤ 3
        · simp [hi, hne, hi3, Nat.min_def]; split <;> omega
        · have hp0 : i.val - 1 ≠ 0 := by omega
          simp [hi, hne, hi3, hp0, Nat.min_def]; split <;> omega
      · simp [hi]; omega
    rw [heq, countP_finRange_range (1 + t) (1 + min 3 t) (1 + t) (by omega) (by omega)]; omega
  exact ⟨hn3, hn4, he33, he34, he44⟩

def spec_r1_t0 : BranchSpec where
  b := 2
  hb_pos := by omega
  bParent _ := 0
  hp_lt := fun i hi => by omega
  targetDeg _ := 3
  htd_range _ := Or.inl rfl
  hbDeg_le := fun i => by revert i; decide

theorem spec_r1_t0_counts :
    spec_r1_t0.n3 = 2 ∧ spec_r1_t0.n4 = 0 ∧
    spec_r1_t0.e33 = 1 ∧ spec_r1_t0.e34 = 0 ∧ spec_r1_t0.e44 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem countP_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

def spec_r1_B (t : Nat) (ht1 : 1 ≤ t) : BranchSpec where
  b := 2 + t
  hb_pos := by omega
  bParent i :=
    if i.val = 1 then 0
    else if i.val = 2 then 0
    else if i.val = 3 then 1
    else if i.val = 4 then 0
    else if i.val = 5 then 1
    else i.val - 1
  hp_lt := fun i hi => by
    by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;> by_cases h3 : i.val = 3 <;>
    by_cases h4 : i.val = 4 <;> by_cases h5 : i.val = 5 <;> simp [h1, h2, h3, h4, h5] <;> omega
  targetDeg i := if i.val ≤ 1 then 3 else 4
  htd_range i := by by_cases h1 : i.val ≤ 1 <;> simp [h1]
  hbDeg_le := fun u => by
    rw [parentGraph_deg _ (fun i hi => by
      by_cases h1 : i.val = 1 <;> by_cases h2 : i.val = 2 <;> by_cases h3 : i.val = 3 <;>
      by_cases h4 : i.val = 4 <;> by_cases h5 : i.val = 5 <;> simp [h1, h2, h3, h4, h5] <;> omega) u]
    by_cases hu0 : u.val = 0
    · have hch : (List.finRange (2 + t)).countP (fun j => decide (0 < j.val ∧
          (if j.val = 1 then 0 else if j.val = 2 then 0 else if j.val = 3 then 1
           else if j.val = 4 then 0 else if j.val = 5 then 1 else j.val - 1) = u.val)) ≤
          (List.finRange (2 + t)).countP (fun j => decide (1 ≤ j.val ∧ j.val < 3) || decide (j.val = 4)) := by
        apply countP_finRange_le_of_sub
        intro j hj; simp only [Bool.or_eq_true, decide_eq_true_eq] at hj ⊢
        by_cases h1 : j.val = 1; · omega
        by_cases h2 : j.val = 2; · omega
        by_cases h3 : j.val = 3; · simp [h3, hu0] at hj
        by_cases h4 : j.val = 4; · omega
        by_cases h5 : j.val = 5; · simp [h5, hu0] at hj
        simp [h1, h2, h3, h4, h5, hu0] at hj; omega
      have hor := countP_or_le (List.finRange (2 + t)) (fun j => decide (1 ≤ j.val ∧ j.val < 3)) (fun j => decide (j.val = 4))
      have h1 := countP_finRange_range (2 + t) 1 3 (by omega) (by omega)
      have h2 := countP_finRange_le_one (2 + t) 4 (fun j => decide (j.val = 4)) (fun j hj => by simpa using hj)
      have h0lt : ¬ 0 < u.val := by omega
      have hu1le : u.val ≤ 1 := by omega
      simp only [h0lt, hu1le, ↓reduceIte]
      omega
    · by_cases hu1 : u.val = 1
      · have hch : (List.finRange (2 + t)).countP (fun j => decide (0 < j.val ∧
            (if j.val = 1 then 0 else if j.val = 2 then 0 else if j.val = 3 then 1
             else if j.val = 4 then 0 else if j.val = 5 then 1 else j.val - 1) = u.val)) ≤
            (List.finRange (2 + t)).countP (fun j => decide (j.val = 3) || decide (j.val = 5)) := by
          apply countP_finRange_le_of_sub
          intro j hj; simp only [Bool.or_eq_true, decide_eq_true_eq] at hj ⊢
          by_cases h1 : j.val = 1; · simp [h1, hu1] at hj
          by_cases h2 : j.val = 2; · simp [h2, hu1] at hj
          by_cases h3 : j.val = 3; · omega
          by_cases h4 : j.val = 4; · simp [h4, hu1] at hj
          by_cases h5 : j.val = 5; · omega
          simp [h1, h2, h3, h4, h5, hu1] at hj
        have hor := countP_or_le (List.finRange (2 + t)) (fun j => decide (j.val = 3)) (fun j => decide (j.val = 5))
        have h1 := countP_finRange_le_one (2 + t) 3 (fun j => decide (j.val = 3)) (fun j hj => by simpa using hj)
        have h2 := countP_finRange_le_one (2 + t) 5 (fun j => decide (j.val = 5)) (fun j hj => by simpa using hj)
        have h0lt : 0 < u.val := by omega
        have hu1le : u.val ≤ 1 := by omega
        simp only [h0lt, hu1le, ↓reduceIte]
        omega
      · have hch : (List.finRange (2 + t)).countP (fun j => decide (0 < j.val ∧
            (if j.val = 1 then 0 else if j.val = 2 then 0 else if j.val = 3 then 1
             else if j.val = 4 then 0 else if j.val = 5 then 1 else j.val - 1) = u.val)) ≤ 1 := by
          apply countP_finRange_le_one (2 + t) (u.val + 1)
          intro j hj; simp only [decide_eq_true_eq] at hj
          by_cases h1 : j.val = 1; · simp [h1] at hj; omega
          by_cases h2 : j.val = 2; · simp [h2] at hj; omega
          by_cases h3 : j.val = 3; · simp [h3] at hj; omega
          by_cases h4 : j.val = 4; · simp [h4] at hj; omega
          by_cases h5 : j.val = 5; · simp [h5] at hj; omega
          simp [h1, h2, h3, h4, h5] at hj; omega
        have hu1' : ¬ u.val ≤ 1 := by omega
        simp only [hu1', ↓reduceIte]
        split <;> omega

theorem spec_r1_B_counts (t : Nat) (ht1 : 1 ≤ t) :
    (spec_r1_B t ht1).n3 = 2 ∧ (spec_r1_B t ht1).n4 = t ∧
    (spec_r1_B t ht1).e33 = 1 ∧ (spec_r1_B t ht1).e34 = min 4 t ∧ (spec_r1_B t ht1).e44 = t - min 4 t := by
  have hn3 : (spec_r1_B t ht1).n3 = 2 := by
    unfold BranchSpec.n3 spec_r1_B
    have heq : (fun i : Fin (2 + t) => decide ((if i.val ≤ 1 then 3 else 4) = 3)) =
        (fun i : Fin (2 + t) => decide (0 ≤ i.val ∧ i.val < 2)) := by
      funext i; by_cases h1 : i.val ≤ 1 <;> simp [h1] <;> omega
    rw [heq, countP_finRange_range (2 + t) 0 2 (by omega) (by omega)]
  have hn4 : (spec_r1_B t ht1).n4 = t := by
    unfold BranchSpec.n4 spec_r1_B
    have heq : (fun i : Fin (2 + t) => decide ((if i.val ≤ 1 then 3 else 4) = 4)) =
        (fun i : Fin (2 + t) => decide (2 ≤ i.val ∧ i.val < 2 + t)) := by
      funext i; have := i.isLt; by_cases h1 : i.val ≤ 1 <;> simp [h1] <;> omega
    rw [heq, countP_finRange_range (2 + t) 2 (2 + t) (by omega) (by omega)]; omega
  have he33 : (spec_r1_B t ht1).e33 = 1 := by
    unfold BranchSpec.e33 spec_r1_B
    have heq : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 3 ∧
          max (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 3) else false) =
        (fun i : Fin (2 + t) => decide (1 ≤ i.val ∧ i.val < 2)) := by
      funext i
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h1 : i.val = 1; · simp [h1]
      by_cases h2 : i.val = 2; · simp [h2]
      by_cases h3 : i.val = 3; · simp [h3]
      by_cases h4 : i.val = 4; · simp [h4]
      by_cases h5 : i.val = 5; · simp [h5]
      have hgt0 : 0 < i.val := by omega
      have hgt1 : ¬ i.val ≤ 1 := by omega
      have hpgt1 : ¬ i.val - 1 ≤ 1 := by omega
      simp [hgt0, h1, h2, h3, h4, h5, hgt1, hpgt1]; omega
    rw [heq, countP_finRange_range (2 + t) 1 2 (by omega) (by omega)]
  have he34 : (spec_r1_B t ht1).e34 = min 4 t := by
    unfold BranchSpec.e34 spec_r1_B
    have heq : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 3 ∧
          max (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 4) else false) =
        (fun i : Fin (2 + t) => decide (2 ≤ i.val ∧ i.val < 2 + min 4 t)) := by
      funext i; have := i.isLt
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h1 : i.val = 1; · simp [h1]
      by_cases h2 : i.val = 2; · simp [h2, Nat.min_def]; split <;> omega
      by_cases h3 : i.val = 3; · simp [h3, Nat.min_def]; split <;> omega
      by_cases h4 : i.val = 4; · simp [h4, Nat.min_def]; split <;> omega
      by_cases h5 : i.val = 5; · simp [h5, Nat.min_def]; split <;> omega
      have hgt0 : 0 < i.val := by omega
      have hgt1 : ¬ i.val ≤ 1 := by omega
      have hpgt1 : ¬ i.val - 1 ≤ 1 := by omega
      simp [hgt0, h1, h2, h3, h4, h5, hgt1, hpgt1, Nat.min_def]; split <;> omega
    rw [heq, countP_finRange_range (2 + t) 2 (2 + min 4 t) (by omega) (by omega)]; omega
  have he44 : (spec_r1_B t ht1).e44 = t - min 4 t := by
    unfold BranchSpec.e44 spec_r1_B
    have heq : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 4 ∧
          max (if (if i.val = 1 then 0 else if i.val = 2 then 0 else if i.val = 3 then 1
          else if i.val = 4 then 0 else if i.val = 5 then 1 else i.val - 1) ≤ 1 then 3 else 4)
          (if i.val ≤ 1 then 3 else 4) = 4) else false) =
        (fun i : Fin (2 + t) => decide (2 + min 4 t ≤ i.val ∧ i.val < 2 + t)) := by
      funext i; have := i.isLt
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h1 : i.val = 1; · simp [h1]; omega
      by_cases h2 : i.val = 2; · simp [h2, Nat.min_def]; split <;> omega
      by_cases h3 : i.val = 3; · simp [h3, Nat.min_def]; split <;> omega
      by_cases h4 : i.val = 4; · simp [h4, Nat.min_def]; split <;> omega
      by_cases h5 : i.val = 5; · simp [h5, Nat.min_def]; split <;> omega
      have hgt0 : 0 < i.val := by omega
      have hgt1 : ¬ i.val ≤ 1 := by omega
      have hpgt1 : ¬ i.val - 1 ≤ 1 := by omega
      simp [hgt0, h1, h2, h3, h4, h5, hgt1, hpgt1, Nat.min_def]; split <;> omega
    rw [heq, countP_finRange_range (2 + t) (2 + min 4 t) (2 + t) (by omega) (by omega)]; omega
  exact ⟨hn3, hn4, he33, he34, he44⟩

def spec_r1_A (t : Nat) (ht5 : 5 ≤ t) : BranchSpec where
  b := 2 + t
  hb_pos := by omega
  bParent i :=
    if i.val ≤ 2 then 0
    else if i.val ≤ 4 then 1
    else if i.val ≤ 6 then 2
    else i.val - 1
  hp_lt := fun i hi => by
    by_cases h2 : i.val ≤ 2 <;> by_cases h4 : i.val ≤ 4 <;> by_cases h6 : i.val ≤ 6 <;>
    simp [h2, h4, h6] <;> omega
  targetDeg i := if i.val = 1 ∨ i.val = 2 then 3 else 4
  htd_range i := by by_cases h12 : i.val = 1 ∨ i.val = 2 <;> simp [h12]
  hbDeg_le := fun u => by
    rw [parentGraph_deg _ (fun i hi => by
      by_cases h2 : i.val ≤ 2 <;> by_cases h4 : i.val ≤ 4 <;> by_cases h6 : i.val ≤ 6 <;>
      simp [h2, h4, h6] <;> omega) u]
    rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ (3 ≤ u.val ∧ u.val ≤ 5) ∨ 6 ≤ u.val by omega)
      with hu | hu | hu | hu | hu
    · have hch := countP_finRange_le_of_sub
        (fun j : Fin (2 + t) => decide (0 < j.val ∧
          (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val))
        (fun j : Fin (2 + t) => decide (1 ≤ j.val ∧ j.val < 3))
        (fun j hj => by
          simp only [decide_eq_true_eq] at hj ⊢
          by_cases h2 : j.val ≤ 2
          · omega
          · by_cases h4 : j.val ≤ 4
            · simp [h2, h4, hu] at hj
            · by_cases h6 : j.val ≤ 6
              · simp [h2, h4, h6, hu] at hj
              · simp [h2, h4, h6, hu] at hj; omega)
      have hrng := countP_finRange_range (2 + t) 1 3 (by omega) (by omega)
      have h0lt : ¬ 0 < u.val := by omega
      have hu12 : ¬ (u.val = 1 ∨ u.val = 2) := by omega
      simp only [h0lt, hu12, ↓reduceIte]; omega
    · have hch := countP_finRange_le_of_sub
        (fun j : Fin (2 + t) => decide (0 < j.val ∧
          (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val))
        (fun j : Fin (2 + t) => decide (3 ≤ j.val ∧ j.val < 5))
        (fun j hj => by
          simp only [decide_eq_true_eq] at hj ⊢
          by_cases h2 : j.val ≤ 2; · simp [h2, hu] at hj
          by_cases h4 : j.val ≤ 4; · omega
          by_cases h6 : j.val ≤ 6; · simp [h2, h4, h6, hu] at hj
          simp [h2, h4, h6, hu] at hj; omega)
      have hrng := countP_finRange_range (2 + t) 3 5 (by omega) (by omega)
      have h0lt : 0 < u.val := by omega
      have hu12 : u.val = 1 ∨ u.val = 2 := Or.inl hu
      simp only [h0lt, hu12, ↓reduceIte]; omega
    · have hch := countP_finRange_le_of_sub
        (fun j : Fin (2 + t) => decide (0 < j.val ∧
          (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val))
        (fun j : Fin (2 + t) => decide (5 ≤ j.val ∧ j.val < 7))
        (fun j hj => by
          simp only [decide_eq_true_eq] at hj ⊢
          by_cases h2 : j.val ≤ 2; · simp [h2, hu] at hj
          by_cases h4 : j.val ≤ 4; · simp [h2, h4, hu] at hj
          by_cases h6 : j.val ≤ 6; · omega
          simp [h2, h4, h6, hu] at hj; omega)
      have hrng := countP_finRange_range (2 + t) 5 7 (by omega) (by omega)
      have h0lt : 0 < u.val := by omega
      have hu12 : u.val = 1 ∨ u.val = 2 := Or.inr hu
      simp only [h0lt, hu12, ↓reduceIte]; omega
    · have hch : (List.finRange (2 + t)).countP (fun j => decide (0 < j.val ∧
          (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val)) = 0 := by
        have h0 : (fun j : Fin (2 + t) => decide (0 < j.val ∧
            (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val)) =
            (fun _ => false) := by
          funext j
          by_cases h2 : j.val ≤ 2; · exact decide_eq_false (by simp [h2]; omega)
          by_cases h4 : j.val ≤ 4; · exact decide_eq_false (by simp [h2, h4]; omega)
          by_cases h6 : j.val ≤ 6; · exact decide_eq_false (by simp [h2, h4, h6]; omega)
          exact decide_eq_false (by simp [h2, h4, h6]; omega)
        rw [h0, countP_false]
      have hne12 : ¬ (u.val = 1 ∨ u.val = 2) := by omega
      simp only [hne12, ↓reduceIte]
      rw [hch]; split <;> omega
    · have hch : (List.finRange (2 + t)).countP (fun j => decide (0 < j.val ∧
          (if j.val ≤ 2 then 0 else if j.val ≤ 4 then 1 else if j.val ≤ 6 then 2 else j.val - 1) = u.val)) ≤ 1 := by
        apply countP_finRange_le_one (2 + t) (u.val + 1)
        intro j hj; simp only [decide_eq_true_eq] at hj
        by_cases h2 : j.val ≤ 2; · simp [h2] at hj; omega
        by_cases h4 : j.val ≤ 4; · simp [h2, h4] at hj; omega
        by_cases h6 : j.val ≤ 6; · simp [h2, h4, h6] at hj; omega
        simp [h2, h4, h6] at hj; omega
      have hne12 : ¬ (u.val = 1 ∨ u.val = 2) := by omega
      simp only [hne12, ↓reduceIte]
      split <;> omega

theorem spec_r1_A_counts (t : Nat) (ht5 : 5 ≤ t) :
    (spec_r1_A t ht5).n3 = 2 ∧ (spec_r1_A t ht5).n4 = t ∧
    (spec_r1_A t ht5).e33 = 0 ∧ (spec_r1_A t ht5).e34 = 6 ∧ (spec_r1_A t ht5).e44 = t - 5 := by
  have hn3 : (spec_r1_A t ht5).n3 = 2 := by
    unfold BranchSpec.n3 spec_r1_A
    have heq : (fun i : Fin (2 + t) => decide ((if i.val = 1 ∨ i.val = 2 then 3 else 4) = 3)) =
        (fun i : Fin (2 + t) => decide (1 ≤ i.val ∧ i.val < 3)) := by
      funext i; by_cases h12 : i.val = 1 ∨ i.val = 2 <;> simp [h12] <;> omega
    rw [heq, countP_finRange_range (2 + t) 1 3 (by omega) (by omega)]
  have hn4 : (spec_r1_A t ht5).n4 = t := by
    have hsum := (spec_r1_A t ht5).n3_add_n4
    have hb_eq : (spec_r1_A t ht5).b = 2 + t := rfl
    rw [hn3, hb_eq] at hsum
    omega
  have he33 : (spec_r1_A t ht5).e33 = 0 := by
    unfold BranchSpec.e33 spec_r1_A
    have h0 : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 3 ∧
          max (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 3) else false) = (fun _ => false) := by
      funext i
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h2 : i.val ≤ 2
      · have hgt0 : 0 < i.val := by omega
        have : i.val = 1 ∨ i.val = 2 := by omega
        simp [hgt0, h2, this]
      by_cases h4 : i.val ≤ 4
      · have hgt0 : 0 < i.val := by omega
        have : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, this]
      by_cases h6 : i.val ≤ 6
      · have hgt0 : 0 < i.val := by omega
        have : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, h6, this]
      have hgt0 : 0 < i.val := by omega
      have hi12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
      have hp23 : ¬ (i.val = 2 ∨ i.val = 3) := by omega
      simp [hgt0, h2, h4, h6, hi12, hp23]
    rw [h0, countP_false]
  have he34 : (spec_r1_A t ht5).e34 = 6 := by
    unfold BranchSpec.e34 spec_r1_A
    have heq : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 3 ∧
          max (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 4) else false) =
        (fun i : Fin (2 + t) => decide (1 ≤ i.val ∧ i.val < 7)) := by
      funext i
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h2 : i.val ≤ 2
      · have hgt0 : 0 < i.val := by omega
        have h12 : i.val = 1 ∨ i.val = 2 := by omega
        simp [hgt0, h2, h12]; omega
      by_cases h4 : i.val ≤ 4
      · have hgt0 : 0 < i.val := by omega
        have h12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, h12]; omega
      by_cases h6 : i.val ≤ 6
      · have hgt0 : 0 < i.val := by omega
        have h12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, h6, h12]; omega
      have hgt0 : 0 < i.val := by omega
      have hi12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
      have hp23 : ¬ (i.val = 2 ∨ i.val = 3) := by omega
      simp [hgt0, h2, h4, h6, hi12, hp23]; omega
    rw [heq, countP_finRange_range (2 + t) 1 7 (by omega) (by omega)]
  have he44 : (spec_r1_A t ht5).e44 = t - 5 := by
    unfold BranchSpec.e44 spec_r1_A
    have heq : (fun i : Fin (2 + t) => if h : 0 < i.val then
        decide (min (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 4 ∧
          max (if (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 1 ∨
            (if i.val ≤ 2 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 6 then 2 else i.val - 1) = 2 then 3 else 4)
          (if i.val = 1 ∨ i.val = 2 then 3 else 4) = 4) else false) =
        (fun i : Fin (2 + t) => decide (7 ≤ i.val ∧ i.val < 2 + t)) := by
      funext i; have := i.isLt
      by_cases h0 : i.val = 0; · simp [h0]
      by_cases h2 : i.val ≤ 2
      · have hgt0 : 0 < i.val := by omega
        have h12 : i.val = 1 ∨ i.val = 2 := by omega
        simp [hgt0, h2, h12]; omega
      by_cases h4 : i.val ≤ 4
      · have hgt0 : 0 < i.val := by omega
        have h12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, h12]; omega
      by_cases h6 : i.val ≤ 6
      · have hgt0 : 0 < i.val := by omega
        have h12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
        simp [hgt0, h2, h4, h6, h12]; omega
      have hgt0 : 0 < i.val := by omega
      have hi12 : ¬ (i.val = 1 ∨ i.val = 2) := by omega
      have hp23 : ¬ (i.val = 2 ∨ i.val = 3) := by omega
      simp [hgt0, h2, h4, h6, hi12, hp23]; omega
    rw [heq, countP_finRange_range (2 + t) 7 (2 + t) (by omega) (by omega)]; omega
  exact ⟨hn3, hn4, he33, he34, he44⟩

private theorem build_from_spec_opt (S : BranchSpec) (n k : Nat)
    (hk5 : 5 ≤ k) (hk_le : k + 1 ≤ n)
    (hn3 : S.n3 = optN3 k) (hn4 : S.n4 = optN4 k)
    (he33 : S.e33 = optE33 n k) (he34 : S.e34 = optE34 n k) (he44 : S.e44 = optE44 n k)
    (hl3 : 2 * S.e33 + S.e34 ≤ 3 * S.n3)
    (hl4 : S.e34 + 2 * S.e44 ≤ 4 * S.n4)
    (he_pos : 0 < n - k - 1 → 0 < S.e44 + S.e34 + S.e33) :
    ∃ G : SimpleGraph n, G.IsTree ∧ G.IsChemical ∧ G.segCount = k ∧ G.euRadVec = optEuRadVec n k := by
  have hp := optN34_props k (by omega)
  have htot : S.nTotal = k + 1 := by
    have h1 := S.nTotal_eq
    have h2 := hp.2.1
    omega
  have hdim : S.nTotal + (n - k - 1) = n := by omega
  obtain ⟨G, ht, hch, hseg, heu⟩ := S.exists_greedy_tree (n - k - 1) hl3 hl4 he_pos
  have hcp := castGraph_props hdim G
  have hseg' : (castGraph hdim G).segCount = k := by
    rw [hcp.2.2.1, hseg, hn3, hn4]
    have := hp.2.1; omega
  have hopt_eq : optEuRadVec n k = evalGreedyVec (optN3 k) (optN4 k) (optE33 n k) (optE34 n k) (optE44 n k) (n - k - 1) := by
    have hne1 : k ≠ 1 := by omega
    have hge3 : 3 ≤ k := by omega
    have hok : 3 ≤ k ∧ k + 1 ≤ n := ⟨hge3, hk_le⟩
    unfold optEuRadVec
    simp only [eq_true hok, ↓reduceDIte, eq_false hne1, ↓reduceIte]
    exact optDecomp_ge5_eq_greedy n k hk5 hk_le
  have heu' : (castGraph hdim G).euRadVec = optEuRadVec n k := by
    rw [hcp.2.2.2, heu, hn3, hn4, he33, he34, he44, ← hopt_eq]
  exact ⟨castGraph hdim G, hcp.1.mpr ht, hcp.2.1.mpr hch, hseg', heu'⟩

/-- **Sharpness Theorem for Open Problem (O1)**:
    Every feasible `(n, k)` pair (`k = 1, n ≥ 2` or `3 ≤ k, k + 1 ≤ n`) is
    realized by an explicit chemical tree achieving exact equality `EU(G) = EU*(n, k)`. -/
theorem optEuRadVec_achievable (n k : Nat)
    (hfeas : (k = 1 ∧ 2 ≤ n) ∨ (3 ≤ k ∧ k + 1 ≤ n)) :
    ∃ G : SimpleGraph n, G.IsTree ∧ G.IsChemical ∧ G.segCount = k ∧ G.euRadVec = optEuRadVec n k := by
  rcases hfeas with ⟨rfl, hn2⟩ | ⟨hk3, hk_le⟩
  · exact ⟨pathGraph n, pathGraph_k1_props hn2⟩
  · by_cases hk3_eq : k = 3
    · subst hk3_eq; exact exists_k3_tree n (by omega)
    · by_cases hk4_eq : k = 4
      · subst hk4_eq; exact exists_k4_tree n (by omega)
      · have hk5 : 5 ≤ k := by omega
        have hp := optN34_props k hk3
        have hle4 : ¬ (k ≤ 4) := by omega
        have hmod : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have h0 := hp.2.2.2.2.1 hk5 hm
          have hc := spec_r0_counts (optN4 k) h0.2
          have ho33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm]
          have ho34 : optE34 n k = 0 := by dsimp [optE34]; simp [hle4, hm]
          have ho44 : optE44 n k = optN4 k - 1 := by dsimp [optE44]; simp [hle4, hm]
          exact build_from_spec_opt (spec_r0 (optN4 k) h0.2) n k hk5 hk_le
            (by rw [hc.1, h0.1]) hc.2.1 (by rw [hc.2.2.1, ho33])
            (by rw [hc.2.2.2.1, ho34]) (by rw [hc.2.2.2.2, ho44])
            (by omega) (by omega) (by intro _; omega)
        · have h1 := hp.2.2.2.2.2.2 hk5 hm
          have h10 : (1 : Nat) ≠ 0 := by omega
          have h12 : (1 : Nat) ≠ 2 := by omega
          by_cases ht0 : optN4 k = 0
          · have hc := spec_r1_t0_counts
            have ho33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht0]
            have ho34 : optE34 n k = 0 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht0]
            have ho44 : optE44 n k = 0 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht0]
            exact build_from_spec_opt spec_r1_t0 n k hk5 hk_le
              (by rw [hc.1, h1]) (by rw [hc.2.1, ht0]) (by rw [hc.2.2.1, ho33])
              (by rw [hc.2.2.2.1, ho34]) (by rw [hc.2.2.2.2, ho44])
              (by omega) (by omega) (by intro _; omega)
          · have ht1 : 1 ≤ optN4 k := by omega
            by_cases ht4 : optN4 k ≤ 4
            · have hc := spec_r1_B_counts (optN4 k) ht1
              have hmin4 : min 4 (optN4 k) = optN4 k := Nat.min_eq_right ht4
              have hsub0 : optN4 k - optN4 k = 0 := Nat.sub_self _
              have ho33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4]
              have ho34 : optE34 n k = optN4 k := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4]
              have ho44 : optE44 n k = 0 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4]
              exact build_from_spec_opt (spec_r1_B (optN4 k) ht1) n k hk5 hk_le
                (by rw [hc.1, h1]) hc.2.1 (by rw [hc.2.2.1, ho33])
                (by rw [hc.2.2.2.1, hmin4, ho34]) (by rw [hc.2.2.2.2, hmin4, hsub0, ho44])
                (by omega) (by omega) (by intro _; omega)
            · have ht5 : 5 ≤ optN4 k := by omega
              by_cases hn2_a : n - k - 1 ≤ optN4 k - 5
              · have hc := spec_r1_A_counts (optN4 k) ht5
                have ho33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                have ho34 : optE34 n k = 6 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                have ho44 : optE44 n k = optN4 k - 5 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                exact build_from_spec_opt (spec_r1_A (optN4 k) ht5) n k hk5 hk_le
                  (by rw [hc.1, h1]) hc.2.1 (by rw [hc.2.2.1, ho33])
                  (by rw [hc.2.2.2.1, ho34]) (by rw [hc.2.2.2.2, ho44])
                  (by omega) (by omega) (by intro _; omega)
              · have hc := spec_r1_B_counts (optN4 k) ht1
                have hmin4 : min 4 (optN4 k) = 4 := Nat.min_eq_left (by omega)
                have ho33 : optE33 n k = 1 := by dsimp [optE33]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                have ho34 : optE34 n k = 4 := by dsimp [optE34]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                have ho44 : optE44 n k = optN4 k - 4 := by dsimp [optE44]; simp [hle4, hm, h10, h12, ht4, hn2_a]
                exact build_from_spec_opt (spec_r1_B (optN4 k) ht1) n k hk5 hk_le
                  (by rw [hc.1, h1]) hc.2.1 (by rw [hc.2.2.1, ho33])
                  (by rw [hc.2.2.2.1, hmin4, ho34]) (by rw [hc.2.2.2.2, hmin4, ho44])
                  (by omega) (by omega) (by intro _; omega)
        · have h2 := hp.2.2.2.2.2.1 hk5 hm
          have h20 : (2 : Nat) ≠ 0 := by omega
          have hc := spec_r2_counts (optN4 k) h2.2
          have ho33 : optE33 n k = 0 := by dsimp [optE33]; simp [hle4, hm, h20]
          have ho34 : optE34 n k = min 3 (optN4 k) := by dsimp [optE34]; simp [hle4, hm, h20]
          have ho44 : optE44 n k = optN4 k - min 3 (optN4 k) := by dsimp [optE44]; simp [hle4, hm, h20]
          exact build_from_spec_opt (spec_r2 (optN4 k) h2.2) n k hk5 hk_le
            (by rw [hc.1, h2.1]) hc.2.1 (by rw [hc.2.2.1, ho33])
            (by rw [hc.2.2.2.1, ho34]) (by rw [hc.2.2.2.2, ho44])
            (by omega) (by omega) (by intro _; have := Nat.min_le_right 3 (optN4 k); omega)

private theorem deltaOfPair_33 (x y : Nat) (h1 : min x y = 3) (h2 : max x y = 3) :
    deltaOfPair x y = delta33 := by
  simp [deltaOfPair, h1, h2]

private theorem deltaOfPair_34 (x y : Nat) (h1 : min x y = 3) (h2 : max x y = 4) :
    deltaOfPair x y = delta34 := by
  simp [deltaOfPair, h1, h2]

private theorem deltaOfPair_44 (x y : Nat) (h1 : min x y = 4) (h2 : max x y = 4) :
    deltaOfPair x y = delta44 := by
  simp [deltaOfPair, h1, h2]

private theorem tieWitness_from_specs (SA SB : BranchSpec)
    (hcA : SA.n3 = 2 ∧ SA.n4 = 5 ∧ SA.e33 = 0 ∧ SA.e34 = 6 ∧ SA.e44 = 0)
    (hcB : SB.n3 = 2 ∧ SB.n4 = 5 ∧ SB.e33 = 1 ∧ SB.e34 = 4 ∧ SB.e44 = 1)
    (h01 : (0, 1) ∈ SB.branchEdgesWith 3 3)
    (hd0_B : SB.targetDeg ⟨0, by have := (SB.branchEdgesWith_props 3 3 (by omega) (by omega) (by omega)).2 (0, 1) h01; omega⟩ = 3)
    (hd1_B : SB.targetDeg ⟨1, by have := (SB.branchEdgesWith_props 3 3 (by omega) (by omega) (by omega)).2 (0, 1) h01; omega⟩ = 3) :
    ∃ (G_A G_B : SimpleGraph 27),
      G_A.IsTree ∧ G_A.IsChemical ∧ G_A.segCount = 20 ∧ G_A.euRadVec = optEuRadVec 27 20 ∧
      G_B.IsTree ∧ G_B.IsChemical ∧ G_B.segCount = 20 ∧ G_B.euRadVec = optEuRadVec 27 20 ∧
      (∃ w u v : Fin 27, u ≠ v ∧ G_B.deg w = 2 ∧ G_B.deg u = 3 ∧ G_B.deg v = 3 ∧
        G_B.adj w u = true ∧ G_B.adj w v = true) ∧
      ¬ (∃ w u v : Fin 27, u ≠ v ∧ G_A.deg w = 2 ∧ G_A.deg u = 3 ∧ G_A.deg v = 3 ∧
        G_A.adj w u = true ∧ G_A.adj w v = true) := by
  have hspA := SA.skelGraph_props
  have hspB := SB.skelGraph_props
  have hnTA : SA.nTotal = 21 := by rw [SA.nTotal_eq, hcA.1, hcA.2.1]
  have hnTB : SB.nTotal = 21 := by rw [SB.nTotal_eq, hcB.1, hcB.2.1]
  let LA := SA.branchEdgesWith 3 4
  let LB := SB.branchEdgesWith 4 4 ++ SB.branchEdgesWith 3 4 ++ SB.branchEdgesWith 3 3
  have hpA34 := SA.branchEdgesWith_props 3 4 (by omega) (by omega) (by omega)
  have hpB44 := SB.branchEdgesWith_props 4 4 (by omega) (by omega) (by omega)
  have hpB34 := SB.branchEdgesWith_props 3 4 (by omega) (by omega) (by omega)
  have hpB33 := SB.branchEdgesWith_props 3 3 (by omega) (by omega) (by omega)
  have hlenLA : LA.length = 6 := by
    dsimp only [LA, BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
    exact hcA.2.2.2.1
  have hlenLB : LB.length = 6 := by
    have h44 : (SB.branchEdgesWith 4 4).length = 1 := by
      dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
      exact hcB.2.2.2.2
    have h34 : (SB.branchEdgesWith 3 4).length = 4 := by
      dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
      exact hcB.2.2.2.1
    have h33 : (SB.branchEdgesWith 3 3).length = 1 := by
      dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
      exact hcB.2.2.1
    simp only [LB, List.length_append, h44, h34, h33]
  have hndLB : LB.Nodup := by
    have hdisj1 : ∀ q, q ∈ SB.branchEdgesWith 4 4 → q ∉ SB.branchEdgesWith 3 4 := by
      intro q h1 h2
      rcases hpB44.2 q h1 with ⟨_, _, a1, b1, _, hm1, _⟩
      rcases hpB34.2 q h2 with ⟨_, _, a2, b2, _, hm2, _⟩
      have he1 : (⟨q.1, a1⟩ : Fin SB.nTotal) = ⟨q.1, a2⟩ := rfl
      have he2 : (⟨q.2, b1⟩ : Fin SB.nTotal) = ⟨q.2, b2⟩ := rfl
      rw [he1, he2] at hm1
      omega
    have hnd12 := nodup_append_disjoint _ _ hpB44.1 hpB34.1 hdisj1
    have hdisj2 : ∀ q, q ∈ SB.branchEdgesWith 4 4 ++ SB.branchEdgesWith 3 4 → q ∉ SB.branchEdgesWith 3 3 := by
      intro q h1 h2
      rcases hpB33.2 q h2 with ⟨_, _, a2, b2, _, _, hm2⟩
      rw [List.mem_append] at h1
      rcases h1 with h44 | h34
      · rcases hpB44.2 q h44 with ⟨_, _, a1, b1, _, _, hm1⟩
        have he1 : (⟨q.1, a1⟩ : Fin SB.nTotal) = ⟨q.1, a2⟩ := rfl
        have he2 : (⟨q.2, b1⟩ : Fin SB.nTotal) = ⟨q.2, b2⟩ := rfl
        rw [he1, he2] at hm1; omega
      · rcases hpB34.2 q h34 with ⟨_, _, a1, b1, _, _, hm1⟩
        have he1 : (⟨q.1, a1⟩ : Fin SB.nTotal) = ⟨q.1, a2⟩ := rfl
        have he2 : (⟨q.2, b1⟩ : Fin SB.nTotal) = ⟨q.2, b2⟩ := rfl
        rw [he1, he2] at hm1; omega
    exact nodup_append_disjoint _ _ hnd12 hpB33.1 hdisj2
  have hvalLA : ∀ q ∈ LA, q.1 < q.2 ∧ q.2 < SA.nTotal ∧
      (∃ h1 : q.1 < SA.nTotal, ∃ h2 : q.2 < SA.nTotal, SA.skelGraph.adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ = true ∧
        ((min (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 4 ∧
          max (SA.skelGraph.deg ⟨q.1, h1⟩) (SA.skelGraph.deg ⟨q.2, h2⟩) = 4))) := by
    intro q hq
    rcases hpA34.2 q hq with ⟨h12, _, a1, b1, hadj, hmin, hmax⟩
    exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inr (Or.inl ⟨hmin, hmax⟩)))⟩
  have hvalLB : ∀ q ∈ LB, q.1 < q.2 ∧ q.2 < SB.nTotal ∧
      (∃ h1 : q.1 < SB.nTotal, ∃ h2 : q.2 < SB.nTotal, SB.skelGraph.adj ⟨q.1, h1⟩ ⟨q.2, h2⟩ = true ∧
        ((min (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 1 ∧
          max (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 3) ∨
         (min (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 3 ∧
          max (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 4) ∨
         (min (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 4 ∧
          max (SB.skelGraph.deg ⟨q.1, h1⟩) (SB.skelGraph.deg ⟨q.2, h2⟩) = 4))) := by
    intro q hq
    simp only [LB, List.mem_append] at hq
    rcases hq with (hq44 | hq34) | hq33
    · rcases hpB44.2 q hq44 with ⟨h12, _, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inr (Or.inr ⟨hmin, hmax⟩)))⟩
    · rcases hpB34.2 q hq34 with ⟨h12, _, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inr (Or.inl ⟨hmin, hmax⟩)))⟩
    · rcases hpB33.2 q hq33 with ⟨h12, _, a1, b1, hadj, hmin, hmax⟩
      exact ⟨h12, b1, a1, b1, hadj, Or.inr (Or.inr (Or.inl ⟨hmin, hmax⟩))⟩
  let GA := subdividePairs SA.skelGraph (by omega) LA
  let GB := subdividePairs SB.skelGraph (by omega) LB
  have hsubA := subdividePairs_props SA.skelGraph (by omega) hspA.1 hspA.2.2.1 hspA.2.1 LA hpA34.1 hvalLA
  have hsubB := subdividePairs_props SB.skelGraph (by omega) hspB.1 hspB.2.2.1 hspB.2.1 LB hndLB hvalLB
  have hdimA : SA.nTotal + LA.length = 27 := by omega
  have hdimB : SB.nTotal + LB.length = 27 := by omega
  have hopt_eq : optEuRadVec 27 20 = evalGreedyVec 2 5 1 4 1 6 := by
    have h := optDecomp_ge5_eq_greedy 27 20 (by omega) (by omega)
    unfold optEuRadVec
    have hok : 3 ≤ 20 ∧ 20 + 1 ≤ 27 := by omega
    have hne1 : (20 : Nat) ≠ 1 := by omega
    simp only [eq_true hok, ↓reduceDIte, eq_false hne1, ↓reduceIte]
    exact h
  have htie : evalGreedyVec 2 5 0 6 0 6 = evalGreedyVec 2 5 1 4 1 6 := by decide
  have heuA : GA.euRadVec = optEuRadVec 27 20 := by
    let fA : Nat × Nat → RadVec := fun q =>
      if h : q.1 < SA.nTotal ∧ q.2 < SA.nTotal then
        RadVec.add (deltaOfPair (SA.skelGraph.deg ⟨q.1, h.1⟩) (SA.skelGraph.deg ⟨q.2, h.2⟩)) (euBasis 2 2)
      else RadVec.zero
    have hsumA : sumRadVec LA fA = RadVec.smul (6 : Int) (RadVec.add delta34 (euBasis 2 2)) := by
      rw [sumRadVec_congr LA fA (fun _ => RadVec.add delta34 (euBasis 2 2)) (fun q hq => by
        rcases hpA34.2 q hq with ⟨_, _, a1, b1, _, hmin, hmax⟩
        dsimp only [fA]
        simp only [a1, b1, and_self, ↓reduceDIte]
        exact congrArg (fun v => RadVec.add v (euBasis 2 2)) (deltaOfPair_34 _ _ hmin hmax))]
      rw [sumRadVec_const, hlenLA]; rfl
    have h1 := hsubA.2.2.2.2.2.2.2
    change GA.euRadVec = RadVec.add SA.skelGraph.euRadVec (sumRadVec LA fA) at h1
    rw [h1, hspA.2.2.2.2.2.2.2.2.2.2, hsumA, hcA.1, hcA.2.1, hcA.2.2.1, hcA.2.2.2.1, hcA.2.2.2.2]
    rw [hopt_eq, ← htie]
    rw [show evalGreedyVec 2 5 0 6 0 6 =
        RadVec.add (baseBranchVec 2 5 0 6 0 0) (RadVec.smul (6 : Int) (RadVec.add delta34 (euBasis 2 2))) from by decide]
  have heuB : GB.euRadVec = optEuRadVec 27 20 := by
    let fB : Nat × Nat → RadVec := fun q =>
      if h : q.1 < SB.nTotal ∧ q.2 < SB.nTotal then
        RadVec.add (deltaOfPair (SB.skelGraph.deg ⟨q.1, h.1⟩) (SB.skelGraph.deg ⟨q.2, h.2⟩)) (euBasis 2 2)
      else RadVec.zero
    have hsum44 : sumRadVec (SB.branchEdgesWith 4 4) fB = RadVec.smul (1 : Int) (RadVec.add delta44 (euBasis 2 2)) := by
      rw [sumRadVec_congr (SB.branchEdgesWith 4 4) fB (fun _ => RadVec.add delta44 (euBasis 2 2)) (fun q hq => by
        rcases hpB44.2 q hq with ⟨_, _, a1, b1, _, hmin, hmax⟩
        dsimp only [fB]
        simp only [a1, b1, and_self, ↓reduceDIte]
        exact congrArg (fun v => RadVec.add v (euBasis 2 2)) (deltaOfPair_44 _ _ hmin hmax))]
      rw [sumRadVec_const]
      have h44 : (SB.branchEdgesWith 4 4).length = 1 := by
        dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
        exact hcB.2.2.2.2
      rw [h44]; rfl
    have hsum34 : sumRadVec (SB.branchEdgesWith 3 4) fB = RadVec.smul (4 : Int) (RadVec.add delta34 (euBasis 2 2)) := by
      rw [sumRadVec_congr (SB.branchEdgesWith 3 4) fB (fun _ => RadVec.add delta34 (euBasis 2 2)) (fun q hq => by
        rcases hpB34.2 q hq with ⟨_, _, a1, b1, _, hmin, hmax⟩
        dsimp only [fB]
        simp only [a1, b1, and_self, ↓reduceDIte]
        exact congrArg (fun v => RadVec.add v (euBasis 2 2)) (deltaOfPair_34 _ _ hmin hmax))]
      rw [sumRadVec_const]
      have h34 : (SB.branchEdgesWith 3 4).length = 4 := by
        dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
        exact hcB.2.2.2.1
      rw [h34]; rfl
    have hsum33 : sumRadVec (SB.branchEdgesWith 3 3) fB = RadVec.smul (1 : Int) (RadVec.add delta33 (euBasis 2 2)) := by
      rw [sumRadVec_congr (SB.branchEdgesWith 3 3) fB (fun _ => RadVec.add delta33 (euBasis 2 2)) (fun q hq => by
        rcases hpB33.2 q hq with ⟨_, _, a1, b1, _, hmin, hmax⟩
        dsimp only [fB]
        simp only [a1, b1, and_self, ↓reduceDIte]
        exact congrArg (fun v => RadVec.add v (euBasis 2 2)) (deltaOfPair_33 _ _ hmin hmax))]
      rw [sumRadVec_const]
      have h33 : (SB.branchEdgesWith 3 3).length = 1 := by
        dsimp only [BranchSpec.branchEdgesWith]; rw [List.length_map, filter_length_eq_countP]
        exact hcB.2.2.1
      rw [h33]; rfl
    have hsumB : sumRadVec LB fB =
        RadVec.add (RadVec.smul 1 (RadVec.add delta44 (euBasis 2 2))) (
        RadVec.add (RadVec.smul 4 (RadVec.add delta34 (euBasis 2 2)))
                   (RadVec.smul 1 (RadVec.add delta33 (euBasis 2 2)))) := by
      simp only [LB, sumRadVec_append, hsum44, hsum34, hsum33, radVec_add_assoc]
    have h1 := hsubB.2.2.2.2.2.2.2
    change GB.euRadVec = RadVec.add SB.skelGraph.euRadVec (sumRadVec LB fB) at h1
    rw [h1, hspB.2.2.2.2.2.2.2.2.2.2, hsumB, hcB.1, hcB.2.1, hcB.2.2.1, hcB.2.2.2.1, hcB.2.2.2.2]
    rw [hopt_eq]
    rw [show evalGreedyVec 2 5 1 4 1 6 =
        RadVec.add (baseBranchVec 2 5 1 4 1 0)
          (RadVec.add (RadVec.smul 1 (RadVec.add delta44 (euBasis 2 2))) (
           RadVec.add (RadVec.smul 4 (RadVec.add delta34 (euBasis 2 2)))
                      (RadVec.smul 1 (RadVec.add delta33 (euBasis 2 2))))) from by decide]
  have hcpA := castGraph_props hdimA GA
  have hcpB := castGraph_props hdimB GB
  have hwitB : ∃ w u v : Fin 27, u ≠ v ∧
      (castGraph hdimB GB).deg w = 2 ∧ (castGraph hdimB GB).deg u = 3 ∧ (castGraph hdimB GB).deg v = 3 ∧
      (castGraph hdimB GB).adj w u = true ∧ (castGraph hdimB GB).adj w v = true := by
    have h01_mem : (0, 1) ∈ LB := by
      simp only [LB, List.mem_append]; right; exact h01
    obtain ⟨w, _, hdw, ⟨h1, hadj1⟩, ⟨h2, hadj2⟩⟩ :=
      subdividePairs_deg2_witness SB.skelGraph (by omega) hspB.1 hspB.2.2.1 hspB.2.1 LB hndLB hvalLB (0, 1) h01_mem
    have hu0 : (0 : Nat) < SB.nTotal := by omega
    have hu1 : (1 : Nat) < SB.nTotal := by omega
    have hb0 : (0 : Nat) < SB.b := by have := hpB33.2 (0, 1) h01; omega
    have hb1 : (1 : Nat) < SB.b := by have := hpB33.2 (0, 1) h01; omega
    have hd0 : GB.deg ⟨0, h1⟩ = 3 := by
      have heq : (⟨0, h1⟩ : Fin (SB.nTotal + LB.length)) = ⟨(⟨0, hu0⟩ : Fin SB.nTotal).val, by omega⟩ := Fin.ext rfl
      rw [heq, hsubB.2.2.2.2.1 ⟨0, hu0⟩]
      have heq2 : (⟨0, hu0⟩ : Fin SB.nTotal) = ⟨(⟨0, hb0⟩ : Fin SB.b).val, by unfold BranchSpec.nTotal; dsimp only; omega⟩ := Fin.ext rfl
      rw [heq2, SB.skelGraph_deg_internal]
      exact hd0_B
    have hd1 : GB.deg ⟨1, h2⟩ = 3 := by
      have heq : (⟨1, h2⟩ : Fin (SB.nTotal + LB.length)) = ⟨(⟨1, hu1⟩ : Fin SB.nTotal).val, by omega⟩ := Fin.ext rfl
      rw [heq, hsubB.2.2.2.2.1 ⟨1, hu1⟩]
      have heq2 : (⟨1, hu1⟩ : Fin SB.nTotal) = ⟨(⟨1, hb1⟩ : Fin SB.b).val, by unfold BranchSpec.nTotal; dsimp only; omega⟩ := Fin.ext rfl
      rw [heq2, SB.skelGraph_deg_internal]
      exact hd1_B
    let wc : Fin 27 := ⟨w.val, by omega⟩
    let uc : Fin 27 := ⟨0, by omega⟩
    let vc : Fin 27 := ⟨1, by omega⟩
    refine ⟨wc, uc, vc, by intro h; have := congrArg Fin.val h; simp [uc, vc] at this, ?_, ?_, ?_, ?_, ?_⟩
    · have hwc : wc = ⟨w.val, by omega⟩ := rfl
      rw [hwc, castGraph_deg hdimB GB w]; exact hdw
    · have huc : uc = ⟨(⟨0, h1⟩ : Fin (SB.nTotal + LB.length)).val, by omega⟩ := rfl
      rw [huc, castGraph_deg hdimB GB ⟨0, h1⟩]; exact hd0
    · have hvc : vc = ⟨(⟨1, h2⟩ : Fin (SB.nTotal + LB.length)).val, by omega⟩ := rfl
      rw [hvc, castGraph_deg hdimB GB ⟨1, h2⟩]; exact hd1
    · have hwc : wc = ⟨w.val, by omega⟩ := rfl
      have huc : uc = ⟨(⟨0, h1⟩ : Fin (SB.nTotal + LB.length)).val, by omega⟩ := rfl
      rw [hwc, huc, castGraph_adj hdimB GB w ⟨0, h1⟩]; exact hadj1
    · have hwc : wc = ⟨w.val, by omega⟩ := rfl
      have hvc : vc = ⟨(⟨1, h2⟩ : Fin (SB.nTotal + LB.length)).val, by omega⟩ := rfl
      rw [hwc, hvc, castGraph_adj hdimB GB w ⟨1, h2⟩]; exact hadj2
  have hnoA : ¬ ∃ w u v : Fin 27, u ≠ v ∧
      (castGraph hdimA GA).deg w = 2 ∧ (castGraph hdimA GA).deg u = 3 ∧ (castGraph hdimA GA).deg v = 3 ∧
      (castGraph hdimA GA).adj w u = true ∧ (castGraph hdimA GA).adj w v = true := by
    rintro ⟨w, u, v, huv, hdw, hdu, hdv, hwu, hwv⟩
    have hno2A : ∀ z : Fin SA.nTotal, SA.skelGraph.deg z ≠ 2 := by
      intro z
      by_cases hzb : z.val < SA.b
      · have heq : z = ⟨(⟨z.val, hzb⟩ : Fin SA.b).val, by unfold BranchSpec.nTotal; omega⟩ := Fin.ext rfl
        rw [heq, SA.skelGraph_deg_internal]
        rcases SA.htd_range ⟨z.val, hzb⟩ with h3 | h4 <;> omega
      · have hzl : z.val - SA.b < SA.leafTargets.length := by have := z.isLt; unfold BranchSpec.nTotal at this; omega
        have heq : z = ⟨SA.b + (⟨z.val - SA.b, hzl⟩ : Fin SA.leafTargets.length).val, by unfold BranchSpec.nTotal; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, SA.skelGraph_deg_leaf]
        omega
    let w' : Fin (SA.nTotal + LA.length) := ⟨w.val, by omega⟩
    let u' : Fin (SA.nTotal + LA.length) := ⟨u.val, by omega⟩
    let v' : Fin (SA.nTotal + LA.length) := ⟨v.val, by omega⟩
    have hw_eq : w = ⟨w'.val, by omega⟩ := Fin.ext rfl
    have hu_eq : u = ⟨u'.val, by omega⟩ := Fin.ext rfl
    have hv_eq : v = ⟨v'.val, by omega⟩ := Fin.ext rfl
    have hdw' : GA.deg w' = 2 := by rw [← castGraph_deg hdimA GA w', ← hw_eq]; exact hdw
    have hdu' : GA.deg u' = 3 := by rw [← castGraph_deg hdimA GA u', ← hu_eq]; exact hdu
    have hdv' : GA.deg v' = 3 := by rw [← castGraph_deg hdimA GA v', ← hv_eq]; exact hdv
    have hwu' : GA.adj w' u' = true := by rw [← castGraph_adj hdimA GA w' u', ← hw_eq, ← hu_eq]; exact hwu
    have hwv' : GA.adj w' v' = true := by rw [← castGraph_adj hdimA GA w' v', ← hw_eq, ← hv_eq]; exact hwv
    obtain ⟨p, hp_mem, hnbr⟩ :=
      subdividePairs_deg2_nbrs SA.skelGraph (by omega) hspA.1 hspA.2.2.1 hspA.2.1 hno2A LA hpA34.1 hvalLA w' hdw'
    have hu_in := hnbr u' hwu'
    have hv_in := hnbr v' hwv'
    have huv_val : u'.val ≠ v'.val := fun h => huv (Fin.ext h)
    rcases hpA34.2 p hp_mem with ⟨_, _, a1, b1, _, hmin, hmax⟩
    have hda : GA.deg ⟨p.1, by omega⟩ = SA.skelGraph.deg ⟨p.1, a1⟩ := by
      have heq : (⟨p.1, by omega⟩ : Fin (SA.nTotal + LA.length)) = ⟨(⟨p.1, a1⟩ : Fin SA.nTotal).val, by omega⟩ := Fin.ext rfl
      rw [heq, hsubA.2.2.2.2.1 ⟨p.1, a1⟩]
    have hdb : GA.deg ⟨p.2, by omega⟩ = SA.skelGraph.deg ⟨p.2, b1⟩ := by
      have heq : (⟨p.2, by omega⟩ : Fin (SA.nTotal + LA.length)) = ⟨(⟨p.2, b1⟩ : Fin SA.nTotal).val, by omega⟩ := Fin.ext rfl
      rw [heq, hsubA.2.2.2.2.1 ⟨p.2, b1⟩]
    have hdp13 : GA.deg ⟨p.1, by omega⟩ = 3 := by
      rcases hu_in with hu1 | hu2
      · have heq : (⟨p.1, by omega⟩ : Fin (SA.nTotal + LA.length)) = u' := Fin.ext hu1.symm
        rw [heq, hdu']
      · rcases hv_in with hv1 | hv2
        · have heq : (⟨p.1, by omega⟩ : Fin (SA.nTotal + LA.length)) = v' := Fin.ext hv1.symm
          rw [heq, hdv']
        · exfalso; apply huv_val; omega
    have hdp23 : GA.deg ⟨p.2, by omega⟩ = 3 := by
      rcases hu_in with hu1 | hu2
      · rcases hv_in with hv1 | hv2
        · exfalso; apply huv_val; omega
        · have heq : (⟨p.2, by omega⟩ : Fin (SA.nTotal + LA.length)) = v' := Fin.ext hv2.symm
          rw [heq, hdv']
      · have heq : (⟨p.2, by omega⟩ : Fin (SA.nTotal + LA.length)) = u' := Fin.ext hu2.symm
        rw [heq, hdu']
    omega
  refine ⟨castGraph hdimA GA, castGraph hdimB GB,
          hcpA.1.mpr hsubA.1, hcpA.2.1.mpr hsubA.2.1, ?_, ?_,
          hcpB.1.mpr hsubB.1, hcpB.2.1.mpr hsubB.2.1, ?_, ?_, hwitB, hnoA⟩
  · rw [hcpA.2.2.1, hsubA.2.2.2.1, hspA.2.2.2.2.2.2.1, hcA.1, hcA.2.1]
  · rw [hcpA.2.2.2, heuA]
  · rw [hcpB.2.2.1, hsubB.2.2.2.1, hspB.2.2.2.2.2.2.1, hcB.1, hcB.2.1]
  · rw [hcpB.2.2.2, heuB]

/-- **Non-uniqueness Tie Witness (`k = 20, n = 27, t = 5, n2 = 6`)**:
    Two non-isomorphic optimal chemical trees of order 27 and segment number 20:
    `G_A` built from Skeleton A `(e33, e34, e44) = (0, 6, 0)` and `G_B` built from Skeleton B `(1, 4, 1)`.
    Both achieve the exact optimal `optEuRadVec 27 20` (and have identical edge-type counts `m_{i,j}`),
    yet they are provably non-isomorphic: `G_B` contains a degree-2 vertex adjacent to two distinct
    degree-3 vertices (the subdivided `(3, 3)` edge), whereas `G_A` contains none. -/
theorem tieWitness_k20_n27 :
    ∃ (G_A G_B : SimpleGraph 27),
      G_A.IsTree ∧ G_A.IsChemical ∧ G_A.segCount = 20 ∧ G_A.euRadVec = optEuRadVec 27 20 ∧
      G_B.IsTree ∧ G_B.IsChemical ∧ G_B.segCount = 20 ∧ G_B.euRadVec = optEuRadVec 27 20 ∧
      (∃ w u v : Fin 27, u ≠ v ∧ G_B.deg w = 2 ∧ G_B.deg u = 3 ∧ G_B.deg v = 3 ∧
        G_B.adj w u = true ∧ G_B.adj w v = true) ∧
      ¬ (∃ w u v : Fin 27, u ≠ v ∧ G_A.deg w = 2 ∧ G_A.deg u = 3 ∧ G_A.deg v = 3 ∧
        G_A.adj w u = true ∧ G_A.adj w v = true) := by
  have hcA := spec_r1_A_counts 5 (by omega)
  have hcB := spec_r1_B_counts 5 (by omega)
  have hm45 : min 4 5 = 4 := rfl
  have hcB' : (spec_r1_B 5 (by omega)).n3 = 2 ∧ (spec_r1_B 5 (by omega)).n4 = 5 ∧
      (spec_r1_B 5 (by omega)).e33 = 1 ∧ (spec_r1_B 5 (by omega)).e34 = 4 ∧
      (spec_r1_B 5 (by omega)).e44 = 1 := by
    refine ⟨hcB.1, hcB.2.1, hcB.2.2.1, ?_, ?_⟩
    · rw [hcB.2.2.2.1, hm45]
    · rw [hcB.2.2.2.2, hm45]
  have h01 : (0, 1) ∈ (spec_r1_B 5 (by omega)).branchEdgesWith 3 3 := by
    rw [BranchSpec.branchEdgesWith, mem_map_filter]
    refine ⟨⟨1, by dsimp [spec_r1_B]; omega⟩, List.mem_finRange _, ?_, ?_⟩
    · dsimp [spec_r1_B]; decide
    · dsimp [spec_r1_B]
  exact tieWitness_from_specs (spec_r1_A 5 (by omega)) (spec_r1_B 5 (by omega)) hcA hcB' h01
    (by dsimp [spec_r1_B]) (by dsimp [spec_r1_B])

/-! ## Section 4: Chemical `k`-Cyclic Minimization LP and Concrete Witnesses -/

def baseKCyclicVec (n k : Nat) : RadVec :=
  RadVec.add (RadVec.smul (n : Int) ⟨-18, 0, 0, 12, 0, 0⟩)
             (RadVec.smul ((k : Int) - 1) ⟨90, 0, 0, -24, 0, 0⟩)

/-- **Exact `6 * EU(G)` Linear Programming Identity for Chemical `k`-Cyclic Graphs**:
    For every chemical simple graph `G` of order `n ≥ 1` with no isolated vertices and
    `e + 1 = n + k` edges (cyclomatic number `k`), `6 * EU(G)` eliminates `m_{2,3}` and `m_{3,3}`
    into the exact linear combination of `(n, k - 1)`, `m_{2,2}`, and the 7 non-negative penalty
    terms `m_{1,1}, m_{1,2}, m_{1,3}, m_{1,4}, m_{2,4}, m_{3,4}, m_{4,4}`. -/
theorem six_mul_kcyclic_lp_eq {n : Nat} (G : SimpleGraph n) (k : Nat)
    (hn1 : 1 ≤ n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical)
    (hke : G.edgeCount + 1 = n + k) :
    RadVec.smul 6 G.euRadVec =
      RadVec.add (baseKCyclicVec n k)
        (RadVec.add (RadVec.smul (G.edgeTypeCount 2 2 : Int) kc22) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 1 1 : Int) kc11) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 1 2 : Int) kc12) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 1 3 : Int) kc13) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 1 4 : Int) kc14) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 2 4 : Int) kc24) (
         RadVec.add (RadVec.smul (G.edgeTypeCount 3 4 : Int) kc34)
                    (RadVec.smul (G.edgeTypeCount 4 4 : Int) kc44)))))))) := by
  have hdp := G.deg_partition hiso hchem
  have hec := G.edgeCount_eq_sum_types hiso hchem
  have hd1 := G.deg1_type_eq hiso hchem
  have hd2 := G.deg2_type_eq hiso hchem
  have hd3 := G.deg3_type_eq hiso hchem
  have hd4 := G.deg4_type_eq hiso hchem
  rw [G.euRadVec_eq_counts hiso hchem]
  unfold baseKCyclicVec kc22 kc11 kc12 kc13 kc14 kc24 kc34 kc44
  rw [euBasis_11, euBasis_12, euBasis_13, euBasis_14, euBasis_22,
      euBasis_23, euBasis_24, euBasis_33, euBasis_34, euBasis_44]
  unfold RadVec.add RadVec.smul
  apply radVec_ext <;> simp only <;> omega

section KCyclicBound

open OCR

private theorem sum_seven_nonneg {R : Type} [O : OrderedCommRing R]
    {a b c d e f g : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    0 ≤ a + (b + (c + (d + (e + (f + g))))) :=
  add_nonneg_r ha (add_nonneg_r hb (add_nonneg_r hc (add_nonneg_r hd (add_nonneg_r he (add_nonneg_r hf hg)))))

private theorem sum_seven_nonneg_eq_zero {R : Type} [O : OrderedCommRing R]
    {a b c d e f g : R}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hsum : a + (b + (c + (d + (e + (f + g))))) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  have hbcdefg : 0 ≤ b + (c + (d + (e + (f + g)))) :=
    add_nonneg_r hb (add_nonneg_r hc (add_nonneg_r hd (add_nonneg_r he (add_nonneg_r hf hg))))
  have p1 := sum_two_nonneg_eq_zero ha hbcdefg hsum
  have hcdefg : 0 ≤ c + (d + (e + (f + g))) :=
    add_nonneg_r hc (add_nonneg_r hd (add_nonneg_r he (add_nonneg_r hf hg)))
  have p2 := sum_two_nonneg_eq_zero hb hcdefg p1.2
  have hdefg : 0 ≤ d + (e + (f + g)) := add_nonneg_r hd (add_nonneg_r he (add_nonneg_r hf hg))
  have p3 := sum_two_nonneg_eq_zero hc hdefg p2.2
  have hefg : 0 ≤ e + (f + g) := add_nonneg_r he (add_nonneg_r hf hg)
  have p4 := sum_two_nonneg_eq_zero hd hefg p3.2
  have hfg : 0 ≤ f + g := add_nonneg_r hf hg
  have p5 := sum_two_nonneg_eq_zero he hfg p4.2
  have p6 := sum_two_nonneg_eq_zero hf hg p5.2
  exact ⟨p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p6.2⟩

private theorem eval_smul_six_lt {R : Type} [O : OrderedCommRing R] {a b : R} (h : a < b) :
    ofInt (R := R) 6 * a < ofInt (R := R) 6 * b := by
  have h6 : ofInt (R := R) 6 = 1 + (1 + (1 + (1 + (1 + 1)))) := by
    have hp : (0 : Int) ≤ 6 := by decide
    simp only [ofInt, hp, ↓reduceIte]
    change (((((0 + 1 + 1) + 1) + 1) + 1) + 1 : R) = _
    simp only [zero_add, add_assoc]
  have expand : ∀ x : R, (1 + (1 + (1 + (1 + (1 + 1))))) * x = x + (x + (x + (x + (x + x)))) := by
    intro x
    simp only [right_distrib, one_mul]
  rw [h6, expand a, expand b]
  exact add_lt_add h (add_lt_add h (add_lt_add h (add_lt_add h (add_lt_add h h))))

/-- **Exact Chemical `k`-Cyclic Minimization Lower Bound**:
    For every chemical graph `G` of order `n ≥ 1` with `G.HasNoIsolated` and `G.edgeCount + 1 = n + k`,
    `(baseKCyclicVec n k + m_{2,2} * kc22) ≤ 6 * EU(G)`, with equality **iff** all seven
    penalty multiplicities `m_{1,1}, m_{1,2}, m_{1,3}, m_{1,4}, m_{2,4}, m_{3,4}, m_{4,4}` vanish. -/
theorem kcyclic_lower_bound_lp {R : Type} [O : OrderedCommRing R] (M : RadModel R)
    {n : Nat} (G : SimpleGraph n) (k : Nat)
    (hn1 : 1 ≤ n) (hiso : G.HasNoIsolated) (hchem : G.IsChemical)
    (hke : G.edgeCount + 1 = n + k) :
    (RadVec.add (baseKCyclicVec n k) (RadVec.smul (G.edgeTypeCount 2 2 : Int) kc22)).eval M ≤
      (RadVec.smul 6 G.euRadVec).eval M ∧
    ((RadVec.add (baseKCyclicVec n k) (RadVec.smul (G.edgeTypeCount 2 2 : Int) kc22)).eval M =
      (RadVec.smul 6 G.euRadVec).eval M ↔
      G.edgeTypeCount 1 1 = 0 ∧ G.edgeTypeCount 1 2 = 0 ∧ G.edgeTypeCount 1 3 = 0 ∧
      G.edgeTypeCount 1 4 = 0 ∧ G.edgeTypeCount 2 4 = 0 ∧ G.edgeTypeCount 3 4 = 0 ∧
      G.edgeTypeCount 4 4 = 0) := by
  let lb := RadVec.add (baseKCyclicVec n k) (RadVec.smul (G.edgeTypeCount 2 2 : Int) kc22)
  let pen := RadVec.add (RadVec.smul (G.edgeTypeCount 1 1 : Int) kc11) (
             RadVec.add (RadVec.smul (G.edgeTypeCount 1 2 : Int) kc12) (
             RadVec.add (RadVec.smul (G.edgeTypeCount 1 3 : Int) kc13) (
             RadVec.add (RadVec.smul (G.edgeTypeCount 1 4 : Int) kc14) (
             RadVec.add (RadVec.smul (G.edgeTypeCount 2 4 : Int) kc24) (
             RadVec.add (RadVec.smul (G.edgeTypeCount 3 4 : Int) kc34)
                        (RadVec.smul (G.edgeTypeCount 4 4 : Int) kc44))))))
  have hvec : RadVec.sub (RadVec.smul 6 G.euRadVec) lb = pen := by
    rw [six_mul_kcyclic_lp_eq G k hn1 hiso hchem hke]
    dsimp only [lb, pen]
    cases baseKCyclicVec n k; cases kc22; cases kc11; cases kc12; cases kc13; cases kc14; cases kc24; cases kc34; cases kc44
    apply radVec_ext <;> simp only [RadVec.sub, RadVec.neg, RadVec.add, RadVec.smul] <;> omega
  have heval_diff : (RadVec.smul 6 G.euRadVec).eval M - lb.eval M = pen.eval M := by
    rw [← RadVec.eval_sub M, hvec]
  have h11 : (0 : R) ≤ ofInt (G.edgeTypeCount 1 1 : Int) * kc11.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc11_pos M))
  have h12 : (0 : R) ≤ ofInt (G.edgeTypeCount 1 2 : Int) * kc12.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc12_pos M))
  have h13 : (0 : R) ≤ ofInt (G.edgeTypeCount 1 3 : Int) * kc13.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc13_pos M))
  have h14 : (0 : R) ≤ ofInt (G.edgeTypeCount 1 4 : Int) * kc14.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc14_pos M))
  have h24 : (0 : R) ≤ ofInt (G.edgeTypeCount 2 4 : Int) * kc24.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc24_pos M))
  have h34 : (0 : R) ≤ ofInt (G.edgeTypeCount 3 4 : Int) * kc34.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc34_pos M))
  have h44 : (0 : R) ≤ ofInt (G.edgeTypeCount 4 4 : Int) * kc44.eval M :=
    nonneg_int_mul_nonneg (by omega) (le_of_lt (kc44_pos M))
  have hpen_eval : pen.eval M =
      ofInt (G.edgeTypeCount 1 1 : Int) * kc11.eval M +
      (ofInt (G.edgeTypeCount 1 2 : Int) * kc12.eval M +
      (ofInt (G.edgeTypeCount 1 3 : Int) * kc13.eval M +
      (ofInt (G.edgeTypeCount 1 4 : Int) * kc14.eval M +
      (ofInt (G.edgeTypeCount 2 4 : Int) * kc24.eval M +
      (ofInt (G.edgeTypeCount 3 4 : Int) * kc34.eval M +
       ofInt (G.edgeTypeCount 4 4 : Int) * kc44.eval M))))) := by
    dsimp only [pen]
    simp only [RadVec.eval_add, RadVec.eval_smul]
  have hpen_nn : 0 ≤ pen.eval M := by
    rw [hpen_eval]
    exact sum_seven_nonneg h11 h12 h13 h14 h24 h34 h44
  refine ⟨le_of_sub_nonneg (by rw [heval_diff]; exact hpen_nn), ?_⟩
  constructor
  · intro heq
    have hz : pen.eval M = 0 := by
      rw [← heval_diff]
      change (RadVec.smul 6 G.euRadVec).eval M - lb.eval M = 0
      have heq' : lb.eval M = (RadVec.smul 6 G.euRadVec).eval M := heq
      rw [← heq']
      exact add_neg_cancel (lb.eval M)
    rw [hpen_eval] at hz
    have hs := sum_seven_nonneg_eq_zero h11 h12 h13 h14 h24 h34 h44 hz
    have c11 := nonneg_int_mul_pos_eq_zero (by omega) (kc11_pos M) hs.1
    have c12 := nonneg_int_mul_pos_eq_zero (by omega) (kc12_pos M) hs.2.1
    have c13 := nonneg_int_mul_pos_eq_zero (by omega) (kc13_pos M) hs.2.2.1
    have c14 := nonneg_int_mul_pos_eq_zero (by omega) (kc14_pos M) hs.2.2.2.1
    have c24 := nonneg_int_mul_pos_eq_zero (by omega) (kc24_pos M) hs.2.2.2.2.1
    have c34 := nonneg_int_mul_pos_eq_zero (by omega) (kc34_pos M) hs.2.2.2.2.2.1
    have c44 := nonneg_int_mul_pos_eq_zero (by omega) (kc44_pos M) hs.2.2.2.2.2.2
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨c11, c12, c13, c14, c24, c34, c44⟩
    have hzd : (RadVec.smul 6 G.euRadVec).eval M - lb.eval M = 0 := by
      rw [heval_diff, hpen_eval, c11, c12, c13, c14, c24, c34, c44]
      have ho0 : ofInt (R := R) ((0 : Nat) : Int) = 0 := rfl
      rw [ho0]
      simp only [zero_mul, add_zero]
    exact eq_of_sub_eq_zero_r hzd

/-- When two `k`-cyclic chemical graphs of the same `(n, k)` both saturate the LP
    (zero penalty multiplicities), the one with strictly larger `m_{2,2}` has strictly
    smaller `EU` index (since `kc22 < 0`). -/
theorem kcyclic_lp_tight_m22_lt {R : Type} [O : OrderedCommRing R] (M : RadModel R)
    {n1 n2 : Nat} (G1 : SimpleGraph n1) (G2 : SimpleGraph n2) (n k : Nat)
    (hn1 : n1 = n) (hn2 : n2 = n) (h1n : 1 ≤ n)
    (hi1 : G1.HasNoIsolated) (hc1 : G1.IsChemical) (hk1 : G1.edgeCount + 1 = n + k)
    (hi2 : G2.HasNoIsolated) (hc2 : G2.IsChemical) (hk2 : G2.edgeCount + 1 = n + k)
    (ht1 : G1.edgeTypeCount 1 1 = 0 ∧ G1.edgeTypeCount 1 2 = 0 ∧ G1.edgeTypeCount 1 3 = 0 ∧
           G1.edgeTypeCount 1 4 = 0 ∧ G1.edgeTypeCount 2 4 = 0 ∧ G1.edgeTypeCount 3 4 = 0 ∧
           G1.edgeTypeCount 4 4 = 0)
    (ht2 : G2.edgeTypeCount 1 1 = 0 ∧ G2.edgeTypeCount 1 2 = 0 ∧ G2.edgeTypeCount 1 3 = 0 ∧
           G2.edgeTypeCount 1 4 = 0 ∧ G2.edgeTypeCount 2 4 = 0 ∧ G2.edgeTypeCount 3 4 = 0 ∧
           G2.edgeTypeCount 4 4 = 0)
    (hm : G2.edgeTypeCount 2 2 < G1.edgeTypeCount 2 2) :
    G1.euRadVec.eval M < G2.euRadVec.eval M := by
  subst hn1; subst hn2
  have hb1 := (kcyclic_lower_bound_lp M G1 k h1n hi1 hc1 hk1).2.mpr ht1
  have hb2 := (kcyclic_lower_bound_lp M G2 k h1n hi2 hc2 hk2).2.mpr ht2
  have h6lt : (RadVec.smul 6 G1.euRadVec).eval M < (RadVec.smul 6 G2.euRadVec).eval M := by
    rw [← hb1, ← hb2]
    simp only [RadVec.eval_add, RadVec.eval_smul]
    apply add_lt_add_left
    have hdiff : 0 < ((G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int)) := by omega
    have hkneg : 0 < -kc22.eval M := by
      have hsub := sub_pos_of_lt (kc22_neg M)
      change 0 < 0 + (-kc22.eval M) at hsub
      rwa [zero_add] at hsub
    have hpos : (0 : R) < ofInt ((G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int)) * (-kc22.eval M) := by
      have h1le : (1 : R) ≤ ofInt ((G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int)) := by
        have hsub_nat : (G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int) =
            ((G1.edgeTypeCount 2 2 - G2.edgeTypeCount 2 2 : Nat) : Int) := by omega
        rw [hsub_nat, ofInt_ofNat]
        have h1eq : (1 : R) = ofNat 1 := (zero_add (1 : R)).symm
        rw [h1eq]
        exact ofNat_le_ofNat (show 1 ≤ G1.edgeTypeCount 2 2 - G2.edgeTypeCount 2 2 by omega)
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hkneg) h1le
      rw [one_mul] at hmul
      exact lt_of_lt_of_le hkneg hmul
    have hrew : ofInt ((G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int)) * (-kc22.eval M) =
        ofInt (G2.edgeTypeCount 2 2 : Int) * kc22.eval M - ofInt (G1.edgeTypeCount 2 2 : Int) * kc22.eval M := by
      have hs : (G1.edgeTypeCount 2 2 : Int) - (G2.edgeTypeCount 2 2 : Int) =
          (G1.edgeTypeCount 2 2 : Int) + -(G2.edgeTypeCount 2 2 : Int) := rfl
      rw [hs, ofInt_add, ofInt_neg, right_distrib, neg_mul, mul_neg, mul_neg, neg_neg, add_comm]
      rfl
    rw [hrew] at hpos
    exact lt_of_sub_pos hpos
  simp only [RadVec.eval_smul] at h6lt
  cases O.le_total (G2.euRadVec.eval M) (G1.euRadVec.eval M) with
  | inl h21 =>
    by_cases heq : G2.euRadVec.eval M = G1.euRadVec.eval M
    · rw [heq] at h6lt; exact False.elim (not_le_of_lt h6lt (O.le_refl _))
    · have hlt21 := lt_of_le_of_ne h21 heq
      have hmul := eval_smul_six_lt hlt21
      exact False.elim (not_le_of_lt h6lt (le_of_lt hmul))
  | inr h12 =>
    have hne : G1.euRadVec.eval M ≠ G2.euRadVec.eval M := by
      intro heq; rw [heq] at h6lt; exact not_le_of_lt h6lt (O.le_refl _)
    exact lt_of_le_of_ne h12 hne

end KCyclicBound

/-! ### Concrete 10-Vertex Chemical Bicyclic and Tricyclic Witnesses -/

private def hasPair (pairs : List (Nat × Nat)) (u v : Nat) : Bool :=
  let a := min u v
  let b := max u v
  pairs.any (fun p => decide (p.1 = a ∧ p.2 = b))

private theorem hasPair_symm (pairs : List (Nat × Nat)) (u v : Nat) :
    hasPair pairs u v = hasPair pairs v u := by
  simp [hasPair, Nat.min_comm, Nat.max_comm]

private theorem hasPair_loopless (pairs : List (Nat × Nat))
    (h : ∀ p ∈ pairs, p.1 < p.2) (u : Nat) :
    hasPair pairs u u = false := by
  simp only [hasPair, Nat.min_self, Nat.max_self]
  rw [List.any_eq_false]
  intro p hp
  have := h p hp
  simp; omega

def ofEdgeList (n : Nat) (pairs : List (Nat × Nat))
    (hstrict : ∀ p ∈ pairs, p.1 < p.2) : SimpleGraph n where
  adj u v := hasPair pairs u.val v.val
  symm u v := hasPair_symm pairs u.val v.val
  loopless u := hasPair_loopless pairs hstrict u.val

/-- **Concrete Tricyclic Witness 1 (`n = 10, k = 3`)**: Subdivision of `K_4`
    (all 6 edges subdivided once), a `(2, 3)`-biregular connected chemical graph
    with `m_{2,3} = 12`, `m_{2,2} = 0`, and zero penalty terms. -/
def subdivK4_10 : SimpleGraph 10 :=
  ofEdgeList 10
    [(0, 4), (1, 4), (0, 5), (2, 5), (0, 6), (3, 6),
     (1, 7), (2, 7), (1, 8), (3, 8), (2, 9), (3, 9)]
    (by decide)

theorem subdivK4_10_props :
    subdivK4_10.IsConnected ∧ subdivK4_10.IsChemical ∧ subdivK4_10.HasNoIsolated ∧
    subdivK4_10.edgeCount = 12 ∧ subdivK4_10.edgeTypeCount 2 2 = 0 ∧
    subdivK4_10.edgeTypeCount 2 3 = 12 ∧
    subdivK4_10.edgeTypeCount 1 1 = 0 ∧ subdivK4_10.edgeTypeCount 1 2 = 0 ∧
    subdivK4_10.edgeTypeCount 1 3 = 0 ∧ subdivK4_10.edgeTypeCount 1 4 = 0 ∧
    subdivK4_10.edgeTypeCount 2 4 = 0 ∧ subdivK4_10.edgeTypeCount 3 4 = 0 ∧
    subdivK4_10.edgeTypeCount 4 4 = 0 ∧
    subdivK4_10.euRadVec = RadVec.smul 12 (euBasis 2 3) := by
  refine ⟨?_, by unfold IsChemical; decide, by unfold HasNoIsolated; decide,
          by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hreach0 : ∀ v : Fin 10, subdivK4_10.Reachable ⟨0, by decide⟩ v := by
    intro v
    have h04 : subdivK4_10.adj ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide
    have h41 : subdivK4_10.adj ⟨4, by decide⟩ ⟨1, by decide⟩ = true := by decide
    have h05 : subdivK4_10.adj ⟨0, by decide⟩ ⟨5, by decide⟩ = true := by decide
    have h52 : subdivK4_10.adj ⟨5, by decide⟩ ⟨2, by decide⟩ = true := by decide
    have h06 : subdivK4_10.adj ⟨0, by decide⟩ ⟨6, by decide⟩ = true := by decide
    have h63 : subdivK4_10.adj ⟨6, by decide⟩ ⟨3, by decide⟩ = true := by decide
    have h17 : subdivK4_10.adj ⟨1, by decide⟩ ⟨7, by decide⟩ = true := by decide
    have h18 : subdivK4_10.adj ⟨1, by decide⟩ ⟨8, by decide⟩ = true := by decide
    have h29 : subdivK4_10.adj ⟨2, by decide⟩ ⟨9, by decide⟩ = true := by decide
    have hv := v.isLt
    rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
                 v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    · have : v = ⟨0, by decide⟩ := Fin.ext h; subst this; exact Reachable.refl
    · have : v = ⟨1, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h04) h41
    · have : v = ⟨2, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h05) h52
    · have : v = ⟨3, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h06) h63
    · have : v = ⟨4, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h04
    · have : v = ⟨5, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h05
    · have : v = ⟨6, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h06
    · have : v = ⟨7, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h04) h41) h17
    · have : v = ⟨8, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h04) h41) h18
    · have : v = ⟨9, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h05) h52) h29
  intro u v
  exact Reachable.trans (Reachable.symm (hreach0 u)) (hreach0 v)

/-- **Concrete Tricyclic Witness 2 (`n = 10, k = 3`)**: `K_4` with one edge subdivided
    6 times (`m_{2,2} = 5, m_{2,3} = 2, m_{3,3} = 5`), achieving zero penalty terms
    and strictly smaller `EU` than `subdivK4_10` (matching the tricyclic minimum). -/
def minTricyclic_10 : SimpleGraph 10 :=
  ofEdgeList 10
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3),
     (2, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (3, 9)]
    (by decide)

theorem minTricyclic_10_props :
    minTricyclic_10.IsConnected ∧ minTricyclic_10.IsChemical ∧ minTricyclic_10.HasNoIsolated ∧
    minTricyclic_10.edgeCount = 12 ∧ minTricyclic_10.edgeTypeCount 2 2 = 5 ∧
    minTricyclic_10.edgeTypeCount 2 3 = 2 ∧ minTricyclic_10.edgeTypeCount 3 3 = 5 ∧
    minTricyclic_10.edgeTypeCount 1 1 = 0 ∧ minTricyclic_10.edgeTypeCount 1 2 = 0 ∧
    minTricyclic_10.edgeTypeCount 1 3 = 0 ∧ minTricyclic_10.edgeTypeCount 1 4 = 0 ∧
    minTricyclic_10.edgeTypeCount 2 4 = 0 ∧ minTricyclic_10.edgeTypeCount 3 4 = 0 ∧
    minTricyclic_10.edgeTypeCount 4 4 = 0 ∧
    minTricyclic_10.euRadVec =
      RadVec.add (RadVec.smul 5 (euBasis 2 2))
        (RadVec.add (RadVec.smul 2 (euBasis 2 3)) (RadVec.smul 5 (euBasis 3 3))) := by
  refine ⟨?_, by unfold IsChemical; decide, by unfold HasNoIsolated; decide,
          by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hreach0 : ∀ v : Fin 10, minTricyclic_10.Reachable ⟨0, by decide⟩ v := by
    intro v
    have h01 : minTricyclic_10.adj ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by decide
    have h02 : minTricyclic_10.adj ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
    have h03 : minTricyclic_10.adj ⟨0, by decide⟩ ⟨3, by decide⟩ = true := by decide
    have h24 : minTricyclic_10.adj ⟨2, by decide⟩ ⟨4, by decide⟩ = true := by decide
    have h45 : minTricyclic_10.adj ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide
    have h56 : minTricyclic_10.adj ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide
    have h39 : minTricyclic_10.adj ⟨3, by decide⟩ ⟨9, by decide⟩ = true := by decide
    have h98 : minTricyclic_10.adj ⟨9, by decide⟩ ⟨8, by decide⟩ = true := by decide
    have h87 : minTricyclic_10.adj ⟨8, by decide⟩ ⟨7, by decide⟩ = true := by decide
    have hv := v.isLt
    rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
                 v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    · have : v = ⟨0, by decide⟩ := Fin.ext h; subst this; exact Reachable.refl
    · have : v = ⟨1, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h01
    · have : v = ⟨2, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h02
    · have : v = ⟨3, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h03
    · have : v = ⟨4, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h02) h24
    · have : v = ⟨5, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h02) h24) h45
    · have : v = ⟨6, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step (Reachable.step Reachable.refl h02) h24) h45) h56
    · have : v = ⟨7, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step (Reachable.step Reachable.refl h03) h39) h98) h87
    · have : v = ⟨8, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h03) h39) h98
    · have : v = ⟨9, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h03) h39
  intro u v
  exact Reachable.trans (Reachable.symm (hreach0 u)) (hreach0 v)

section WitnessCompare
open OCR

theorem minTricyclic_lt_subdivK4 {R : Type} [OrderedCommRing R] (M : RadModel R) :
    minTricyclic_10.euRadVec.eval M < subdivK4_10.euRadVec.eval M := by
  have h1 := minTricyclic_10_props
  have h2 := subdivK4_10_props
  have hm1 : minTricyclic_10.edgeTypeCount 2 2 = 5 := h1.2.2.2.2.1
  have hm2 : subdivK4_10.edgeTypeCount 2 2 = 0 := h2.2.2.2.2.1
  have hlt : subdivK4_10.edgeTypeCount 2 2 < minTricyclic_10.edgeTypeCount 2 2 := by
    rw [hm1, hm2]; omega
  exact kcyclic_lp_tight_m22_lt M minTricyclic_10 subdivK4_10 10 3 rfl rfl (by omega)
    h1.2.2.1 h1.2.1 (by rw [h1.2.2.2.1])
    h2.2.2.1 h2.2.1 (by rw [h2.2.2.2.1])
    ⟨h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
     h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    ⟨h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1,
     h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hlt

end WitnessCompare

/-- **Concrete Bicyclic Witness (`n = 10, k = 2`)**: Theta graph `Theta(3, 4, 4)`
    (`m_{2,2} = 5, m_{2,3} = 6`), connected bicyclic chemical graph saturating `kcyclic_lower_bound_lp`. -/
def theta344_10 : SimpleGraph 10 :=
  ofEdgeList 10
    [(0, 2), (2, 3), (1, 3),
     (0, 4), (4, 5), (5, 6), (1, 6),
     (0, 7), (7, 8), (8, 9), (1, 9)]
    (by decide)

theorem theta344_10_props :
    theta344_10.IsConnected ∧ theta344_10.IsChemical ∧ theta344_10.HasNoIsolated ∧
    theta344_10.edgeCount = 11 ∧ theta344_10.edgeTypeCount 2 2 = 5 ∧
    theta344_10.edgeTypeCount 2 3 = 6 ∧
    theta344_10.edgeTypeCount 1 1 = 0 ∧ theta344_10.edgeTypeCount 1 2 = 0 ∧
    theta344_10.edgeTypeCount 1 3 = 0 ∧ theta344_10.edgeTypeCount 1 4 = 0 ∧
    theta344_10.edgeTypeCount 2 4 = 0 ∧ theta344_10.edgeTypeCount 3 4 = 0 ∧
    theta344_10.edgeTypeCount 4 4 = 0 ∧
    theta344_10.euRadVec = RadVec.add (RadVec.smul 5 (euBasis 2 2)) (RadVec.smul 6 (euBasis 2 3)) := by
  refine ⟨?_, by unfold IsChemical; decide, by unfold HasNoIsolated; decide,
          by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hreach0 : ∀ v : Fin 10, theta344_10.Reachable ⟨0, by decide⟩ v := by
    intro v
    have h02 : theta344_10.adj ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by decide
    have h23 : theta344_10.adj ⟨2, by decide⟩ ⟨3, by decide⟩ = true := by decide
    have h31 : theta344_10.adj ⟨3, by decide⟩ ⟨1, by decide⟩ = true := by decide
    have h04 : theta344_10.adj ⟨0, by decide⟩ ⟨4, by decide⟩ = true := by decide
    have h45 : theta344_10.adj ⟨4, by decide⟩ ⟨5, by decide⟩ = true := by decide
    have h56 : theta344_10.adj ⟨5, by decide⟩ ⟨6, by decide⟩ = true := by decide
    have h07 : theta344_10.adj ⟨0, by decide⟩ ⟨7, by decide⟩ = true := by decide
    have h78 : theta344_10.adj ⟨7, by decide⟩ ⟨8, by decide⟩ = true := by decide
    have h89 : theta344_10.adj ⟨8, by decide⟩ ⟨9, by decide⟩ = true := by decide
    have hv := v.isLt
    rcases (show v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
                 v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    · have : v = ⟨0, by decide⟩ := Fin.ext h; subst this; exact Reachable.refl
    · have : v = ⟨1, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h02) h23) h31
    · have : v = ⟨2, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h02
    · have : v = ⟨3, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h02) h23
    · have : v = ⟨4, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h04
    · have : v = ⟨5, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h04) h45
    · have : v = ⟨6, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h04) h45) h56
    · have : v = ⟨7, by decide⟩ := Fin.ext h; subst this; exact Reachable.step Reachable.refl h07
    · have : v = ⟨8, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step Reachable.refl h07) h78
    · have : v = ⟨9, by decide⟩ := Fin.ext h; subst this; exact Reachable.step (Reachable.step (Reachable.step Reachable.refl h07) h78) h89
  intro u v
  exact Reachable.trans (Reachable.symm (hreach0 u)) (hreach0 v)

end SimpleGraph


