import Collatz.Ledger.EvenTriplingReduction

/-! Weighted descent for the comparison between `b` and `9 * b - 1`.
The two auxiliary comparisons can have larger bases, but their weight is
strictly smaller throughout each signed family. -/

namespace CollatzConjecture

open Function

/-- The four dyadic classes with increased weight. -/
abbrev TriplingDeep (b : ℕ) : Prop :=
  2 ^ 40 ∣ b ∨ 2 ^ 40 ∣ b + 8 ∨ 2 ^ 40 ∣ b + 17 ∨ 2 ^ 40 ∣ b + 1

/-- Weight for the least disagreement among bases one modulo nine. -/
def triplingWeight (b : ℕ) : ℕ :=
  if TriplingDeep b then 2 ^ 20 * b else b

theorem triplingWeight_of_deep {b : ℕ} (hb : TriplingDeep b) :
    triplingWeight b = 2 ^ 20 * b := by simp [triplingWeight, hb]

theorem triplingWeight_of_shallow {b : ℕ} (hb : ¬ TriplingDeep b) :
    triplingWeight b = b := by simp [triplingWeight, hb]

theorem triplingWeight_le (b : ℕ) : triplingWeight b ≤ 2 ^ 20 * b := by
  by_cases hb : TriplingDeep b
  · rw [triplingWeight_of_deep hb]
  · rw [triplingWeight_of_shallow hb]
    norm_num
    omega

/-- The induction hypothesis at the base `b`. -/
abbrev TriplingAgreementBelow (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → triplingWeight c < triplingWeight b →
    (P c ↔ P (9 * c - 1))

private theorem triplingWeight_of_residue {c r : ℕ} (hc : c % 32768 = r)
    (h0 : r ≠ 0) (h8 : r ≠ 32760) (h17 : r ≠ 32751) (h1 : r ≠ 32767) :
    triplingWeight c = c := by
  apply triplingWeight_of_shallow
  have hsmall : 32768 ∣ (2 : ℕ) ^ 40 := by decide
  rintro (h | h | h | h) <;> have hm := Nat.mod_eq_zero_of_dvd (hsmall.trans h) <;> omega

private theorem triplingDeep_lift {a b r : ℕ} (hb : 0 < b) (h9 : b % 9 = 1)
    (hd : 2 ^ 40 ∣ b + a) (hr : 0 < r) (hr9 : r ≤ 9)
    (hres : (7 * r) % 9 = (1 + a % 9) % 9) :
    ∃ k : ℕ, b + a = 2 ^ 40 * (r + 9 * k) := by
  obtain ⟨u, hu⟩ := hd
  have hupos : 0 < u := by by_contra! hn; simp [show u = 0 by omega] at hu; omega
  have hm : (b + a) % 9 = (2 ^ 40 * u) % 9 := congrArg (· % 9) hu
  rw [Nat.add_mod b a, h9, Nat.mul_mod (2 ^ 40) u,
    show (2 : ℕ) ^ 40 % 9 = 7 by decide, ← hres] at hm
  have hform : u = r + 9 * ((u - r) / 9) := by omega
  exact ⟨(u - r) / 9, hu.trans (congrArg (fun n : ℕ => 2 ^ 40 * n) hform)⟩

private theorem weightedTripling_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem weightedTripling_affine (n a u x v stride k : ℕ)
    (hstride : 2 ^ n * u = stride) (ha : shortcutStep^[n] a = x)
    (hs : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + stride * k) = x + v * k := by
  rw [← hstride, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hs]

private theorem weightedTripling_mod (m a u k : ℕ) (hu : u % m = 0) :
    (a + u * k) % m = a % m := by
  have hz : (u * k) % m = 0 := by rw [Nat.mul_mod, hu, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, hz, add_zero, Nat.mod_mod]

private theorem weightedTripling_Q (a u k : ℕ) (ha : 0 < a) :
    9 * (a + u * k) - 1 = (9 * a - 1) + (9 * u) * k := by
  rw [Nat.mul_add, Nat.mul_assoc]
  have h : 1 ≤ 9 * a := by omega
  generalize 9 * a = x at h ⊢
  generalize 9 * (u * k) = y
  omega

private theorem weightedTripling_pos (a u k : ℕ) (ha : 0 < a) : 0 < a + u * k :=
  ha.trans_le (Nat.le_add_right _ _)

private theorem weightedTripling_weightedLt (a u c v k : ℕ)
    (ha : a < 2 ^ 20 * c) (hu : u ≤ 2 ^ 20 * v) :
    a + u * k < 2 ^ 20 * (c + v * k) := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right k hu)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Eliminate the deep class near zero from a least-weight disagreement. -/
theorem triplingAgreement_of_deep_zero {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hlt : TriplingAgreementBelow P b) (hb : 0 < b) (h9 : b % 9 = 1)
    (hd : 2 ^ 40 ∣ b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, hk⟩ := triplingDeep_lift (a := 0) (r := 4) hb h9
    (by simpa using hd) (by decide) (by decide) (by decide)
  have hb_eq : b = (2 ^ 40 * 4) + (2 ^ 40 * 9) * k := by
    simpa only [Nat.add_zero, Nat.mul_add, ← Nat.mul_assoc] using hk
  let w := (2 ^ 34 * 4) + (2 ^ 34 * 9) * k
  let a := (9 * 2 ^ 54 * 4 - 1016) + (9 * 2 ^ 54 * 9) * k
  let c := (9 * 2 ^ 56 * 4 - 14381) + (9 * 2 ^ 56 * 9) * k
  let hi := (3 ^ 42 * 4 - 1) + (3 ^ 42 * 9) * k
  let mid := (3 ^ 32 * 4 - 1) + (3 ^ 32 * 9) * k
  let lo := (3 ^ 36 * 4 - 1) + (3 ^ 36 * 9) * k
  have hdeep : TriplingDeep b := Or.inl hd
  have h_weight := triplingWeight_of_deep hdeep
  have hbw : b = 2 ^ 6 * w := by rw [hb_eq]; dsimp only [w]; ring
  have hc_w : P w ↔ P (9 * w - 1) := by
    apply hlt w
    · exact weightedTripling_pos (2 ^ 34 * 4) (2 ^ 34 * 9) k (by decide)
    · dsimp only [w]
      rw [weightedTripling_mod 9 (2 ^ 34 * 4) (2 ^ 34 * 9) k (by decide)]
      decide
    · rw [h_weight, hbw, ← Nat.mul_assoc]
      exact (triplingWeight_le w).trans_lt
        (Nat.mul_lt_mul_of_pos_right (by decide) (weightedTripling_pos (2 ^ 34 * 4) (2 ^ 34 * 9) k (by decide)))
  have h_weight_a : triplingWeight a = a := by
    apply triplingWeight_of_residue (r := 31752)
    · dsimp only [a]
      rw [weightedTripling_mod 32768 (9 * 2 ^ 54 * 4 - 1016) (9 * 2 ^ 54 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_a : P a ↔ P (9 * a - 1) := by
    apply hlt a
    · exact weightedTripling_pos (9 * 2 ^ 54 * 4 - 1016) (9 * 2 ^ 54 * 9) k (by decide)
    · dsimp only [a]
      rw [weightedTripling_mod 9 (9 * 2 ^ 54 * 4 - 1016) (9 * 2 ^ 54 * 9) k (by decide)]
      decide
    · rw [h_weight_a, h_weight, hb_eq]
      exact weightedTripling_weightedLt (9 * 2 ^ 54 * 4 - 1016) (9 * 2 ^ 54 * 9) (2 ^ 40 * 4) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_weight_c : triplingWeight c = c := by
    apply triplingWeight_of_residue (r := 18387)
    · dsimp only [c]
      rw [weightedTripling_mod 32768 (9 * 2 ^ 56 * 4 - 14381) (9 * 2 ^ 56 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_c : P c ↔ P (9 * c - 1) := by
    apply hlt c
    · exact weightedTripling_pos (9 * 2 ^ 56 * 4 - 14381) (9 * 2 ^ 56 * 9) k (by decide)
    · dsimp only [c]
      rw [weightedTripling_mod 9 (9 * 2 ^ 56 * 4 - 14381) (9 * 2 ^ 56 * 9) k (by decide)]
      decide
    · rw [h_weight_c, h_weight, hb_eq]
      exact weightedTripling_weightedLt (9 * 2 ^ 56 * 4 - 14381) (9 * 2 ^ 56 * 9) (2 ^ 40 * 4) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_b : shortcutStep^[40] (9 * b - 1) = hi := by
    rw [hb_eq]
    dsimp only [hi]
    rw [weightedTripling_Q (2 ^ 40 * 4) (2 ^ 40 * 9) k (by decide)]
    exact weightedTripling_affine 40 (9 * (2 ^ 40 * 4) - 1) (81) (3 ^ 42 * 4 - 1) (3 ^ 42 * 9)
      (9 * (2 ^ 40 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_w : shortcutStep^[34] (9 * w - 1) = lo := by
    dsimp only [w, lo]
    rw [weightedTripling_Q (2 ^ 34 * 4) (2 ^ 34 * 9) k (by decide)]
    exact weightedTripling_affine 34 (9 * (2 ^ 34 * 4) - 1) (81) (3 ^ 36 * 4 - 1) (3 ^ 36 * 9)
      (9 * (2 ^ 34 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_a : shortcutStep^[54] (a) = hi := by
    dsimp only [a, hi]
    exact weightedTripling_affine 54 (9 * 2 ^ 54 * 4 - 1016) (81) (3 ^ 42 * 4 - 1) (3 ^ 42 * 9)
      (9 * 2 ^ 54 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qa : shortcutStep^[54] (9 * a - 1) = mid := by
    dsimp only [a, mid]
    rw [weightedTripling_Q (9 * 2 ^ 54 * 4 - 1016) (9 * 2 ^ 54 * 9) k (by decide)]
    exact weightedTripling_affine 54 (9 * (9 * 2 ^ 54 * 4 - 1016) - 1) (729) (3 ^ 32 * 4 - 1) (3 ^ 32 * 9)
      (9 * (9 * 2 ^ 54 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_c : shortcutStep^[56] (c) = lo := by
    dsimp only [c, lo]
    exact weightedTripling_affine 56 (9 * 2 ^ 56 * 4 - 14381) (81) (3 ^ 36 * 4 - 1) (3 ^ 36 * 9)
      (9 * 2 ^ 56 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qc : shortcutStep^[56] (9 * c - 1) = mid := by
    dsimp only [c, mid]
    rw [weightedTripling_Q (9 * 2 ^ 56 * 4 - 14381) (9 * 2 ^ 56 * 9) k (by decide)]
    exact weightedTripling_affine 56 (9 * (9 * 2 ^ 56 * 4 - 14381) - 1) (729) (3 ^ 32 * 4 - 1) (3 ^ 32 * 9)
      (9 * (9 * 2 ^ 56 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have hhalf : shortcutStep^[6] b = w := by rw [hbw]; exact shortcutFork_halvings 6 w
  calc
    P b ↔ P w := weightedTripling_label hp hhalf
    _ ↔ P (9 * w - 1) := hc_w
    _ ↔ P lo := weightedTripling_label hp h_w
    _ ↔ P c := (weightedTripling_label hp h_c).symm
    _ ↔ P (9 * c - 1) := hc_c
    _ ↔ P mid := weightedTripling_label hp h_qc
    _ ↔ P (9 * a - 1) := (weightedTripling_label hp h_qa).symm
    _ ↔ P a := hc_a.symm
    _ ↔ P hi := weightedTripling_label hp h_a
    _ ↔ P (9 * b - 1) := (weightedTripling_label hp h_b).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Eliminate the deep class near -8 from a least-weight disagreement. -/
theorem triplingAgreement_of_deep_minusEight {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hlt : TriplingAgreementBelow P b) (hb : 0 < b) (h9 : b % 9 = 1)
    (hd : 2 ^ 40 ∣ b + 8) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, hk⟩ := triplingDeep_lift (a := 8) (r := 9) hb h9
    hd (by decide) (by decide) (by decide)
  have hb_eq : b = (2 ^ 40 * 9 - 8) + (2 ^ 40 * 9) * k := by
    apply Nat.add_right_cancel (m := 8)
    rw [hk]
    calc
      2 ^ 40 * (9 + 9 * k) = 2 ^ 40 * 9 + (2 ^ 40 * 9) * k := by ring
      _ = ((2 ^ 40 * 9 - 8) + (2 ^ 40 * 9) * k) + 8 := by
        rw [add_right_comm, show (2 ^ 40 * 9 - 8) + 8 = 2 ^ 40 * 9 by decide]
  let w := (2 ^ 35 * 3 ^ 5 * 9 - 62) + (2 ^ 35 * 3 ^ 5 * 9) * k
  let a := (2 ^ 49 * 9 - 1835) + (2 ^ 49 * 9) * k
  let shared := (2 ^ 30 * 3 ^ 7 * 9 - 17) + (2 ^ 30 * 3 ^ 7 * 9) * k
  let hi := (3 ^ 37 * 9 - 1) + (3 ^ 37 * 9) * k
  let lo := (3 ^ 30 * 9 - 1) + (3 ^ 30 * 9) * k
  have hdeep : TriplingDeep b := Or.inr (Or.inl hd)
  have h_weight := triplingWeight_of_deep hdeep
  have h_weight_w : triplingWeight w = w := by
    apply triplingWeight_of_residue (r := 32706)
    · dsimp only [w]
      rw [weightedTripling_mod 32768 (2 ^ 35 * 3 ^ 5 * 9 - 62) (2 ^ 35 * 3 ^ 5 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_w : P w ↔ P (9 * w - 1) := by
    apply hlt w
    · exact weightedTripling_pos (2 ^ 35 * 3 ^ 5 * 9 - 62) (2 ^ 35 * 3 ^ 5 * 9) k (by decide)
    · dsimp only [w]
      rw [weightedTripling_mod 9 (2 ^ 35 * 3 ^ 5 * 9 - 62) (2 ^ 35 * 3 ^ 5 * 9) k (by decide)]
      decide
    · rw [h_weight_w, h_weight, hb_eq]
      exact weightedTripling_weightedLt (2 ^ 35 * 3 ^ 5 * 9 - 62) (2 ^ 35 * 3 ^ 5 * 9) (2 ^ 40 * 9 - 8) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_weight_a : triplingWeight a = a := by
    apply triplingWeight_of_residue (r := 30933)
    · dsimp only [a]
      rw [weightedTripling_mod 32768 (2 ^ 49 * 9 - 1835) (2 ^ 49 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_a : P a ↔ P (9 * a - 1) := by
    apply hlt a
    · exact weightedTripling_pos (2 ^ 49 * 9 - 1835) (2 ^ 49 * 9) k (by decide)
    · dsimp only [a]
      rw [weightedTripling_mod 9 (2 ^ 49 * 9 - 1835) (2 ^ 49 * 9) k (by decide)]
      decide
    · rw [h_weight_a, h_weight, hb_eq]
      exact weightedTripling_weightedLt (2 ^ 49 * 9 - 1835) (2 ^ 49 * 9) (2 ^ 40 * 9 - 8) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_b : shortcutStep^[40] (b) = hi := by
    rw [hb_eq]
    dsimp only [hi]
    exact weightedTripling_affine 40 (2 ^ 40 * 9 - 8) (9) (3 ^ 37 * 9 - 1) (3 ^ 37 * 9)
      (2 ^ 40 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qb : shortcutStep^[10] (9 * b - 1) = shared := by
    rw [hb_eq]
    dsimp only [shared]
    rw [weightedTripling_Q (2 ^ 40 * 9 - 8) (2 ^ 40 * 9) k (by decide)]
    exact weightedTripling_affine 10 (9 * (2 ^ 40 * 9 - 8) - 1) (81 * 2 ^ 30) (2 ^ 30 * 3 ^ 7 * 9 - 17) (2 ^ 30 * 3 ^ 7 * 9)
      (9 * (2 ^ 40 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_w : shortcutStep^[5] (w) = shared := by
    dsimp only [w, shared]
    exact weightedTripling_affine 5 (2 ^ 35 * 3 ^ 5 * 9 - 62) (9 * 2 ^ 30 * 3 ^ 5) (2 ^ 30 * 3 ^ 7 * 9 - 17) (2 ^ 30 * 3 ^ 7 * 9)
      (2 ^ 35 * 3 ^ 5 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qw : shortcutStep^[35] (9 * w - 1) = lo := by
    dsimp only [w, lo]
    rw [weightedTripling_Q (2 ^ 35 * 3 ^ 5 * 9 - 62) (2 ^ 35 * 3 ^ 5 * 9) k (by decide)]
    exact weightedTripling_affine 35 (9 * (2 ^ 35 * 3 ^ 5 * 9 - 62) - 1) (81 * 3 ^ 5) (3 ^ 30 * 9 - 1) (3 ^ 30 * 9)
      (9 * (2 ^ 35 * 3 ^ 5 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_a : shortcutStep^[49] (a) = hi := by
    dsimp only [a, hi]
    exact weightedTripling_affine 49 (2 ^ 49 * 9 - 1835) (9) (3 ^ 37 * 9 - 1) (3 ^ 37 * 9)
      (2 ^ 49 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qa : shortcutStep^[49] (9 * a - 1) = lo := by
    dsimp only [a, lo]
    rw [weightedTripling_Q (2 ^ 49 * 9 - 1835) (2 ^ 49 * 9) k (by decide)]
    exact weightedTripling_affine 49 (9 * (2 ^ 49 * 9 - 1835) - 1) (81) (3 ^ 30 * 9 - 1) (3 ^ 30 * 9)
      (9 * (2 ^ 49 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  calc
    P b ↔ P hi := weightedTripling_label hp h_b
    _ ↔ P a := (weightedTripling_label hp h_a).symm
    _ ↔ P (9 * a - 1) := hc_a
    _ ↔ P lo := weightedTripling_label hp h_qa
    _ ↔ P (9 * w - 1) := (weightedTripling_label hp h_qw).symm
    _ ↔ P w := hc_w.symm
    _ ↔ P shared := weightedTripling_label hp h_w
    _ ↔ P (9 * b - 1) := (weightedTripling_label hp h_qb).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Eliminate the deep class near -17 from a least-weight disagreement. -/
theorem triplingAgreement_of_deep_minusSeventeen {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hlt : TriplingAgreementBelow P b) (hb : 0 < b) (h9 : b % 9 = 1)
    (hd : 2 ^ 40 ∣ b + 17) : P b ↔ P (9 * b - 1) := by
  obtain ⟨k, hk⟩ := triplingDeep_lift (a := 17) (r := 9) hb h9
    hd (by decide) (by decide) (by decide)
  have hb_eq : b = (2 ^ 40 * 9 - 17) + (2 ^ 40 * 9) * k := by
    apply Nat.add_right_cancel (m := 17)
    rw [hk]
    calc
      2 ^ 40 * (9 + 9 * k) = 2 ^ 40 * 9 + (2 ^ 40 * 9) * k := by ring
      _ = ((2 ^ 40 * 9 - 17) + (2 ^ 40 * 9) * k) + 17 := by
        rw [add_right_comm, show (2 ^ 40 * 9 - 17) + 17 = 2 ^ 40 * 9 by decide]
  let w := (2 ^ 34 * 3 ^ 5 * 9 - 62) + (2 ^ 34 * 3 ^ 5 * 9) * k
  let c := (2 ^ 55 * 9 - 14381) + (2 ^ 55 * 9) * k
  let shared := (2 ^ 29 * 3 ^ 7 * 9 - 17) + (2 ^ 29 * 3 ^ 7 * 9) * k
  let hi := (3 ^ 33 * 9 - 1) + (3 ^ 33 * 9) * k
  let lo := (3 ^ 29 * 9 - 1) + (3 ^ 29 * 9) * k
  have hdeep : TriplingDeep b := Or.inr (Or.inr (Or.inl hd))
  have h_weight := triplingWeight_of_deep hdeep
  have h_weight_w : triplingWeight w = w := by
    apply triplingWeight_of_residue (r := 32706)
    · dsimp only [w]
      rw [weightedTripling_mod 32768 (2 ^ 34 * 3 ^ 5 * 9 - 62) (2 ^ 34 * 3 ^ 5 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_w : P w ↔ P (9 * w - 1) := by
    apply hlt w
    · exact weightedTripling_pos (2 ^ 34 * 3 ^ 5 * 9 - 62) (2 ^ 34 * 3 ^ 5 * 9) k (by decide)
    · dsimp only [w]
      rw [weightedTripling_mod 9 (2 ^ 34 * 3 ^ 5 * 9 - 62) (2 ^ 34 * 3 ^ 5 * 9) k (by decide)]
      decide
    · rw [h_weight_w, h_weight, hb_eq]
      exact weightedTripling_weightedLt (2 ^ 34 * 3 ^ 5 * 9 - 62) (2 ^ 34 * 3 ^ 5 * 9) (2 ^ 40 * 9 - 17) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_weight_c : triplingWeight c = c := by
    apply triplingWeight_of_residue (r := 18387)
    · dsimp only [c]
      rw [weightedTripling_mod 32768 (2 ^ 55 * 9 - 14381) (2 ^ 55 * 9) k (by decide)]
      decide
    all_goals decide
  have hc_c : P c ↔ P (9 * c - 1) := by
    apply hlt c
    · exact weightedTripling_pos (2 ^ 55 * 9 - 14381) (2 ^ 55 * 9) k (by decide)
    · dsimp only [c]
      rw [weightedTripling_mod 9 (2 ^ 55 * 9 - 14381) (2 ^ 55 * 9) k (by decide)]
      decide
    · rw [h_weight_c, h_weight, hb_eq]
      exact weightedTripling_weightedLt (2 ^ 55 * 9 - 14381) (2 ^ 55 * 9) (2 ^ 40 * 9 - 17) (2 ^ 40 * 9) k (by decide) (by decide)
  have h_b : shortcutStep^[11] (b) = shared := by
    rw [hb_eq]
    dsimp only [shared]
    exact weightedTripling_affine 11 (2 ^ 40 * 9 - 17) (9 * 2 ^ 29) (2 ^ 29 * 3 ^ 7 * 9 - 17) (2 ^ 29 * 3 ^ 7 * 9)
      (2 ^ 40 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qb : shortcutStep^[40] (9 * b - 1) = hi := by
    rw [hb_eq]
    dsimp only [hi]
    rw [weightedTripling_Q (2 ^ 40 * 9 - 17) (2 ^ 40 * 9) k (by decide)]
    exact weightedTripling_affine 40 (9 * (2 ^ 40 * 9 - 17) - 1) (81) (3 ^ 33 * 9 - 1) (3 ^ 33 * 9)
      (9 * (2 ^ 40 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_w : shortcutStep^[5] (w) = shared := by
    dsimp only [w, shared]
    exact weightedTripling_affine 5 (2 ^ 34 * 3 ^ 5 * 9 - 62) (9 * 2 ^ 29 * 3 ^ 5) (2 ^ 29 * 3 ^ 7 * 9 - 17) (2 ^ 29 * 3 ^ 7 * 9)
      (2 ^ 34 * 3 ^ 5 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qw : shortcutStep^[34] (9 * w - 1) = lo := by
    dsimp only [w, lo]
    rw [weightedTripling_Q (2 ^ 34 * 3 ^ 5 * 9 - 62) (2 ^ 34 * 3 ^ 5 * 9) k (by decide)]
    exact weightedTripling_affine 34 (9 * (2 ^ 34 * 3 ^ 5 * 9 - 62) - 1) (81 * 3 ^ 5) (3 ^ 29 * 9 - 1) (3 ^ 29 * 9)
      (9 * (2 ^ 34 * 3 ^ 5 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_c : shortcutStep^[55] (c) = hi := by
    dsimp only [c, hi]
    exact weightedTripling_affine 55 (2 ^ 55 * 9 - 14381) (9) (3 ^ 33 * 9 - 1) (3 ^ 33 * 9)
      (2 ^ 55 * 9) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  have h_qc : shortcutStep^[55] (9 * c - 1) = lo := by
    dsimp only [c, lo]
    rw [weightedTripling_Q (2 ^ 55 * 9 - 14381) (2 ^ 55 * 9) k (by decide)]
    exact weightedTripling_affine 55 (9 * (2 ^ 55 * 9 - 14381) - 1) (81) (3 ^ 29 * 9 - 1) (3 ^ 29 * 9)
      (9 * (2 ^ 55 * 9)) k (by norm_num)
      (by norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff])
      (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
  calc
    P b ↔ P shared := weightedTripling_label hp h_b
    _ ↔ P w := (weightedTripling_label hp h_w).symm
    _ ↔ P (9 * w - 1) := hc_w
    _ ↔ P lo := weightedTripling_label hp h_qw
    _ ↔ P (9 * c - 1) := (weightedTripling_label hp h_qc).symm
    _ ↔ P c := hc_c.symm
    _ ↔ P hi := weightedTripling_label hp h_c
    _ ↔ P (9 * b - 1) := (weightedTripling_label hp h_qb).symm

#print axioms triplingAgreement_of_deep_zero
#print axioms triplingAgreement_of_deep_minusEight
#print axioms triplingAgreement_of_deep_minusSeventeen

end CollatzConjecture
