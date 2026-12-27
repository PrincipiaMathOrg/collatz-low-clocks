import Mathlib

namespace CollatzConjecture.SparseCylinderFitsCount

/-- `t(k) = 17 + 243k` (note n-62be44a616). -/
def tval (k : ℕ) : ℕ := 17 + 243 * k

/-- Fits at level `N` (note n-62be44a616): `2^(4N+100)` divides `t(k)` and
`t(k)` lies in `[2^(4N+100), 2^(4N+100) * 3^(N+5))`. -/
def Fits (N k : ℕ) : Prop :=
  2 ^ (4 * N + 100) ∣ tval k ∧ 2 ^ (4 * N + 100) ≤ tval k ∧
    tval k < 2 ^ (4 * N + 100) * 3 ^ (N + 5)

instance (N k : ℕ) : Decidable (Fits N k) :=
  decidable_of_iff (2 ^ (4 * N + 100) ∣ tval k ∧ 2 ^ (4 * N + 100) ≤ tval k ∧
    tval k < 2 ^ (4 * N + 100) * 3 ^ (N + 5)) Iff.rfl

/-- Number of residues `a` modulo `m` below `m * q` is exactly `q`. -/
theorem card_filter_mod_range_mul {m q a : ℕ} (hm : 0 < m) (ha : a < m) :
    ((Finset.range (m * q)).filter (fun s => s % m = a)).card = q := by
  conv_rhs => rw [← Finset.card_range q]
  apply Finset.card_bij (fun s _ => s / m)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hs.1)
  · intro s1 hs1 s2 hs2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hs1 hs2
    have e1 := Nat.div_add_mod s1 m
    have e2 := Nat.div_add_mod s2 m
    rw [hs1.2, h] at e1
    rw [hs2.2] at e2
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    refine ⟨a + m * t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : m * (t + 1) ≤ m * q := Nat.mul_le_mul_left m ht
        have h2 : m * (t + 1) = m * t + m := by ring
        omega
      · rw [add_comm a (m * t), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    · rw [add_comm a (m * t), Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]

/-- The cylinder condition `k = 1 [MOD 3^11]` is the congruence
`t(k) = 260 [MOD 3^16]`. -/
theorem tval_mod_eq_iff (k : ℕ) :
    tval k % 43046721 = 260 ↔ k % 177147 = 1 := by
  unfold tval
  omega

/-- `(2^(4N+100) * s) % 3^16 = 260` holds exactly on one residue class
`s0` modulo `3^16`. -/
theorem exists_pow_two_residue (N : ℕ) :
    ∃ s0 : ℕ, s0 < 43046721 ∧ ∀ s : ℕ,
      (2 ^ (4 * N + 100) * s) % 43046721 = 260 ↔ s % 43046721 = s0 := by
  have hcop : Nat.Coprime (2 ^ (4 * N + 100)) 43046721 := by
    rw [show (43046721 : ℕ) = 3 ^ 16 by norm_num]
    exact ((by decide : Nat.Coprime 2 3).pow_left (4 * N + 100)).pow_right 16
  classical
  have hmpos : 0 < 43046721 := by norm_num
  haveI : NeZero 43046721 := ⟨by omega⟩
  set u := ZMod.unitOfCoprime (2 ^ (4 * N + 100)) hcop with hu_def
  have hu : ((u : (ZMod 43046721)ˣ) : ZMod 43046721) =
      ((2 ^ (4 * N + 100) : ℕ) : ZMod 43046721) :=
    ZMod.coe_unitOfCoprime _ _
  set s0z : ZMod 43046721 := (((u⁻¹ : (ZMod 43046721)ˣ) : ZMod 43046721)) * 260 with hs0z
  refine ⟨s0z.val, ZMod.val_lt s0z, ?_⟩
  intro s
  have hmod : ((2 ^ (4 * N + 100) * s) % 43046721 = 260) ↔
      (((2 ^ (4 * N + 100) * s : ℕ) : ZMod 43046721) = 260) := by
    have h260 : ((260 : ℕ) : ZMod 43046721) = 260 := by norm_num
    rw [← h260, ZMod.natCast_eq_natCast_iff]
    show ((2 ^ (4 * N + 100) * s) % 43046721 = 260) ↔
      (2 ^ (4 * N + 100) * s) % 43046721 = 260 % 43046721
    rw [show (260 : ℕ) % 43046721 = 260 by norm_num]
  have hcast : (((2 ^ (4 * N + 100) * s : ℕ) : ZMod 43046721)) =
      (u : ZMod 43046721) * ((s : ℕ) : ZMod 43046721) := by
    rw [Nat.cast_mul, ← hu]
  have key : ∀ x : ZMod 43046721, (u : ZMod 43046721) * x = 260 ↔ x = s0z := by
    intro x
    constructor
    · intro h
      have hx : x = (((u⁻¹ : (ZMod 43046721)ˣ) : ZMod 43046721)) *
          ((u : ZMod 43046721) * x) := by
        rw [← mul_assoc]
        simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [hx, h, hs0z, mul_comm]
    · intro h
      rw [h, hs0z, ← mul_assoc]
      simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hval : ((s0z.val : ℕ) : ZMod 43046721) = s0z := by simp
  have hsiff : s % 43046721 = s0z.val ↔ ((s : ℕ) : ZMod 43046721) = s0z := by
    have e : s % 43046721 = s0z.val ↔ s ≡ s0z.val [MOD 43046721] := by
      show s % 43046721 = s0z.val ↔ s % 43046721 = s0z.val % 43046721
      rw [Nat.mod_eq_of_lt (ZMod.val_lt s0z)]
    simp only [e, ← ZMod.natCast_eq_natCast_iff, hval]
  rw [hmod, hcast]
  exact (key _).trans hsiff.symm

set_option maxHeartbeats 1600000 in
/-- Clause (b) for the cylinder `C(1,11) = {k = 1 [MOD 177147]}`: for
`N ≥ 11` there are exactly `3^(N-11)` Fits points in the cylinder
(the count is over all `k` with `Fits N k`, which form a finite set
since `t(k)` is bounded). -/
theorem fits_cylinder_card (N : ℕ) (hN : 11 ≤ N) :
    ((Finset.range (2 ^ (4 * N + 100) * 3 ^ (N + 5))).filter
      (fun k => Fits N k ∧ k % 177147 = 1)).card = 3 ^ (N - 11) := by
  obtain ⟨s0, hs0lt, hs0⟩ := exists_pow_two_residue N
  have hcard_s : ((Finset.range (3 ^ (N + 5))).filter
        (fun s => (2 ^ (4 * N + 100) * s) % 43046721 = 260)).card =
      3 ^ (N - 11) := by
    have hsplit : 3 ^ (N + 5) = 43046721 * 3 ^ (N - 11) := by
      have e : N + 5 = 16 + (N - 11) := by omega
      rw [e, pow_add]
      norm_num
    rw [hsplit]
    have hcong : (Finset.range (43046721 * 3 ^ (N - 11))).filter
          (fun s => (2 ^ (4 * N + 100) * s) % 43046721 = 260)
        = (Finset.range (43046721 * 3 ^ (N - 11))).filter
          (fun s => s % 43046721 = s0) := by
      apply Finset.filter_congr
      intro s _
      exact hs0 s
    rw [hcong]
    exact card_filter_mod_range_mul (by norm_num) hs0lt
  rw [← hcard_s]
  apply Finset.card_bij (fun k _ => tval k / 2 ^ (4 * N + 100))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨-, ⟨hdvd, -, hlt⟩, hcyl⟩ := hk
    refine ⟨?_, ?_⟩
    · have hlt' : tval k < 3 ^ (N + 5) * 2 ^ (4 * N + 100) := by
        rw [mul_comm]; exact hlt
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))).mpr hlt'
    · have hmul : 2 ^ (4 * N + 100) * (tval k / 2 ^ (4 * N + 100)) = tval k :=
        Nat.mul_div_cancel' hdvd
      rw [hmul]
      exact (tval_mod_eq_iff k).mpr hcyl
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have e1 := Nat.mul_div_cancel' hk1.2.1.1
    have e2 := Nat.mul_div_cancel' hk2.2.1.1
    rw [h] at e1
    unfold tval at e1 e2
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hslt, hsmod⟩ := hs
    set A := 2 ^ (4 * N + 100) * s with hA
    have hAmod243 : A % 243 = 17 := by
      have h1 : (A % 43046721) % 243 = 17 := by rw [hsmod]
      rwa [Nat.mod_mod_of_dvd A (by norm_num : 243 ∣ 43046721)] at h1
    have hAge : 17 ≤ A := by
      have h2 : A % 43046721 = 260 := hsmod
      omega
    have hdvd243 : 243 ∣ A - 17 := by omega
    have htval : tval ((A - 17) / 243) = A := by
      unfold tval
      rw [Nat.mul_div_cancel' hdvd243]
      omega
    have hs1 : 1 ≤ s := by
      by_contra h
      push_neg at h
      interval_cases s
      simp [hA] at hsmod
    have hAlt : A < 2 ^ (4 * N + 100) * 3 ^ (N + 5) := by
      rw [hA]
      gcongr
    refine ⟨(A - 17) / 243, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact lt_of_le_of_lt (le_trans (Nat.div_le_self _ _) (Nat.sub_le A 17)) hAlt
      · rw [htval, hA]; exact dvd_mul_right _ _
      · rw [htval, hA]
        calc 2 ^ (4 * N + 100) = 2 ^ (4 * N + 100) * 1 := (mul_one _).symm
          _ ≤ 2 ^ (4 * N + 100) * s := Nat.mul_le_mul_left _ hs1
      · rw [htval]; exact hAlt
      · exact (tval_mod_eq_iff _).mp (by rw [htval]; exact hsmod)
    · rw [htval, hA]
      exact Nat.mul_div_cancel_left s (Nat.pow_pos (by norm_num))

end CollatzConjecture.SparseCylinderFitsCount
