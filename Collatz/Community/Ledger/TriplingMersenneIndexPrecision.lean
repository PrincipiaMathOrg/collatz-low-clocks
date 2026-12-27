import Mathlib

/-! Exact binary index precision of the Mersenne center powers. -/
namespace CollatzConjecture.TriplingMersenneIndexPrecision

def centerPower (j : ℕ) : ℕ := 3^(250+4374*j)

private theorem one_modEq_pow (k d : ℕ) :
    1 ≡ 9^d [MOD 2^(k+3)] ↔ 2^k ∣ d := by
  have val : emultiplicity (2 : ℤ) (9^d-1) = (3 : ℕ∞) + emultiplicity (2 : ℤ) d := by
    have e : emultiplicity (2 : ℤ) (9-1) = 3 :=
      emultiplicity_eq_of_dvd_of_not_dvd (k:=3) (by decide) (by decide)
    simpa only [one_pow, e] using Int.two_pow_sub_pow' (x:=9) (y:=1) d (by decide) (by decide)
  rw [Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast (m := 2^k) (n := d)]
  push_cast
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, val]
  rw [Nat.cast_add, add_comm (k : ℕ∞)]
  exact ENat.add_le_add_iff_left (by decide)

private theorem powers_ordered (k a d : ℕ) :
    9^a ≡ 9^(a+d) [MOD 2^(k+3)] ↔ a ≡ a+d [MOD 2^k] := by
  have cop : Nat.Coprime (2^(k+3)) (9^a) :=
    ((show Nat.Coprime 2 9 by decide).pow_left (k+3)).pow_right a
  rw [pow_add 9 a d, Nat.modEq_iff_dvd' (show a ≤ a+d by omega), Nat.add_sub_cancel_left]
  constructor
  · intro h
    apply (one_modEq_pow k d).mp
    apply Nat.ModEq.cancel_left_of_coprime cop
    simpa only [Nat.mul_one] using h
  · intro h
    simpa only [Nat.mul_one] using ((one_modEq_pow k d).mpr h).mul_left (9^a)

theorem nine_powers (k a b : ℕ) :
    9^a ≡ 9^b [MOD 2^(k+3)] ↔ a ≡ b [MOD 2^k] := by
  rcases le_total a b with hab | hba
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
    exact powers_ordered k a d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hba
    exact ⟨fun h => ((powers_ordered k b d).mp h.symm).symm,
      fun h => ((powers_ordered k b d).mpr h.symm).symm⟩

private theorem center_eq (j : ℕ) : centerPower j = 9^(125+2187*j) := by
  unfold centerPower
  rw [show 250+4374*j=2*(125+2187*j) by omega, pow_mul]
  norm_num

/-- The powers distinguish exactly the first `k` binary digits of the index. -/
theorem precision (k j j' : ℕ) :
    centerPower j ≡ centerPower j' [MOD 2^(k+3)] ↔ j ≡ j' [MOD 2^k] := by
  rw [center_eq, center_eq, nine_powers]
  have cop : Nat.Coprime (2^k) 2187 := (show Nat.Coprime 2 2187 by decide).pow_left k
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 125 h),
    fun h => (h.mul_left 2187).add_left 125⟩

theorem center_mod_eight (j : ℕ) : centerPower j % 8 = 1 := by
  rw [center_eq]
  exact ((one_modEq_pow 0 _).mpr (one_dvd _)).symm

/-- Each residue congruent to 1 modulo 8 has exactly one index in a full period. -/
theorem full_image (k r : ℕ) (hr : r%8 = 1) :
    ∃! j : Fin (2^k), centerPower j ≡ r [MOD 2^(k+3)] := by
  let M := 2^(k+3)
  have hM : M = 2^k*8 := by dsimp [M]; rw [pow_add]; rfl
  have pos : 0<M := by dsimp [M]; positivity
  have dvdM : 8 ∣ M := ⟨2^k, by rw [hM, mul_comm]⟩
  have divlt (w : ℕ) : w%M/8 < 2^k := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<8)).mpr
    exact (Nat.mod_lt w pos).trans_eq hM
  let f : Fin (2^k) → Fin (2^k) := fun j => ⟨centerPower j % M / 8, divlt _⟩
  have fininj (i j : Fin (2^k)) (h : centerPower i ≡ centerPower j [MOD M]) : i = j := by
    have eqn := (precision k i j).mp h
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using eqn
  have injective : Function.Injective f := by
    intro i j eqn
    have h : centerPower i % M / 8 = centerPower j % M / 8 := congrArg Fin.val eqn
    have hi := (Nat.mod_mod_of_dvd (centerPower i) dvdM).trans (center_mod_eight i)
    have hj := (Nat.mod_mod_of_dvd (centerPower j) dvdM).trans (center_mod_eight j)
    apply fininj i j
    change centerPower i % M = centerPower j % M
    omega
  obtain ⟨j, eqn⟩ := Finite.surjective_of_injective injective ⟨r % M / 8, divlt _⟩
  have h : centerPower j % M / 8 = r % M / 8 := congrArg Fin.val eqn
  have hj := (Nat.mod_mod_of_dvd (centerPower j) dvdM).trans (center_mod_eight j)
  have hr' := (Nat.mod_mod_of_dvd r dvdM).trans hr
  have hit : centerPower j ≡ r [MOD M] := by change centerPower j % M = r % M; omega
  exact ⟨j, hit, fun j' h' => fininj j' j (h'.trans hit.symm)⟩

#print axioms precision
#print axioms full_image
end CollatzConjecture.TriplingMersenneIndexPrecision
