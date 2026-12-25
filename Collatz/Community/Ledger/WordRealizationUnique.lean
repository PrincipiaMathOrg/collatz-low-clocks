import Collatz.Community.Ledger.WordRealizationIff

namespace CollatzConjecture.WordRealization

/-- Uniqueness of a realizing start modulo `2 ^ W.length`
(corollary of `realizes_iff`, lean-a46247919f04). -/
theorem realizes_unique_mod {x y : ℕ} {W : List Bool}
    (hx : realizes x W) (hy : realizes y W) :
    x % 2 ^ W.length = y % 2 ^ W.length := by
  set n : ℕ := 2 ^ W.length with hn
  have hn0 : 0 < n := by positivity
  haveI : NeZero n := ⟨hn0.ne'⟩
  have hx' : (3 ^ dcount W * x + cval W) % n = 0 := (realizes_iff W x).mp hx
  have hy' : (3 ^ dcount W * y + cval W) % n = 0 := (realizes_iff W y).mp hy
  have hdx : n ∣ 3 ^ dcount W * x + cval W := Nat.dvd_iff_mod_eq_zero.2 hx'
  have hdy : n ∣ 3 ^ dcount W * y + cval W := Nat.dvd_iff_mod_eq_zero.2 hy'
  have hzx : ((3 ^ dcount W * x + cval W : ℕ) : ZMod n) = 0 := by
    have h := (ZMod.natCast_eq_natCast_iff _ 0 n).2
      (show (3 ^ dcount W * x + cval W) % n = 0 % n by rw [hx', Nat.zero_mod])
    simpa using h
  have hzy : ((3 ^ dcount W * y + cval W : ℕ) : ZMod n) = 0 := by
    have h := (ZMod.natCast_eq_natCast_iff _ 0 n).2
      (show (3 ^ dcount W * y + cval W) % n = 0 % n by rw [hy', Nat.zero_mod])
    simpa using h
  push_cast at hzx hzy
  have hsub : (3 : ZMod n) ^ dcount W * ((x : ZMod n) - y) = 0 := by
    linear_combination hzx - hzy
  have hcop : Nat.Coprime (3 ^ dcount W) n := by
    rw [hn]
    exact Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
  have hunit : IsUnit ((3 : ZMod n) ^ dcount W) := by
    have h := (ZMod.isUnit_iff_coprime (3 ^ dcount W) n).2 hcop
    push_cast at h
    exact h
  have hxy : (x : ZMod n) = y := by
    have := hunit.mul_right_eq_zero.mp hsub
    exact sub_eq_zero.mp this
  exact (ZMod.natCast_eq_natCast_iff x y n).mp hxy

/-- Least-residue form: some `x` realizes `W` iff some
`r < 2 ^ W.length` realizes `W`. -/
theorem exists_realizes_lt {W : List Bool} :
    (∃ x, realizes x W) ↔ ∃ r < 2 ^ W.length, realizes r W := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % 2 ^ W.length, Nat.mod_lt _ (by positivity), ?_⟩
    rw [realizes_iff] at hx ⊢
    have hmodeq : 3 ^ dcount W * (x % 2 ^ W.length) + cval W
        ≡ 3 ^ dcount W * x + cval W [MOD 2 ^ W.length] :=
      Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq x _))
    rw [Nat.ModEq] at hmodeq
    rw [hmodeq, hx]
  · rintro ⟨r, -, hr⟩
    exact ⟨r, hr⟩

end CollatzConjecture.WordRealization
