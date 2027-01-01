import Collatz.Community.Ledger.SurvivorCount

/-!
# Digit-word count for the backward two-level map

The digit word of `x` is the sequence of residues `survOrb c t x % 3` for `t < n`.
It determines `x` modulo `3^n` (for every clock `c`, survivor or not), so an
interval of length `3^n` holds at most `|W|` integers whose digit word lies in
any prescribed set `W`. With `W = {1,2}^n` this is `survivors_card_le`; with the
two-level grammar (one forbidden forcing pattern on each clock-1 pair) it
gives the sharper class count for two-level cycles.
-/

namespace CollatzConjecture.SurvivorCount

/-- The first `n` ternary digits of the orbit: `t ↦ survOrb c t x % 3`. -/
def digitWord (c : ℕ → ℕ) (n x : ℕ) : Fin n → ℕ := fun t => survOrb c t x % 3

/-- Equal first `n` digits force congruence modulo `3^n`. -/
theorem digits_modEq (n : ℕ) : ∀ (c : ℕ → ℕ) (x y : ℕ),
    (∀ t < n, survOrb c t x % 3 = survOrb c t y % 3) → x ≡ y [MOD 3^n] := by
  induction n with
  | zero => intro c x y _; simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    intro c x y h
    have h1 : x % 3 = y % 3 := by simpa [survOrb] using h 0 (by omega)
    have h2 : 2^(c 0) * x / 3 ≡ 2^(c 0) * y / 3 [MOD 3^n] := by
      apply ih (fun s => c (s+1))
      intro t ht
      have := h (t+1) (by omega)
      rwa [survOrb_succ, survOrb_succ] at this
    have hr : 2^(c 0) * x % 3 = 2^(c 0) * y % 3 := by
      rw [Nat.mul_mod, h1, ← Nat.mul_mod]
    have hq : 3 * (2^(c 0) * x / 3) ≡ 3 * (2^(c 0) * y / 3) [MOD 3^(n+1)] := by
      rw [pow_succ']; exact Nat.ModEq.mul_left' 3 h2
    have hm : 2^(c 0) * x ≡ 2^(c 0) * y [MOD 3^(n+1)] := by
      have := hq.add_right (2^(c 0) * x % 3)
      rwa [Nat.div_add_mod, hr, Nat.div_add_mod] at this
    have hcop : Nat.gcd (3^(n+1)) (2^(c 0)) = 1 :=
      Nat.Coprime.pow _ _ (by norm_num)
    exact Nat.ModEq.cancel_left_of_coprime hcop hm

/-- The digit word is injective on every interval of length `3^n`. -/
theorem digitWord_injOn (c : ℕ → ℕ) (n a : ℕ) :
    Set.InjOn (digitWord c n) (Finset.Ico a (a + 3^n) : Set ℕ) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
  have hm : x ≡ y [MOD 3^n] := by
    apply digits_modEq n c x y
    intro t ht
    exact congrFun hxy ⟨t, ht⟩
  unfold Nat.ModEq at hm
  rcases le_total x y with hle | hle
  · have hd : (y - x) % 3^n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
    omega
  · have hd : (x - y) % 3^n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) (by omega)
    omega

/-- **Digit-word count.** For any clock `c` and any set `W` of digit words of
length `n`, an interval of length `3^n` contains at most `|W|` integers whose
first `n` orbit digits form a word in `W`. -/
theorem digitWord_card_le (c : ℕ → ℕ) (n a : ℕ) (W : Finset (Fin n → ℕ)) :
    ((Finset.Ico a (a + 3^n)).filter (fun x => digitWord c n x ∈ W)).card ≤ W.card := by
  refine Finset.card_le_card_of_injOn (digitWord c n) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    exact hx.2
  · intro x hx y hy hxy
    rw [Finset.coe_filter] at hx hy
    exact digitWord_injOn c n a hx.1 hy.1 hxy

/-- Product form: if the digit at each date `t` is restricted to a finite set `S t`,
the count is at most `∏ t, |S t|`. -/
theorem digitWord_card_le_prod (c : ℕ → ℕ) (n a : ℕ) (S : Fin n → Finset ℕ) :
    ((Finset.Ico a (a + 3^n)).filter
      (fun x => ∀ t : Fin n, survOrb c t x % 3 ∈ S t)).card ≤ ∏ t, (S t).card := by
  have h := digitWord_card_le c n a (Fintype.piFinset S)
  rw [Fintype.card_piFinset] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext x
  simp [digitWord, Fintype.mem_piFinset]

end CollatzConjecture.SurvivorCount
