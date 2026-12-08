import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutForkFirstContact

/-! A chain of smaller origins with changing odd cofactors. The signed
reference crest is `-16`, whose four halvings reach the fixed point `-1`. -/

namespace CollatzConjecture

open Function

def changedCofactorOrigin (P : ℕ) : ℕ := 192 * P - 11

def changedCofactorLanding (P : ℕ) : ℕ := 18 * P - 1

private theorem changedCofactor_parentFormula {P : ℕ} (hP : 0 < P) :
    3 * changedCofactorOrigin P + 1 = 2 ^ 5 * changedCofactorLanding P := by
  unfold changedCofactorOrigin changedCofactorLanding
  norm_num
  omega

/-- Each origin and landing is an odd unit. One odd shortcut and four
halvings take the origin to its landing. -/
theorem changedCofactor_landing {P : ℕ} (hP : 0 < P) :
    Odd (changedCofactorOrigin P) ∧ changedCofactorOrigin P % 3 = 1 ∧
      Odd (changedCofactorLanding P) ∧ changedCofactorLanding P % 3 = 2 ∧
      shortcutStep (changedCofactorOrigin P) = 16 * changedCofactorLanding P ∧
      shortcutStep^[5] (changedCofactorOrigin P) = changedCofactorLanding P := by
  have hOdd : Odd (changedCofactorOrigin P) := by
    rw [Nat.odd_iff]
    unfold changedCofactorOrigin
    omega
  have hFormula := changedCofactor_parentFormula hP
  refine ⟨hOdd, ?_, ?_, ?_, ?_, ?_⟩
  · unfold changedCofactorOrigin
    omega
  · rw [Nat.odd_iff]
    unfold changedCofactorLanding
    omega
  · unfold changedCofactorLanding
    omega
  · simpa using shortcutOddParent_suffix_height hOdd hFormula (j := 0) (by decide : 0 ≤ 4)
  · simpa using shortcutOddParent_suffix_height hOdd hFormula (j := 4) (by decide : 4 ≤ 4)

private theorem changedCofactor_oddPrefix (n m : ℕ) (hm : 0 < m) :
    shortcutStep^[n] (2 ^ n * m - 1) = 3 ^ n * m - 1 := by
  have hpos : 0 < 2 ^ n * m := by positivity
  have hn : 2 ^ n * m - 1 + 1 = 2 ^ n * m := Nat.sub_add_cancel hpos
  have hpre : AllOddShortcutPrefix n (2 ^ n * m - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ n * (2 ^ n * m) = 2 ^ n * (3 ^ n * m) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ n) h
  omega

/-- Exchanging factors of two for factors of three is an actual pure odd
segment starting at the landing. -/
theorem changedCofactor_pureTail (n P : ℕ) (hP : 0 < P) :
    shortcutStep^[n] (changedCofactorLanding (2 ^ n * P)) =
      changedCofactorLanding (3 ^ n * P) := by
  unfold changedCofactorLanding
  rw [show 18 * (2 ^ n * P) = 2 ^ n * (18 * P) by ring,
    show 18 * (3 ^ n * P) = 3 ^ n * (18 * P) by ring]
  exact changedCofactor_oddPrefix n (18 * P) (by positivity)

/-- All intermediate origins reach the same target, with one further odd
shortcut per exchanged factor. -/
theorem changedCofactor_chainHit {i N : ℕ} (hi : i ≤ N) :
    shortcutStep^[5 + i] (changedCofactorOrigin (2 ^ i * 3 ^ (N - i))) =
      changedCofactorLanding (3 ^ N) := by
  have hP : 0 < 2 ^ i * 3 ^ (N - i) := by positivity
  obtain ⟨_, _, _, _, _, hland⟩ := changedCofactor_landing hP
  have hpure := changedCofactor_pureTail i (3 ^ (N - i)) (by positivity)
  rw [← pow_add, Nat.add_sub_of_le hi] at hpure
  rw [Nat.add_comm, iterate_add_apply, hland, hpure]

/-- The extreme origins satisfy the exact power ratio after shifting by
eleven. The alternate origin is strictly smaller for positive depth. -/
theorem changedCofactor_smaller {N : ℕ} (hN : 0 < N) :
    changedCofactorOrigin (2 ^ N) < changedCofactorOrigin (3 ^ N) ∧
      3 ^ N * (changedCofactorOrigin (2 ^ N) + 11) =
        2 ^ N * (changedCofactorOrigin (3 ^ N) + 11) := by
  have hpow : 2 ^ N < 3 ^ N := Nat.pow_lt_pow_left (by decide) hN.ne'
  have htwo : 0 < (2 : ℕ) ^ N := by positivity
  have hthree : 0 < (3 : ℕ) ^ N := by positivity
  unfold changedCofactorOrigin
  constructor
  · omega
  · rw [Nat.sub_add_cancel (by omega : 11 ≤ 192 * 2 ^ N),
      Nat.sub_add_cancel (by omega : 11 ≤ 192 * 3 ^ N)]
    ring

/-- The last origin of the chain first meets the original unbounded path
through a different odd parent. The respective hit clocks are `6+n` and `5`. -/
theorem changedCofactor_chainFirstContact (n : ℕ)
    (hescape : HasUnboundedOrbit (changedCofactorLanding (3 ^ (n + 1)))) :
    shortcutStep^[6 + n] (changedCofactorOrigin (2 ^ (n + 1))) =
        changedCofactorLanding (3 ^ (n + 1)) ∧
      shortcutStep^[5] (changedCofactorOrigin (3 ^ (n + 1))) =
        changedCofactorLanding (3 ^ (n + 1)) ∧
      ∀ i < 6 + n, ∀ j < 5,
        shortcutStep^[i] (changedCofactorOrigin (2 ^ (n + 1))) ≠
          shortcutStep^[j] (changedCofactorOrigin (3 ^ (n + 1))) := by
  have hP : 0 < 2 * 3 ^ n := by positivity
  have hQ : 0 < (3 : ℕ) ^ (n + 1) := by positivity
  obtain ⟨_, _, hp, _, _, _⟩ := changedCofactor_landing hP
  obtain ⟨hq, _, _, _, _, _⟩ := changedCofactor_landing hQ
  have hpHit : shortcutStep^[5 + n] (changedCofactorOrigin (2 ^ (n + 1))) =
      changedCofactorLanding (2 * 3 ^ n) := by
    obtain ⟨_, _, _, _, _, hland⟩ := changedCofactor_landing
      (by positivity : 0 < (2 : ℕ) ^ (n + 1))
    have htail := changedCofactor_pureTail n 2 (by decide)
    rw [show 2 ^ n * 2 = 2 ^ (n + 1) by rw [pow_succ], mul_comm (3 ^ n) 2] at htail
    rw [Nat.add_comm, iterate_add_apply, hland, htail]
  have hpEq : 3 * changedCofactorLanding (2 * 3 ^ n) + 1 =
      2 ^ (0 + 1) * changedCofactorLanding (3 ^ (n + 1)) := by
    unfold changedCofactorLanding
    rw [show (3 : ℕ) ^ (n + 1) = 3 ^ n * 3 by rw [pow_succ]]
    have hh : 0 < (3 : ℕ) ^ n := by positivity
    norm_num
    omega
  have hneq : changedCofactorLanding (2 * 3 ^ n) ≠ changedCofactorOrigin (3 ^ (n + 1)) := by
    unfold changedCofactorOrigin changedCofactorLanding
    rw [show (3 : ℕ) ^ (n + 1) = 3 ^ n * 3 by rw [pow_succ]]
    have hh : 0 < (3 : ℕ) ^ n := by positivity
    omega
  have h := shortcutFork_firstContact_of_independent_prefixes hp hq hneq hescape
    hpHit (show shortcutStep^[0] (changedCofactorOrigin (3 ^ (n + 1))) =
      changedCofactorOrigin (3 ^ (n + 1)) by simp) hpEq (changedCofactor_parentFormula hQ)
    (by decide : 0 ≤ 4)
  simpa only [show 5 + n + 1 = 6 + n by omega, zero_add, Nat.sub_zero, pow_zero, one_mul] using h

#print axioms changedCofactor_landing
#print axioms changedCofactor_pureTail
#print axioms changedCofactor_chainHit
#print axioms changedCofactor_smaller
#print axioms changedCofactor_chainFirstContact

end CollatzConjecture
