import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.Row314OwnThreeFourFive
import Collatz.Community.Ledger.ThreeLowPairRank
import Collatz.Community.Ledger.Row314FootData

/-!
# Two-arm contacts for the full-Foot Family I

Staged slice for lean-3bf2d61970dc (source note n-43237af8fa).

With `C z = 15519538 + 9 * 2 ^ 245 * z` and
`B z = 353658898 + 9 * 3 ^ 20 * 2 ^ 214 * z`, both arms merge:
`T^[85] (C z) = T^[54] (B z)` and
`T^[245] (9 * C z - 1) = T^[214] (9 * B z - 1)`.
Hence `Q P (C z) ↔ Q P (B z)` for every `T`-invariant `P`.
Also `(B z) % 576 = 82`, `(C z) % 2304 = 2098`, and
`¬ Raised (C z)`.

The rank edge and whether any `B z` is Live remain open.
-/

namespace CollatzConjecture.FullFootFamilyIContacts

set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

/-- Affine-iterate lemma: adding `2 ^ k * t` before `k` shortcut steps
adds `3 ^ (odd count) * t` afterwards, since the parity word is unchanged. -/
theorem iterate_add_pow_two_mul (k x t : ℕ) :
    shortcutStep^[k] (x + 2 ^ k * t)
      = shortcutStep^[k] x + 3 ^ shortcutOddCount k x * t := by
  induction k generalizing x t with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have harg : x + 2 ^ (k + 1) * t = x + 2 ^ k * (2 * t) := by ring
    have hcount : shortcutOddCount (k + 1) x
        = shortcutOddCount k x
          + (if Odd (shortcutStep^[k] x) then 1 else 0) := by
      rw [shortcutOddCount_add]
      by_cases hodd : Odd (shortcutStep^[k] x)
      · rw [if_pos hodd]
        have hne : ¬ Even (shortcutStep^[k] x) := Nat.not_even_iff_odd.mpr hodd
        simp [shortcutOddCount, hne]
      · rw [if_neg hodd]
        have hev : Even (shortcutStep^[k] x) := Nat.not_odd_iff_even.mp hodd
        simp [shortcutOddCount, hev]
    rw [harg, Function.iterate_succ_apply', ih, hcount]
    set y := shortcutStep^[k] x with hy
    set u := 3 ^ shortcutOddCount k x * t with hu
    have hstep : shortcutStep (y + 2 * u)
        = shortcutStep y + (if Odd y then 3 * u else u) := by
      by_cases hodd : Odd y
      · have hodd2 := hodd
        have h1 := two_mul_shortcutStep_of_mod_two_eq_one (Nat.odd_iff.mp hodd2)
        obtain ⟨m, hm⟩ := hodd
        have h2 : (y + 2 * u) % 2 = 1 := by omega
        have h3 := two_mul_shortcutStep_of_mod_two_eq_one h2
        rw [if_pos hodd2]
        omega
      · have heven : y % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
        have h1 := two_mul_shortcutStep_of_mod_two_eq_zero heven
        obtain ⟨m, hm⟩ : Even y := Nat.even_iff.mpr heven
        have h2 : (y + 2 * u) % 2 = 0 := by omega
        have h3 := two_mul_shortcutStep_of_mod_two_eq_zero h2
        rw [if_neg hodd]
        omega
    rw [show 3 ^ shortcutOddCount k x * (2 * t) = 2 * u by ring, hstep]
    have hsucc : shortcutStep^[k + 1] x = shortcutStep y := by
      rw [Function.iterate_succ_apply']
    by_cases hodd : Odd y
    · rw [if_pos hodd, if_pos hodd, hsucc, hu]
      ring
    · rw [if_neg hodd, if_neg hodd, hsucc, hu]
      ring

/-- Family I donor. -/
def C (z : ℕ) : ℕ := 15519538 + 9 * 2 ^ 245 * z

/-- Family I buyer. -/
def B (z : ℕ) : ℕ := 353658898 + 9 * 3 ^ 20 * 2 ^ 214 * z

theorem contact_one (z : ℕ) :
    shortcutStep^[85] (C z) = shortcutStep^[54] (B z) := by
  have hC : C z = 15519538 + 2 ^ 85 * (9 * 2 ^ 160 * z) := by
    unfold C; ring
  have hB : B z = 353658898 + 2 ^ 54 * (9 * 3 ^ 20 * 2 ^ 160 * z) := by
    unfold B; ring
  rw [hC, hB, iterate_add_pow_two_mul, iterate_add_pow_two_mul]
  have h1 : shortcutStep^[85] 15519538 = 1 := by decide +kernel
  have h2 : shortcutOddCount 85 15519538 = 36 := by decide +kernel
  have h3 : shortcutStep^[54] 353658898 = 1 := by decide +kernel
  have h4 : shortcutOddCount 54 353658898 = 16 := by decide +kernel
  rw [h1, h2, h3, h4]
  ring

theorem contact_two (z : ℕ) :
    shortcutStep^[245] (9 * C z - 1) = shortcutStep^[214] (9 * B z - 1) := by
  have hC : 9 * C z - 1 = (9 * 15519538 - 1) + 2 ^ 245 * (81 * z) := by
    unfold C; ring_nf; omega
  have hB : 9 * B z - 1
      = (9 * 353658898 - 1) + 2 ^ 214 * (81 * 3 ^ 20 * z) := by
    unfold B; ring_nf; omega
  rw [hC, hB, iterate_add_pow_two_mul, iterate_add_pow_two_mul]
  have h1 : shortcutStep^[245] (9 * 15519538 - 1) = 1 := by decide +kernel
  have h2 : shortcutOddCount 245 (9 * 15519538 - 1) = 135 := by decide +kernel
  have h3 : shortcutStep^[214] (9 * 353658898 - 1) = 1 := by decide +kernel
  have h4 : shortcutOddCount 214 (9 * 353658898 - 1) = 115 := by decide +kernel
  rw [h1, h2, h3, h4]
  ring

theorem contacts (z : ℕ) :
    shortcutStep^[85] (C z) = shortcutStep^[54] (B z)
      ∧ shortcutStep^[245] (9 * C z - 1)
        = shortcutStep^[214] (9 * B z - 1) :=
  ⟨contact_one z, contact_two z⟩

/-- `P` is unchanged along iterates if it is invariant under one step. -/
theorem invariant_iterate {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hP n).trans (ih (shortcutStep n))

theorem q_iff {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    ThreeLowPairRank.Q P (C z) ↔ ThreeLowPairRank.Q P (B z) := by
  have h1 : P (C z) ↔ P (B z) := by
    calc P (C z) ↔ P (shortcutStep^[85] (C z)) := invariant_iterate hP 85 _
      _ = P (shortcutStep^[54] (B z)) := by rw [contact_one z]
      _ ↔ P (B z) := (invariant_iterate hP 54 _).symm
  have h2 : P (9 * C z - 1) ↔ P (9 * B z - 1) := by
    calc P (9 * C z - 1) ↔ P (shortcutStep^[245] (9 * C z - 1)) :=
          invariant_iterate hP 245 _
      _ = P (shortcutStep^[214] (9 * B z - 1)) := by rw [contact_two z]
      _ ↔ P (9 * B z - 1) := (invariant_iterate hP 214 _).symm
  unfold ThreeLowPairRank.Q
  exact iff_congr h1 h2

theorem residues (z : ℕ) :
    B z % 576 = 82 ∧ C z % 2304 = 2098 ∧ C z % 4608 = 4402
      ∧ C z % 9216 = 9010 ∧ C z % 9437184 = 6082354 := by
  have hB : (9 * 3 ^ 20 * 2 ^ 214 * z) % 576 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use 3 ^ 20 * 2 ^ 208 * z
    ring
  have hC1 : (9 * 2 ^ 245 * z) % 2304 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use 2 ^ 237 * z
    ring
  have hC2 : (9 * 2 ^ 245 * z) % 4608 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use 2 ^ 236 * z
    ring
  have hC3 : (9 * 2 ^ 245 * z) % 9216 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use 2 ^ 235 * z
    ring
  have hC4 : (9 * 2 ^ 245 * z) % 9437184 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    use 2 ^ 225 * z
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold B; rw [Nat.add_mod, hB] 
  · unfold C; rw [Nat.add_mod, hC1] 
  · unfold C; rw [Nat.add_mod, hC2] 
  · unfold C; rw [Nat.add_mod, hC3] 
  · unfold C; rw [Nat.add_mod, hC4] 

theorem not_raised (z : ℕ) : ¬ Row314OwnThreeFourFive.Raised (C z) := by
  have r := residues z
  unfold Row314OwnThreeFourFive.Raised
  omega

/-- Full Foot coverage: gate `b81_52[0]` has form `⟨15519538, 9437184⟩`,
and `C z % 9437184 = 15519538 % 9437184` by `residues`. -/
theorem foot_C (z : ℕ) : Row314FootRank.Foot (C z) := by
  refine ⟨Row314FootRank.b81_52, Row314FootRank.CompanionBook.of81_52,
    ⟨⟨15519538, 9437184⟩, 20, false⟩, List.Mem.head _, ?_⟩
  show C z % 9437184 = 15519538 % 9437184
  rw [(residues z).2.2.2.2]

#print axioms contacts
#print axioms q_iff
#print axioms residues
#print axioms not_raised
#print axioms foot_C

end CollatzConjecture.FullFootFamilyIContacts
