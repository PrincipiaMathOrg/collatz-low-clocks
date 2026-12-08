import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Reduction

/-!
# One-even shortcut blocks

The shifted state of a one-even block has a simple divisibility test.
Adjacent tests and a relation between the two real heights identify the
next integer state. This is the local reconstruction used in the dyadic
last-exit route.
-/

namespace CollatzConjecture

open Function

/-- There are p odd inputs, one even input and q more odd inputs, followed
by two odd inputs to certify the endpoint modulo four. -/
def OneEvenShortcutBlock (p q n : ℕ) : Prop :=
  AllOddShortcutPrefix p n ∧ Even (shortcutStep^[p] n) ∧
    AllOddShortcutPrefix (q + 2) (shortcutStep^[p + 1] n)

theorem allOddShortcutPrefix_iff_dvd_add_one {p n : ℕ} :
    AllOddShortcutPrefix p n ↔ 2 ^ p ∣ n + 1 := by
  refine ⟨?_, allOddShortcutPrefix_of_dvd_add_one⟩
  intro h
  have hc : Nat.Coprime ((2 : ℕ) ^ p) ((3 : ℕ) ^ p) :=
    ((by decide : Nat.Coprime 2 3).pow_left p).pow_right p
  apply hc.dvd_of_dvd_mul_left
  rw [← shortcutIterate_add_one_of_allOdd h]
  exact dvd_mul_right _ _

private theorem shortcutStep_shift_of_even {n : ℕ} (h : Even n) :
    2 * (shortcutStep n + 1) = n + 2 := by
  rw [shortcutStep, if_pos h]
  rw [Nat.even_iff] at h
  omega

private theorem oneEven_shift_through_even {p n : ℕ} (hp : AllOddShortcutPrefix p n)
    (he : Even (shortcutStep^[p] n)) :
    2 ^ (p + 1) * (shortcutStep^[p + 1] n + 1) = 3 ^ p * (n + 1) + 2 ^ p := by
  rw [iterate_succ_apply', pow_succ, mul_assoc, shortcutStep_shift_of_even he,
    ← shortcutIterate_add_one_of_allOdd hp]
  ring

/-- An exact congruence certifies all the parity bits, including the two
odd inputs after the block. -/
theorem oneEvenShortcutBlock_iff_dvd {p q n : ℕ} :
    OneEvenShortcutBlock p q n ↔ 2 ^ (p + q + 3) ∣ 3 ^ p * (n + 1) + 2 ^ p := by
  have hpow : (2 : ℕ) ^ (p + q + 3) = 2 ^ (p + 1) * 2 ^ (q + 2) := by
    rw [← pow_add, show p + 1 + (q + 2) = p + q + 3 by omega]
  constructor
  · rintro ⟨hp, he, hq⟩
    rw [hpow, ← oneEven_shift_through_even hp he]
    exact mul_dvd_mul_left _ (allOddShortcutPrefix_iff_dvd_add_one.mp hq)
  · intro h
    have hhc : Nat.Coprime ((2 : ℕ) ^ p) ((3 : ℕ) ^ p) :=
      ((by decide : Nat.Coprime 2 3).pow_left p).pow_right p
    have hpreDiv : (2 : ℕ) ^ p ∣ n + 1 := by
      apply hhc.dvd_of_dvd_mul_left
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr
        ((Nat.pow_dvd_pow 2 (show p ≤ p + q + 3 by omega)).trans h)
    have hp := allOddShortcutPrefix_of_dvd_add_one hpreDiv
    have hsplit : (2 : ℕ) ^ p * 2 ∣ 2 ^ p * (shortcutStep^[p] n + 2) := by
      rw [← pow_succ, ← show 2 ^ p * (shortcutStep^[p] n + 2) =
        3 ^ p * (n + 1) + 2 ^ p by rw [← shortcutIterate_add_one_of_allOdd hp]; ring]
      exact (Nat.pow_dvd_pow 2 (show p + 1 ≤ p + q + 3 by omega)).trans h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity) hsplit
    have he : Even (shortcutStep^[p] n) := by
      rw [Nat.even_iff]
      omega
    rw [hpow, ← oneEven_shift_through_even hp he] at h
    exact ⟨hp, he, allOddShortcutPrefix_of_dvd_add_one
      (Nat.dvd_of_mul_dvd_mul_left (by positivity) h)⟩

private theorem oneEven_split (p q n : ℕ) :
    shortcutStep^[p + q + 1] n = shortcutStep^[q] (shortcutStep^[p + 1] n) := by
  rw [show p + q + 1 = q + (p + 1) by omega, iterate_add_apply]

/-- The block's shifted endpoint is given by its exact affine equation. -/
theorem oneEvenShortcutBlock_endpoint {p q n : ℕ} (h : OneEvenShortcutBlock p q n) :
    2 ^ (p + q + 1) * (shortcutStep^[p + q + 1] n + 1) =
      3 ^ (p + q) * (n + 1) + 2 ^ p * 3 ^ q := by
  obtain ⟨hp, he, hq⟩ := h
  have htail : AllOddShortcutPrefix q (shortcutStep^[p + 1] n) :=
    fun i hi => hq i (by omega)
  rw [oneEven_split, show p + q + 1 = (p + 1) + q by omega, pow_add,
    mul_assoc, shortcutIterate_add_one_of_allOdd htail, pow_add]
  rw [mul_left_comm, oneEven_shift_through_even hp he]
  ring

theorem four_dvd_oneEvenShortcutBlock_endpoint {p q n : ℕ} (h : OneEvenShortcutBlock p q n) :
    4 ∣ shortcutStep^[p + q + 1] n + 1 := by
  change (2 : ℕ) ^ 2 ∣ shortcutStep^[p + q + 1] n + 1
  apply allOddShortcutPrefix_iff_dvd_add_one.mp
  intro i hi
  rw [oneEven_split, ← iterate_add_apply]
  exact h.2.2 (i + q) (by omega)

/-- At least three odd inputs in a one-even block make its endpoint strictly larger. -/
theorem lt_oneEvenShortcutBlock_endpoint {p q n : ℕ} (h : OneEvenShortcutBlock p q n)
    (hlen : 3 ≤ p + q) : n < shortcutStep^[p + q + 1] n := by
  have hp : (2 : ℕ) ^ (p + q + 1) < 3 ^ (p + q) := by
    obtain ⟨a, ha⟩ : ∃ a, p + q = 3 + a := ⟨p + q - 3, by omega⟩
    rw [ha, show 3 + a + 1 = 4 + a by omega, pow_add, pow_add]
    calc
      (2 : ℕ) ^ 4 * 2 ^ a < 3 ^ 3 * 2 ^ a :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 3 ^ 3 * 3 ^ a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) a)
  have ht := Nat.mul_lt_mul_of_pos_right hp (show 0 < n + 1 by omega)
  have hm := oneEvenShortcutBlock_endpoint h
  have hb : 2 ^ (p + q + 1) * (n + 1) <
      2 ^ (p + q + 1) * (shortcutStep^[p + q + 1] n + 1) := by
    rw [hm]
    exact ht.trans_le (Nat.le_add_right _ _)
  exact Nat.lt_of_succ_lt_succ (Nat.lt_of_mul_lt_mul_left hb)

/-- If two certified heights have the expected real ratio, their shifted
integer parts are successive states of the shortcut map through the first block. -/
theorem shortcutIterate_eq_of_adjacent_oneEven_blocks
    {p q p' q' n n' : ℕ} {v v' : ℝ}
    (hp : 2 ≤ p) (hp' : 2 ≤ p') (hmax : p + q ≤ 4)
    (h : OneEvenShortcutBlock p q n) (h' : OneEvenShortcutBlock p' q' n')
    (hv : (n : ℝ) + 1 ≤ v ∧ v < (n : ℝ) + 2)
    (hv' : (n' : ℝ) + 1 ≤ v' ∧ v' < (n' : ℝ) + 2)
    (hratio : (2 : ℝ) ^ (p + q + 1) * v' = (3 : ℝ) ^ (p + q) * v) :
    shortcutStep^[p + q + 1] n = n' := by
  let y := shortcutStep^[p + q + 1] n
  let D : ℝ := 2 ^ (p + q + 1)
  let P : ℝ := 3 ^ (p + q)
  let C : ℝ := 2 ^ p * 3 ^ q
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPmax : P ≤ 3 * D := by
    dsimp [P, D]
    generalize p + q = d at hmax ⊢
    interval_cases d <;> norm_num
  have hCmax : C ≤ 2 * D := by
    have hq : q ≤ 2 := by omega
    have hb : (3 : ℝ) ^ q ≤ 2 * 2 ^ (q + 1) := by interval_cases q <;> norm_num
    dsimp [C, D]
    calc
      (2 : ℝ) ^ p * 3 ^ q ≤ 2 ^ p * (2 * 2 ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * 2 ^ (p + q + 1) := by
        rw [show p + q + 1 = p + (q + 1) by omega, pow_add]
        ring
  have hstep : D * ((y : ℝ) + 1) = P * ((n : ℝ) + 1) + C := by
    dsimp [D, P, C, y]
    exact_mod_cast oneEvenShortcutBlock_endpoint h
  let e := v - ((n : ℝ) + 1)
  let e' := v' - ((n' : ℝ) + 1)
  have hdiff : D * ((n' : ℝ) - y) = P * e - D * e' - C := by
    change D * v' = P * v at hratio
    dsimp [e, e']
    linear_combination hratio - hstep
  have hep : 0 ≤ P * e := mul_nonneg hP.le (sub_nonneg.mpr hv.1)
  have heq : 0 ≤ D * e' := mul_nonneg hD.le (sub_nonneg.mpr hv'.1)
  have hesp : P * e < 3 * D := by
    have hp₁ : e < 1 := by dsimp [e]; linarith [hv.2]
    exact (by simpa using mul_lt_mul_of_pos_left hp₁ hP : P * e < P).trans_le hPmax
  have hesq : D * e' < D := by
    have hq₁ : e' < 1 := by dsimp [e']; linarith [hv'.2]
    simpa using mul_lt_mul_of_pos_left hq₁ hD
  have hlt : (n' : ℝ) < (y : ℝ) + 4 := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show 4 ≤ (n' : ℝ) - y by linarith) hD.le
    linarith
  have hgt : (y : ℝ) < (n' : ℝ) + 4 := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left (show (n' : ℝ) - y ≤ -4 by linarith) hD.le
    linarith
  have hnlt : n' < y + 4 := by exact_mod_cast hlt
  have hngt : y < n' + 4 := by exact_mod_cast hgt
  obtain ⟨a, ha⟩ := four_dvd_oneEvenShortcutBlock_endpoint h
  have hpre : AllOddShortcutPrefix 2 n' := fun i hi => h'.1 i (by omega)
  obtain ⟨b, hb⟩ := allOddShortcutPrefix_iff_dvd_add_one.mp hpre
  change y + 1 = 4 * a at ha
  change n' + 1 = 4 * b at hb
  show y = n'
  omega

/-- An infinite family of adjacent modular tests and their real ratios
would give an unbounded ordinary Collatz orbit. -/
theorem not_noDivergentOrbit_of_oneEven_modular_family {n p q : ℕ → ℕ} {v : ℕ → ℝ}
    (hn : 0 < n 0) (hp : ∀ i, 2 ≤ p i) (hlen : ∀ i, 3 ≤ p i + q i ∧ p i + q i ≤ 4)
    (htest : ∀ i, 2 ^ (p i + q i + 3) ∣ 3 ^ p i * (n i + 1) + 2 ^ p i)
    (hv : ∀ i, (n i : ℝ) + 1 ≤ v i ∧ v i < (n i : ℝ) + 2)
    (hratio : ∀ i, (2 : ℝ) ^ (p i + q i + 1) * v (i + 1) =
      (3 : ℝ) ^ (p i + q i) * v i) : ¬NoDivergentOrbit := by
  have hblocks (i : ℕ) := oneEvenShortcutBlock_iff_dvd.mpr (htest i)
  have hnext (i : ℕ) : shortcutStep^[p i + q i + 1] (n i) = n (i + 1) :=
    shortcutIterate_eq_of_adjacent_oneEven_blocks (hp i) (hp (i + 1)) (hlen i).2
      (hblocks i) (hblocks (i + 1)) (hv i) (hv (i + 1)) (hratio i)
  have hgt (i : ℕ) : n i < n (i + 1) := by
    rw [← hnext i]
    exact lt_oneEvenShortcutBlock_endpoint (hblocks i) (hlen i).1
  have hle (i : ℕ) : i ≤ n i := by
    induction i with
    | zero => omega
    | succ i hi => have ht := hgt i; omega
  let t : ℕ → ℕ := Nat.rec 0 (fun i previous => p i + q i + 1 + previous)
  have horbit (i : ℕ) : shortcutStep^[t i] (n 0) = n i := by
    induction i with
    | zero => rfl
    | succ i hi =>
      change shortcutStep^[p i + q i + 1 + t i] (n 0) = n (i + 1)
      rw [iterate_add_apply, hi, hnext i]
  intro hbound
  obtain ⟨B, hB⟩ := hbound (n 0) hn
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate (t (B + 1)) (n 0)
  rw [horbit] at hk
  have ht := hB k
  rw [hk] at ht
  have hs := hle (B + 1)
  omega

#print axioms allOddShortcutPrefix_iff_dvd_add_one
#print axioms oneEvenShortcutBlock_iff_dvd
#print axioms oneEvenShortcutBlock_endpoint
#print axioms four_dvd_oneEvenShortcutBlock_endpoint
#print axioms lt_oneEvenShortcutBlock_endpoint
#print axioms shortcutIterate_eq_of_adjacent_oneEven_blocks
#print axioms not_noDivergentOrbit_of_oneEven_modular_family

end CollatzConjecture
