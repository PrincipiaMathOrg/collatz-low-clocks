import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.SignedShortcutClock

namespace CollatzConjecture.Row314ShieldPowerWindow

open Function
/-! Port of the locally verified Row314ShieldPowerWindow.lean (note n-4bd9a0227b,
SHA-256 ec79916b...). The unlanded import Row314Depth15PositivePairs supplied only the
two physical arms `lower` and `upper`; they are defined here with the same values, and
`lower_physical` ties `lower v` to the actual row-314 parameter
`Row314CommonRank.parent (liftIndex v)` with the lift of n-e582fa1966. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

/-- Lift of the depth-15 Shield ray to the row-314 height index (n-e582fa1966). -/
abbrev liftIndex (v : ℕ) : ℕ := 440167633289216 + 641959232274432 * v

/-- Buyer arm B(v) of the Shield ray. -/
def lower (v : ℕ) : ℕ := 126768278387294290 + 184884258895036416 * v

/-- Companion arm 9B(v)-1. -/
def upper (v : ℕ) : ℕ := 9 * lower v - 1

theorem lower_physical (v : ℕ) : Row314CommonRank.parent (liftIndex v) = lower v := by
  unfold Row314CommonRank.parent liftIndex lower
  ring

theorem upper_eq (v : ℕ) : upper v = 9 * lower v - 1 := rfl

def upperSection (v : ℕ) : ℕ := 11434924882485926 + 3 ^ 34 * v
def lowerSection (v : ℕ) : ℕ := 102914323942373318 + 3 ^ 36 * v

theorem sections_affine_identity (v : ℕ) : lowerSection v + 16 = 9 * upperSection v := by
  unfold lowerSection upperSection
  norm_num
  ring

theorem sections_physical (v : ℕ) :
    shortcutStep^[32] (lower v) = lowerSection v ∧
    shortcutStep^[32] (upper v) = upperSection v := by
  constructor
  · have h : lower v = 126768278387294290 + 2 ^ 32 * (3 ^ 16 * v) := by
      unfold lower
      norm_num
      ring
    rw [h, shortcutIterate_add_pow,
      show shortcutStep^[32] 126768278387294290 = 102914323942373318 by decide +kernel,
      show shortcutSlope 32 126768278387294290 = 3 ^ 20 by decide +kernel]
    unfold lowerSection
    norm_num
    ring
  · have h : upper v = 1140914505485648609 + 2 ^ 32 * (3 ^ 18 * v) := by
      unfold upper lower
      omega
    rw [h, shortcutIterate_add_pow,
      show shortcutStep^[32] 1140914505485648609 = 11434924882485926 by decide +kernel,
      show shortcutSlope 32 1140914505485648609 = 3 ^ 16 by decide +kernel]
    unfold upperSection
    norm_num
    ring

def baseExponent : ℕ := 4660752673333329
def exponentPeriod : ℕ := 11118121133111046
def fixedModulus : ℕ := 3 ^ 34
def exponentAt (q : ℕ) : ℕ := baseExponent + exponentPeriod * q

theorem pow_mod_certificate :
    Nat.powMod 2 baseExponent fixedModulus = 11434924882485926 ∧
    Nat.powMod 2 exponentPeriod fixedModulus = 1 ∧
    Nat.powMod 2 (exponentPeriod / 2) fixedModulus ≠ 1 ∧
    Nat.powMod 2 (exponentPeriod / 3) fixedModulus ≠ 1 := by
  decide +kernel

private theorem mod_power_progression (k L m A q : ℕ)
    (ha : Nat.powMod 2 k m = A) (hb : Nat.powMod 2 L m = 1)
    (hA : A < m) (hm : 1 < m) : (2 : ℕ) ^ (k + L * q) % m = A := by
  rw [Nat.powMod_def] at ha hb
  calc
    _ = (2^k * (2^L)^q) % m := by rw [pow_add, pow_mul]
    _ = ((2^k % m) * ((2^L)^q % m)) % m := Nat.mul_mod _ _ _
    _ = (A * ((2^L % m)^q % m)) % m := by rw [ha, Nat.pow_mod]
    _ = A := by rw [hb, one_pow, Nat.mod_eq_of_lt hm, mul_one, Nat.mod_eq_of_lt hA]

theorem exponentAt_mod (q : ℕ) : (2 : ℕ) ^ exponentAt q % fixedModulus = 11434924882485926 :=
  mod_power_progression baseExponent exponentPeriod fixedModulus 11434924882485926 q
    pow_mod_certificate.1 pow_mod_certificate.2.1 (by decide) (by decide)

def witness (q : ℕ) : ℕ := 2 ^ exponentAt q / fixedModulus

theorem witness_section (q : ℕ) : upperSection (witness q) = 2 ^ exponentAt q := by
  have h := Nat.mod_add_div (2 ^ exponentAt q) fixedModulus
  rw [exponentAt_mod] at h
  exact h

private theorem step_double (n : ℕ) : shortcutStep (2*n) = n := by
  rw [shortcutStep, ite_eq_left ⟨n, by omega⟩]
  omega

private theorem one_step_halving_bound (n : ℕ) : n ≤ 2 * shortcutStep n := by
  unfold shortcutStep
  split_ifs with he
  · obtain ⟨k,hk⟩ := he
    omega
  · have ho : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
    omega

theorem shortcut_halving_bound (n x : ℕ) : x ≤ 2 ^ n * shortcutStep^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ, Nat.mul_assoc]
    exact (ih x).trans (Nat.mul_le_mul_left _ (one_step_halving_bound _))

private theorem upperSection_lower_bound {k v a D : ℕ}
    (hp : upperSection v = 2^k) (hD : D ≤ k)
    (hle : a ≤ v) (hdiv : 2^D ∣ v-a) : 2^D ≤ upperSection a := by
  obtain ⟨t,ht⟩ := hdiv
  have hdiff : v = a + 2 ^ D * t := by omega
  have hsection : upperSection a + 2 ^ D * (3 ^ 34 * t) = 2 ^ k := by
    rw [← hp, hdiff]
    unfold upperSection
    ring
  have hpow : (2:ℕ) ^ D ∣ 2 ^ k := pow_dvd_pow 2 hD
  have hs : 2 ^ D ∣ upperSection a := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right _ _)).2
    rw [hsection]
    exact hpow
  exact Nat.le_of_dvd (by unfold upperSection; positivity) hs

/-- Positive cycle entry on the actual earlier upper arm is too late for the return rule. -/
theorem no_earlier_ready {k v a D : ℕ}
    (hp : upperSection v = 2 ^ k)
    (hle : a < v) (hdiv : 2 ^ D ∣ v-a) :
    2 < shortcutStep^[D+30] (upper a) := by
  have hsmall : v < 2 ^ k := by
    rw [← hp]
    unfold upperSection
    norm_num
    omega
  have hDv : (2 : ℕ) ^ D ≤ v-a := Nat.le_of_dvd (by omega) hdiv
  have hD : D ≤ k := by
    by_contra h
    have hpow : (2 : ℕ) ^ k ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  by_cases h : 2 ≤ D
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show 2+n+30=n+32 by omega, iterate_add_apply, (sections_physical a).2]
    have hb := shortcut_halving_bound n (upperSection a)
    have hl := upperSection_lower_bound hp hD hle.le hdiv
    rw [pow_add, pow_two] at hl
    by_contra! hh
    have hc : 2 ^ n * shortcutStep^[n] (upperSection a) ≤ (2:ℕ)^n * 2 :=
      Nat.mul_le_mul_left _ hh
    have hpos : 0 < (2 : ℕ) ^ n := by positivity
    omega
  · have hk : D + 30 ≤ 31 := by omega
    have hb := shortcut_halving_bound (D+30) (upper a)
    have hc : (2:ℕ) ^ (D+30) ≤ 2^31 := Nat.pow_le_pow_right (by decide) hk
    have hbig : (2:ℕ) ^ 31 * 2 < upper a := by
      unfold upper lower
      norm_num
      omega
    by_contra! hh
    have ht := Nat.mul_le_mul hc hh
    omega

private theorem halve_iterate (n m : ℕ) : shortcutStep^[n] (2 ^ n * m) = m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ, show (2:ℕ)^n * 2 * m = 2 * (2^n*m) by ring,
      step_double, ih]

/-- At the upper hitting clock the physical lower arm is still strictly above the cycle. -/
theorem powerSection_paths {k v : ℕ} (hk : 4 ≤ k) (power : upperSection v = 2^k) :
    shortcutStep^[k+32] (upper v) = 1 ∧
      shortcutStep^[k+32] (lower v) = 9 * 3^(k-4) - 1 := by
  constructor
  · rw [iterate_add_apply, (sections_physical v).2, power]
    simpa using halve_iterate k 1
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [iterate_add_apply, (sections_physical v).1]
    have h := sections_affine_identity v
    rw [power, pow_add] at h
    have hpos : 0 < (2:ℕ)^t := by positivity
    have hl : lowerSection v = 2^4 * (2^t * 9 - 1) := by norm_num at h ⊢; omega
    rw [hl, Nat.add_comm 4 t, iterate_add_apply, halve_iterate,
      adaptive_odd_shift t 9 (by decide), show t + 4 - 4 = t by omega]
    omega

theorem powerSection_no_direct {k v s : ℕ} (hk : 4 ≤ k) (fit : s ≤ k+32)
    (power : upperSection v = 2^k) :
    shortcutStep^[s] (upper v) ≠ shortcutStep^[s] (lower v) := by
  intro h
  have late := congrArg (shortcutStep^[k+32-s]) h
  simp only [← iterate_add_apply, Nat.sub_add_cancel fit] at late
  rw [(powerSection_paths hk power).1, (powerSection_paths hk power).2] at late
  have hpos : 0 < (3:ℕ)^(k-4) := by positivity
  omega

theorem witness_residue (q : ℕ) : witness q % 65536 = 33802 := by
  have hd : (65536 : ℕ) ∣ 2 ^ exponentAt q := by
    rw [show (65536 : ℕ) = 2 ^ 16 by decide]
    apply pow_dvd_pow
    unfold exponentAt
    have : 16 ≤ baseExponent := by decide
    omega
  rw [← witness_section] at hd
  have h₁ : upperSection (witness q) ≡ 0 [MOD 65536] := Nat.modEq_zero_iff_dvd.mpr hd
  have h₂ : upperSection 33802 ≡ 0 [MOD 65536] := by decide
  have h₃ := Nat.ModEq.add_left_cancel' 11434924882485926 (h₁.trans h₂.symm)
  change 3 ^ 34 * witness q ≡ 3 ^ 34 * 33802 [MOD 65536] at h₃
  have h₄ := h₃.mul_left 58297
  have inv : 58297 * 3 ^ 34 ≡ 1 [MOD 65536] := by decide
  have hm : witness q ≡ 33802 [MOD 65536] := by
    have ha := inv.mul_right (witness q)
    have hb := inv.mul_right 33802
    simp only [one_mul] at ha hb
    rw [← mul_assoc, ← mul_assoc] at h₄
    exact ha.symm.trans (h₄.trans hb)
  exact hm

private theorem factor_step (x : ℕ) :
    2 * shortcutStep x ≤ (if Even x then 1 else 4) * x := by
  unfold shortcutStep
  split_ifs with h
  · omega
  · have ho : x % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    omega

theorem endpoint_factor_bound (n x : ℕ) :
    2 ^ n * shortcutStep^[n] x ≤ 4 ^ shortcutOddCount n x * x := by
  induction n generalizing x with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ, shortcutOddCount, pow_add]
    calc
      _ = 2 * (2 ^ n * shortcutStep^[n] (shortcutStep x)) := by ring
      _ ≤ 2 * (4 ^ shortcutOddCount n (shortcutStep x) * shortcutStep x) :=
        Nat.mul_le_mul_left _ (ih _)
      _ = 4 ^ shortcutOddCount n (shortcutStep x) * (2 * shortcutStep x) := by ring
      _ ≤ 4 ^ shortcutOddCount n (shortcutStep x) * ((if Even x then 1 else 4) * x) :=
        Nat.mul_le_mul_left _ (factor_step x)
      _ = _ := by split_ifs <;> simp [mul_assoc]

private theorem suffix_clock_lt_of_ready {j n z : ℕ}
    (ready : shortcutStep^[j] z = 1) (size : z < 2 ^ n) :
    j < n + 2 * shortcutOddCount j z := by
  let o := shortcutOddCount j z
  have hf := endpoint_factor_bound j z
  rw [ready, mul_one] at hf
  have hm : 2 ^ j < (2:ℕ) ^ (n + 2 * o) := calc
    _ ≤ 4 ^ o * z := hf
    _ < 4 ^ o * 2 ^ n := Nat.mul_lt_mul_of_pos_left size (by positivity)
    _ = _ := by rw [pow_add, pow_mul]; norm_num; ring
  by_contra! h
  exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) h) hm

/-- Any ready suffix at an earlier same-ray centre has native defect below k−4. -/
theorem earlier_defects_lt_upper_power {k v a j : ℕ}
    (power : upperSection v = 2 ^ k) (earlier : a < v) (b : Bool)
    (ready : shortcutStep^[j] (if b then upperSection a else lowerSection a) = 1) :
    (j : ℤ) - 2 * shortcutOddCount j (if b then upperSection a else lowerSection a) -
      (if b then 4 else 8) < (k : ℤ) - 4 := by
  have hu : upperSection a < 2 ^ k := by
    rw [← power]
    unfold upperSection
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left earlier (by positivity)) _
  cases b
  · have ha : lowerSection a < (2 : ℕ) ^ (k + 4) := by
      have h := sections_affine_identity a
      rw [pow_add]
      norm_num
      omega
    have c := suffix_clock_lt_of_ready (by simpa using ready) ha
    simp only [Bool.false_eq_true, ite_false]
    exact_mod_cast (show (j : ℤ) - 2 * shortcutOddCount j (lowerSection a) - 8 < (k : ℤ) - 4 by omega)
  · have c := suffix_clock_lt_of_ready (by simpa using ready) hu
    simp only [ite_true]
    exact_mod_cast (show (j : ℤ) - 2 * shortcutOddCount j (upperSection a) - 4 < (k : ℤ) - 4 by omega)

private theorem even_block_count (n m : ℕ) : shortcutOddCount n (2^n * m) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, show (2:ℕ)^n * 2 * m = 2 * (2^n*m) by ring, shortcutOddCount, step_double, ih]
    have he : Even (2 * (2 ^ n * m)) := ⟨2 ^ n * m, by ring⟩
    simp [he]

theorem upper_power_defect {v k : ℕ} (power : upperSection v = 2 ^ k) :
    (k : ℤ) - 2 * shortcutOddCount k (upperSection v) - 4 = (k : ℤ) - 4 := by
  rw [power, ← mul_one ((2:ℕ)^k), even_block_count]
  simp


#print axioms lower_physical
#print axioms pow_mod_certificate
#print axioms witness_section
#print axioms sections_physical
#print axioms no_earlier_ready
#print axioms powerSection_no_direct
#print axioms witness_residue
#print axioms earlier_defects_lt_upper_power
#print axioms upper_power_defect

end CollatzConjecture.Row314ShieldPowerWindow
