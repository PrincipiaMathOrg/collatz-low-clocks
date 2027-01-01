import Collatz.Community.Ledger.EPeakDcThresholdsExt320

/- First-gate v2=9 placement: exact arithmetic core (n-7abd9030ad).
   Mod-729 clock classification t % 486 = 360/361, affine c % 576 = 82
   equivalence, shortcut-map prefix parities, and the successor slope
   exponent 235 + 324m. NOT established here: the slope equation forcing
   J in {8,9} / o = 4 / the S formula, identification of endpoint/Book
   with landed definitions, o_t(9c-1) = 239 + 324m, the successor chain
   exit_J -> endpoint(upper f, t), the rho bound, either row-314
   callback, or ChartAsk. Collatz is not proved. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

namespace CollatzConjecture.FirstGateClassificationCore

/-- Shortcut map: odd step (3x+1)/2, even step x/2. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Gate values: T^8 and T^9 of the two v2=9 gate constants. -/
theorem gate_values :
    T^[8] 4402 = 1394 ∧ T^[9] 4402 = 697 ∧
    T^[8] 9010 = 2852 ∧ T^[9] 9010 = 1426 := by decide

/-- Prefix parities: c % 64 = 18 (in particular c % 576 = 82) forces odd
    iterates exactly at positions 1, 3, 4, 5 among the first six, and
    T^6 c = (81c + 206) / 64, i.e. 64 * T^6 c = 81c + 206. -/
theorem prefix_parities {c : ℕ} (hc : c % 64 = 18) :
    c % 2 = 0 ∧ (T c) % 2 = 1 ∧ (T^[2] c) % 2 = 0 ∧
    (T^[3] c) % 2 = 1 ∧ (T^[4] c) % 2 = 1 ∧ (T^[5] c) % 2 = 1 ∧
    64 * T^[6] c = 81 * c + 206 := by
  obtain ⟨k, hk⟩ : ∃ k, c = 64 * k + 18 := ⟨c / 64, by omega⟩
  subst hk
  have h1 : T (64 * k + 18) = 32 * k + 9 := by
    unfold T; split_ifs with hif <;> omega
  have h2 : T^[2] (64 * k + 18) = 48 * k + 14 := by
    show T (T (64 * k + 18)) = 48 * k + 14
    rw [h1]; unfold T; split_ifs with hif <;> omega
  have h3 : T^[3] (64 * k + 18) = 24 * k + 7 := by
    show T (T^[2] (64 * k + 18)) = 24 * k + 7
    rw [h2]; unfold T; split_ifs with hif <;> omega
  have h4 : T^[4] (64 * k + 18) = 36 * k + 11 := by
    show T (T^[3] (64 * k + 18)) = 36 * k + 11
    rw [h3]; unfold T; split_ifs with hif <;> omega
  have h5 : T^[5] (64 * k + 18) = 54 * k + 17 := by
    show T (T^[4] (64 * k + 18)) = 54 * k + 17
    rw [h4]; unfold T; split_ifs with hif <;> omega
  have h6 : T^[6] (64 * k + 18) = 81 * k + 26 := by
    show T (T^[5] (64 * k + 18)) = 81 * k + 26
    rw [h5]; unfold T; split_ifs with hif <;> omega
  refine ⟨by omega, by rw [h1]; omega, by rw [h2]; omega, by rw [h3]; omega,
    by rw [h4]; omega, by rw [h5]; omega, by rw [h6]; omega⟩

/-- Order of 2 modulo 729 is exactly 486 (finite check on residues). -/
theorem pow_two_mod729_period (t : ℕ) : (2 ^ (t + 486)) % 729 = (2 ^ t) % 729 := by
  have h : 2 ^ 486 ≡ 1 [MOD 729] := by decide
  calc (2 ^ (t + 486)) % 729 = (2 ^ t * 2 ^ 486) % 729 := by rw [pow_add]
    _ = (2 ^ t * 1) % 729 := Nat.ModEq.mul_left _ h
    _ = (2 ^ t) % 729 := by rw [mul_one]

/-- Residue classification, J = 8 constants: the only residue class
    mod 486 with 2^t * a = 6848 (mod 729) for a in {1394, 2852} is 360. -/
theorem residue_class_J8 {r : ℕ} (hr : r < 486)
    (h : (2 ^ r * 1394) % 729 = 287 ∨ (2 ^ r * 2852) % 729 = 287) : r = 360 := by
  have hall : ∀ r < 486, (2 ^ r * 1394) % 729 = 287 ∨ (2 ^ r * 2852) % 729 = 287 → r = 360 := by
    decide
  exact hall r hr h

/-- Residue classification, J = 9 constants: only class 361. -/
theorem residue_class_J9 {r : ℕ} (hr : r < 486)
    (h : (2 ^ r * 697) % 729 = 287 ∨ (2 ^ r * 1426) % 729 = 287) : r = 361 := by
  have hall : ∀ r < 486, (2 ^ r * 697) % 729 = 287 ∨ (2 ^ r * 1426) % 729 = 287 → r = 361 := by
    decide
  exact hall r hr h

private theorem classify {t a r₀ : ℕ}
    (hres : ∀ r < 486, (2 ^ r * a) % 729 = 287 → r = r₀)
    (hval : (2 ^ r₀ * a) % 729 = 287) :
    (2 ^ t * a) % 729 = 287 ↔ t % 486 = r₀ := by
  have hper : ∀ q r : ℕ, (2 ^ (486 * q + r) * a) % 729 = (2 ^ r * a) % 729 := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have e : 486 * (q + 1) + r = (486 * q + r) + 486 := by ring
      rw [e]
      exact (Nat.ModEq.mul_right a (pow_two_mod729_period (486 * q + r))).trans ih
  constructor
  · intro h
    have ht : t = 486 * (t / 486) + t % 486 := (Nat.div_add_mod t 486).symm
    rw [ht, hper] at h
    exact hres _ (Nat.mod_lt _ (by norm_num)) h
  · intro h
    have ht : t = 486 * (t / 486) + t % 486 := (Nat.div_add_mod t 486).symm
    rw [ht, hper, h]
    exact hval

/-- Clock classification J = 8: 2^t * a = 6848 (mod 729), a in {1394, 2852},
    iff t = 360 (mod 486). In particular t ≥ 360: no placement t ≤ 359. -/
theorem clock_class_J8 {t a : ℕ} (ha : a = 1394 ∨ a = 2852) :
    (2 ^ t * a) % 729 = 287 ↔ t % 486 = 360 := by
  rcases ha with rfl | rfl
  · exact classify (fun r hr h => residue_class_J8 hr (Or.inl h)) (by decide)
  · exact classify (fun r hr h => residue_class_J8 hr (Or.inr h)) (by decide)

/-- Clock classification J = 9: iff t = 361 (mod 486), so t ≥ 361. -/
theorem clock_class_J9 {t a : ℕ} (ha : a = 697 ∨ a = 1426) :
    (2 ^ t * a) % 729 = 287 ↔ t % 486 = 361 := by
  rcases ha with rfl | rfl
  · exact classify (fun r hr h => residue_class_J9 hr (Or.inl h)) (by decide)
  · exact classify (fun r hr h => residue_class_J9 hr (Or.inr h)) (by decide)

theorem clock_ge_360 {t a : ℕ} (ha : a = 1394 ∨ a = 2852)
    (h : (2 ^ t * a) % 729 = 287) : 360 ≤ t := by
  have := (clock_class_J8 ha).mp h
  omega

theorem clock_ge_361 {t a : ℕ} (ha : a = 697 ∨ a = 1426)
    (h : (2 ^ t * a) % 729 = 287) : 361 ≤ t := by
  have := (clock_class_J9 ha).mp h
  omega

/-- Affine converse/forward: with 81c + 206 = 2^t * a and t ≥ 6, the Book
    congruence c % 576 = 82 is equivalent to the mod-729 clock congruence
    (the mod-64 parts agree automatically: both sides are 0 mod 64). -/
theorem book_congruence_iff {c t a : ℕ} (ht : 6 ≤ t)
    (h : 81 * c + 206 = 2 ^ t * a) :
    c % 576 = 82 ↔ (2 ^ t * a) % 729 = 287 := by
  have h64 : (2 ^ t * a) % 64 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, t = s + 6 := ⟨t - 6, by omega⟩
    have he : 2 ^ t * a = 64 * (2 ^ s * a) := by rw [hs, pow_add]; ring
    omega
  constructor <;> intro hc <;> omega

/-- Successor slope ratio exponent: target slope 2 * 3^(243 + 324m)
    over exit slope 2 * 3^8 is exactly 3^(235 + 324m). -/
theorem slope_ratio (m : ℕ) :
    2 * 3 ^ (243 + 324 * m) = 3 ^ (235 + 324 * m) * (2 * 3 ^ 8) := by
  have he : 235 + 324 * m + 8 = 243 + 324 * m := by ring
  rw [← he, pow_add]
  ring

/-- Odd-count period arithmetic: o = 239 + 324m gives o + 4 = 243 + 324m,
    the target-slope exponent above. -/
theorem odd_count_exponent (m : ℕ) : (239 + 324 * m) + 4 = 243 + 324 * m := by ring

end CollatzConjecture.FirstGateClassificationCore
