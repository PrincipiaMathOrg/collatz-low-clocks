import Collatz.Ledger.CycleBridge
import Collatz.Ledger.MixedDescent

/-! Realization of an integral cycle root by ordinary Collatz iterates, and an exact
bound on the number of divisions in a nontrivial positive cycle word. -/

namespace CollatzConjecture

/-- The numerator divided by the natural cycle denominator. Under the integrality
hypothesis this is the exact cycle value. -/
def cycleValue (w : List ℕ) : ℕ := wordNumerator w / cycleDenominatorNat w

theorem cycleRoot_eq_cycleValue {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = (cycleValue w : ℚ) := by
  have hdvd := (cycleRoot_den_eq_one_iff_dvd w hd).mp hi
  have hcast := cycleDenominatorNat_cast w hd
  have hpos : 0 < cycleDenominatorNat w := by omega
  have hprod : cycleValue w * cycleDenominatorNat w = wordNumerator w := Nat.div_mul_cancel hdvd
  rw [cycleRoot, ← hcast, Int.cast_natCast]
  apply (div_eq_iff ?_).2
  · exact_mod_cast hprod.symm
  · exact_mod_cast hpos.ne'

theorem cycleValue_pos {w : List ℕ} (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) :
    0 < cycleValue w := by
  have hw : w ≠ [] := by
    intro h
    subst w
    simp [cycleDenominator] at hd
  have hn := wordNumerator_pos hw
  have hprod : cycleValue w * cycleDenominatorNat w = wordNumerator w :=
    Nat.div_mul_cancel ((cycleRoot_den_eq_one_iff_dvd w hd).mp hi)
  by_contra! h
  have hx : cycleValue w = 0 := by omega
  simp [hx] at hprod
  omega

/-- An integral root yields the exact affine steps of every prefix, with its endpoint
given by the corresponding rotation. -/
theorem affineWord_prefix_of_integral_root (u v : List ℕ) (hd : 0 < cycleDenominator (u ++ v))
    (hi : (cycleRoot (u ++ v)).den = 1) :
    AffineWord u (cycleValue (u ++ v)) (cycleValue (v ++ u)) := by
  induction u generalizing v with
  | nil => simpa using AffineWord.nil (cycleValue v)
  | cons a u ih =>
    have hdnext : 0 < cycleDenominator (u ++ (v ++ [a])) := by
      rw [← List.append_assoc, cycleDenominator_rotate]
      exact hd
    have hinext : (cycleRoot (u ++ (v ++ [a]))).den = 1 := by
      rw [← List.append_assoc, cycleRoot_den_rotate a (u ++ v) hd]
      exact hi
    have hstep : 2 ^ a * cycleValue (u ++ (v ++ [a])) =
        3 * cycleValue ((a :: u) ++ v) + 1 := by
      have hdcurrent : 0 < cycleDenominator (a :: (u ++ v)) := hd
      have hicurrent : (cycleRoot (a :: (u ++ v))).den = 1 := hi
      have heq := cycleRoot_rotate a (u ++ v) hdcurrent.ne'
      rw [List.append_assoc, cycleRoot_eq_cycleValue hdnext hinext,
        cycleRoot_eq_cycleValue hdcurrent hicurrent] at heq
      exact_mod_cast heq
    refine AffineWord.cons hstep ?_
    simpa only [List.append_assoc, List.singleton_append] using ih (v ++ [a]) hdnext hinext

theorem affineWord_of_integral_root {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : AffineWord w (cycleValue w) (cycleValue w) := by
  simpa using affineWord_prefix_of_integral_root w [] (by simpa using hd) (by simpa using hi)

/-- An exact endpoint equation forces the intermediate integer divisions. At each
step the power of two cancels against the power of three. -/
theorem affineWord_of_formula {w : List ℕ} {x y : ℕ}
    (h : 2 ^ w.sum * y = 3 ^ w.length * x + wordNumerator w) : AffineWord w x y := by
  induction w generalizing x with
  | nil =>
    have hy : y = x := by simpa [wordNumerator] using h
    subst y
    exact .nil x
  | cons a w ih =>
    have heq : 2 ^ a * (2 ^ w.sum * y) = 3 ^ w.length * (3 * x + 1) +
        2 ^ a * wordNumerator w := by
      simp only [List.sum_cons, List.length_cons, wordNumerator, pow_add, pow_succ] at h
      calc
        _ = 2 ^ a * 2 ^ w.sum * y := by ring
        _ = 3 ^ w.length * 3 * x + (3 ^ w.length + 2 ^ a * wordNumerator w) := h
        _ = _ := by ring
    have hsum : 2 ^ a ∣ 2 ^ a * wordNumerator w + 3 ^ w.length * (3 * x + 1) :=
      ⟨2 ^ w.sum * y, by rw [add_comm, ← heq]⟩
    have hdvd : 2 ^ a ∣ 3 ^ w.length * (3 * x + 1) :=
      (Nat.dvd_add_iff_right (dvd_mul_right (2 ^ a) (wordNumerator w))).mpr hsum
    have hcop : Nat.Coprime (2 ^ a) (3 ^ w.length) :=
      ((by decide : Nat.Coprime 2 3).pow_left a).pow_right w.length
    obtain ⟨z, hz⟩ := hcop.dvd_of_dvd_mul_left hdvd
    have htail : 2 ^ a * (2 ^ w.sum * y) = 2 ^ a * (3 ^ w.length * z + wordNumerator w) := by
      rw [heq, hz]
      ring
    exact .cons hz.symm (ih (Nat.mul_left_cancel (by positivity) htail))

private theorem affineStep_not_even {a x y : ℕ} (ha : 0 < a) (h : 2 ^ a * y = 3 * x + 1) :
    ¬Even x := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [show (2 : ℕ) ^ (b + 1) * y = 2 * (2 ^ b * y) by rw [pow_succ]; ring] at h
  rw [Nat.even_iff]
  omega

/-- An affine word of positive exponents follows the ordinary map with its odd
updates and all prescribed divisions. -/
theorem iterate_of_affineWord {w : List ℕ} {x y : ℕ} (h : AffineWord w x y)
    (ha : ∀ a ∈ w, 0 < a) : collatzStep^[w.length + w.sum] x = y := by
  induction h with
  | nil => simp
  | @cons a w x y z hstep _ ih =>
    have hone := iterate_collatzStep_of_odd_affine (affineStep_not_even (ha a (by simp)) hstep)
      hstep.symm
    simp only [List.length_cons, List.sum_cons]
    rw [show w.length + 1 + (a + w.sum) = (w.length + w.sum) + (a + 1) by omega,
      Function.iterate_add_apply, hone]
    exact ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))

/-- It suffices to check a single integer equality to certify the ordinary orbit
segment described by a positive odd-step word. -/
theorem iterate_of_affine_formula {w : List ℕ} {x y : ℕ}
    (ha : ∀ a ∈ w, 0 < a) (h : 2 ^ w.sum * y = 3 ^ w.length * x + wordNumerator w) :
    collatzStep^[w.length + w.sum] x = y :=
  iterate_of_affineWord (affineWord_of_formula h) ha

theorem cycleValue_not_even {w : List ℕ} (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (ha : ∀ a ∈ w, 0 < a) : ¬Even (cycleValue w) := by
  cases w with
  | nil => simp [cycleDenominator] at hd
  | cons a w =>
    have hw := affineWord_of_integral_root hd hi
    cases hw with
    | cons hstep _ => exact affineStep_not_even (ha a (by simp)) hstep

/-- The arithmetic cycle exclusion is equivalent to the ordinary-map nontrivial-cycle
exclusion. The reverse implication uses actual realization of the integral word. -/
theorem integralCycleWordExclusion_iff_noNontrivialCycle :
    IntegralCycleWordExclusion ↔ NoNontrivialCycle := by
  constructor
  · exact noNontrivialCycle_of_integralCycleWordExclusion
  · intro hc w hw ha hd hi
    have hx := cycleValue_pos hd hi
    have hodd := cycleValue_not_even hd hi ha
    have hperiod := iterate_of_affineWord (affineWord_of_integral_root hd hi) ha
    have hk : 0 < w.length + w.sum := by
      have : 0 < w.length := List.length_pos_iff.mpr hw
      omega
    have hcases := hc (cycleValue w) (w.length + w.sum) hx hk hperiod
    rcases hcases with h | h | h
    · simp [cycleRoot_eq_cycleValue hd hi, h]
    · exact (hodd (h ▸ (by decide : Even (2 : ℕ)))).elim
    · exact (hodd (h ▸ (by decide : Even (4 : ℕ)))).elim

theorem affineWord_mul_bound {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) (hx : 0 < x) :
    2 ^ w.sum * y ≤ 4 ^ w.length * x := by
  induction h with
  | nil => simp
  | @cons a w x y z hstep _ ih =>
    have hy : 0 < y := by
      by_contra! h
      have hzero : y = 0 := by omega
      simp [hzero] at hstep
    simp only [List.sum_cons, List.length_cons, pow_add, pow_succ]
    calc
      2 ^ a * 2 ^ w.sum * z = 2 ^ a * (2 ^ w.sum * z) := by ring
      _ ≤ 2 ^ a * (4 ^ w.length * y) := Nat.mul_le_mul_left _ (ih hy)
      _ = 4 ^ w.length * (3 * x + 1) := by rw [← hstep]; ring
      _ ≤ 4 ^ w.length * (4 * x) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 ^ w.length * 4 * x := by ring

/-- The total divisions in a nontrivial closed affine word are strictly fewer
than twice the number of odd updates. -/
theorem affineWord_sum_lt_two_mul_length_of_closed {w : List ℕ} {x : ℕ}
    (hx : 1 < x) (hw : w ≠ []) (h : AffineWord w x x) : w.sum < 2 * w.length := by
  cases h with
  | nil => exact (hw rfl).elim
  | @cons a w x y z hstep htail =>
    have hy : 0 < y := by
      by_contra! h
      have hyzero : y = 0 := by omega
      simp [hyzero] at hstep
    have hs : 2 ^ (a + w.sum) * x < 4 ^ (w.length + 1) * x := by
      calc
        2 ^ (a + w.sum) * x = 2 ^ a * (2 ^ w.sum * x) := by rw [pow_add]; ring
        _ ≤ 2 ^ a * (4 ^ w.length * y) := Nat.mul_le_mul_left _ (affineWord_mul_bound htail hy)
        _ = 4 ^ w.length * (3 * x + 1) := by rw [← hstep]; ring
        _ < 4 ^ w.length * (4 * x) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 4 ^ (w.length + 1) * x := by rw [pow_succ]; ring
    have hstrict : (2 : ℕ) ^ (a + w.sum) < 4 ^ (w.length + 1) :=
      lt_of_mul_lt_mul_right hs (by omega)
    simp only [List.sum_cons, List.length_cons]
    by_contra! hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    norm_num [pow_mul] at hp
    omega

/-- Every nontrivial positive integral root lies in the division-count range
`length < sum < 2*length` used in the rank arguments. -/
theorem cycleWord_sum_range_of_nontrivial_integral_root {w : List ℕ}
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    w.length < w.sum ∧ w.sum < 2 * w.length := by
  have hw : w ≠ [] := by
    intro h
    subst w
    simp [cycleDenominator] at hd
  have hx := cycleValue_pos hd hi
  have hx' : 1 < cycleValue w := by
    by_contra! h
    have h1 : cycleValue w = 1 := by omega
    exact hroot (by simp [cycleRoot_eq_cycleValue hd hi, h1])
  refine ⟨?_, affineWord_sum_lt_two_mul_length_of_closed hx' hw (affineWord_of_integral_root hd hi)⟩
  by_contra! h
  have hp : (2 : ℕ) ^ w.sum ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) h
  have hp' : (2 : ℕ) ^ w.length ≤ 3 ^ w.length := Nat.pow_le_pow_left (by decide) _
  have hd' : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast (sub_pos.mp hd)
  omega

/-- A nontrivial integral word must contain a valuation-one odd step. -/
theorem one_mem_of_nontrivial_integral_root {w : List ℕ} (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1) (hroot : cycleRoot w ≠ 1) :
    1 ∈ w := by
  have hlower : ∀ v : List ℕ, (∀ a ∈ v, 2 ≤ a) → 2 * v.length ≤ v.sum := by
    intro v hv
    induction v with
    | nil => simp
    | cons a v ih =>
      have hhead := hv a (by simp)
      have htail := ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, List.sum_cons]
      omega
  by_contra hnone
  have hle := hlower w (fun a hm => by
    have hp := ha a hm
    have hne : a ≠ 1 := fun he => hnone (he ▸ hm)
    omega)
  exact (not_lt_of_ge hle) (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2

theorem cycleRoot_triple_den_one (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < cycleDenominator [a, b, c]) (hi : (cycleRoot [a, b, c]).den = 1) :
    cycleRoot [a, b, c] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ)^3 < 2 ^ (a + b + c) := by
    have hpow' : (3 : ℤ) ^ 3 < 2 ^ (a + b + c) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have htotal : a + b + c = 5 := by
    have hs : a + b + c < 6 := by simpa [Nat.add_assoc] using hsize
    have hl : 4 < a + b + c := by
      by_contra! hn
      have hh : (2 : ℕ) ^ (a + b + c) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hn
      norm_num at hpow hh
      omega
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c] hd).mp hi
  have ha' : a ≤ 3 := by omega
  have hb' : b ≤ 3 := by omega
  have hc' : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at htotal <;> norm_num [cycleDenominatorNat, wordNumerator] at hdvd

set_option maxHeartbeats 900000 in
theorem cycleRoot_four_den_one (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd' : 0 < d) (hd : 0 < cycleDenominator [a, b, c, d])
    (hi : (cycleRoot [a, b, c, d]).den = 1) : cycleRoot [a, b, c, d] = 1 := by
  by_contra hroot
  have hsize := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hpow : (3 : ℕ)^4 < 2 ^ (a + b + c + d) := by
    have hpow' : (3 : ℤ) ^ 4 < 2 ^ (a + b + c + d) := by
      simpa [cycleDenominator, Nat.add_assoc] using (sub_pos.mp hd)
    exact_mod_cast hpow'
  have htotal : a + b + c + d = 7 := by
    have hs : a + b + c + d < 8 := by simpa [Nat.add_assoc] using hsize
    have hl : 6 < a + b + c + d := by
      by_contra! hn
      have hh : (2 : ℕ) ^ (a + b + c + d) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hn
      norm_num at hpow hh
      omega
    omega
  have hdvd := (cycleRoot_den_eq_one_iff_dvd [a, b, c, d] hd).mp hi
  have ha' : a ≤ 4 := by omega
  have hb' : b ≤ 4 := by omega
  have hc' : c ≤ 4 := by omega
  have hd'' : d ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at htotal <;> norm_num [cycleDenominatorNat, wordNumerator] at hdvd

/-- It suffices to exclude nontrivial integral roots from words in the verified division
range with at least five odd steps. -/
theorem integralCycleWordExclusion_of_long_words_in_range
    (hlong : ∀ w : List ℕ, 5 ≤ w.length → (∀ a ∈ w, 0 < a) → w.length < w.sum →
      w.sum < 2 * w.length → 0 < cycleDenominator w → (cycleRoot w).den = 1 → cycleRoot w = 1) :
    IntegralCycleWordExclusion := by
  apply integralCycleWordExclusion_of_long_words
  intro w hlen ha hd hi
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · exact cycleRoot_triple_den_one a b c (ha a (by simp)) (ha b (by simp)) (ha c (by simp)) hd hi
  · exact cycleRoot_four_den_one a b c d (ha a (by simp)) (ha b (by simp)) (ha c (by simp))
      (ha d (by simp)) hd hi
  · by_contra hroot
    obtain ⟨hlo, hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong _ (by simp) ha hlo hhi hd hi)

end CollatzConjecture
