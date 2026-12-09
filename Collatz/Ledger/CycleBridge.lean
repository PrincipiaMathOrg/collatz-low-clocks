import Collatz.Reduction
import Collatz.Ledger.CycleFormula

/-!
# From periodic points to integral cycle words

Every segment of an ordinary orbit between odd states gives a word of
positive exponents. A closed segment gives a rational root whose
denominator is one. Excluding roots other than one is sufficient to
exclude nontrivial cycles of the original map.
-/

namespace CollatzConjecture

private theorem exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ a y : ℕ, Odd y ∧ n = 2 ^ a * y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨y, hy⟩ := he
      obtain ⟨a, z, hz, hyz⟩ := ih y (by omega) (by omega)
      refine ⟨a + 1, z, hz, ?_⟩
      calc
        n = 2 * y := by omega
        _ = 2 * (2 ^ a * z) := by rw [hyz]
        _ = 2 ^ (a + 1) * z := by rw [pow_succ]; ring
    · exact ⟨0, n, ho, by simp⟩

private theorem collatzStep_two_mul (x : ℕ) : collatzStep (2 * x) = x := by
  have he : Even (2 * x) := ⟨x, by omega⟩
  simp [collatzStep, he]

private theorem iterate_halving (a b x : ℕ) :
    collatzStep^[a] ((2 : ℕ) ^ (a + b) * x) = 2 ^ b * x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply,
      show a + 1 + b = a + b + 1 by omega, pow_succ]
    rw [show (2 : ℕ) ^ (a + b) * 2 * x = 2 * (2 ^ (a + b) * x) by ring,
      collatzStep_two_mul, ih]

/-- Every ordinary segment between odd states decomposes into positive affine steps. -/
theorem affineWord_of_odd_iterate {p x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : collatzStep^[p] x = y) :
    ∃ w : List ℕ, AffineWord w x y ∧ (∀ a ∈ w, 0 < a) ∧ w.length + w.sum = p := by
  induction p using Nat.strong_induction_on generalizing x y with
  | ind p ih =>
    cases p with
    | zero =>
      have hxy : x = y := by simpa using h
      subst y
      exact ⟨[], .nil x, by simp, by simp⟩
    | succ p =>
      obtain ⟨a, z, hz, hstep⟩ := exists_two_pow_mul_odd (n := 3 * x + 1) (by omega)
      have hoddstep : collatzStep x = 3 * x + 1 := by
        simp [collatzStep, Nat.not_even_iff_odd.mpr hx]
      have hrun : collatzStep^[p] ((2 : ℕ) ^ a * z) = y := by
        simpa only [Function.iterate_succ_apply, hoddstep, hstep] using h
      have ha : 0 < a := by
        by_contra! ha
        have ha0 : a = 0 := by omega
        obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hz
        simp [ha0] at hstep
        omega
      have hle : a ≤ p := by
        by_contra! hlt
        have hsplit : p + (a - p) = a := by omega
        rw [← hsplit, iterate_halving] at hrun
        have he : Even y := by
          refine ⟨(2 : ℕ) ^ (a - p - 1) * z, ?_⟩
          calc
            y = 2 ^ (a - p) * z := hrun.symm
            _ = 2 ^ ((a - p - 1) + 1) * z := congrArg (fun k : ℕ => 2 ^ k * z) (by omega)
            _ = _ := by rw [pow_succ]; ring
        exact (Nat.not_even_iff_odd.mpr hy) he
      have hhalf : collatzStep^[a] ((2 : ℕ) ^ a * z) = z := by
        simpa using iterate_halving a 0 z
      have htail : collatzStep^[p - a] z = y := by
        rw [← hhalf, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact hrun
      obtain ⟨w, hw, hwpos, hlen⟩ := ih (p - a) (by omega) hz hy htail
      refine ⟨a :: w, .cons hstep.symm hw, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hwpos b hb
      · simp only [List.length_cons, List.sum_cons]
        omega

private theorem periodic_of_iterate {n p : ℕ} (h : collatzStep^[p] n = n) (a : ℕ) :
    collatzStep^[p] (collatzStep^[a] n) = collatzStep^[a] n := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h]

private theorem periodic_mem_of_reaches_one {n p m : ℕ} (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (hm : collatzStep^[m] n = 1) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  have hpt : Function.IsPeriodicPt collatzStep p n := hper
  have hpm : collatzStep^[p * m] n = n := (hpt.mul_const m).eq
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
  have hr : collatzStep^[p * m] n = collatzStep^[p * m - m] 1 := by
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at hr
  rw [hr]
  exact iterate_one_mem _

/-- The outstanding arithmetic claim for positive cycle words. -/
def IntegralCycleWordExclusion : Prop :=
  ∀ w : List ℕ, w ≠ [] → (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
    (cycleRoot w).den = 1 → cycleRoot w = 1

theorem noNontrivialCycle_of_integralCycleWordExclusion (hexcl : IntegralCycleWordExclusion) :
    NoNontrivialCycle := by
  intro n p hn hp hper
  obtain ⟨a, y, hy, hny⟩ := exists_two_pow_mul_odd hn
  have hodd : collatzStep^[a] n = y := by
    rw [hny]
    simpa using iterate_halving a 0 y
  have hyp : collatzStep^[p] y = y := by
    rw [← hodd]
    exact periodic_of_iterate hper a
  obtain ⟨w, hw, hwpos, hlen⟩ := affineWord_of_odd_iterate hy hy hyp
  have hwne : w ≠ [] := by
    intro hnil
    simp [hnil] at hlen
    omega
  have hd := cycleDenominator_pos_of_affineWord hwne hw
  have hr := cycleRoot_of_affineWord hwne hw
  have hden : (cycleRoot w).den = 1 := by simp [hr]
  have hyone : y = 1 := by
    have hq := hexcl w hwne hwpos hd hden
    rw [hr] at hq
    exact_mod_cast hq
  exact periodic_mem_of_reaches_one hp hper (hodd.trans hyone)

/-- The singleton and pair formulas suffice for short words in the reduction. -/
theorem integralCycleWordExclusion_of_long_words
    (hlong : ∀ w : List ℕ, 3 ≤ w.length → (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w = 1) : IntegralCycleWordExclusion := by
  intro w hwne hwpos hd hden
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · exact (hwne rfl).elim
  · exact cycleRoot_singleton_den_one a hd hden
  · exact cycleRoot_pair_den_one a b (hwpos a (by simp)) (hwpos b (by simp)) hd hden
  · exact hlong (a :: b :: c :: w) (by simp) hwpos hd hden

#print axioms affineWord_of_odd_iterate
#print axioms noNontrivialCycle_of_integralCycleWordExclusion
#print axioms integralCycleWordExclusion_of_long_words

end CollatzConjecture
