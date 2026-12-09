import Collatz.Community.Ledger.HV18RunCarry

/-! Supporting reductions for the OPEN B12/B13 arithmetic problem.
No explicit survival constant is proved in this file.
The log-constant consumer and valuation subfamily were already described in
the research discussion; this is a proof of those interfaces, not three tasks.
-/

set_option maxHeartbeats 1000000

namespace CollatzConjecture.ExplicitSurvivalReduction

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds
open HV18RunCarry

theorem sharp_consumer {c D K w : ℕ}
    (hS : 2^(3*D) ≤ 2^c*w^4)
    (hL : w^2*2^(3*K) < 2^(2*D+2))
    (hU : w < 2^(K+1)) : 7*K < 2*c+8 := by
  have hL2 : w^4*2^(6*K) < 2^(4*D+4) := by
    have hh := Nat.pow_lt_pow_left hL (by decide : 2 ≠ 0)
    convert hh using 1 <;> ring
  have hLo : 2^(3*D+6*K) < 2^(c+4*D+4) := by
    calc
      _ = 2^(3*D)*2^(6*K) := by rw [pow_add]
      _ ≤ (2^c*w^4)*2^(6*K) := Nat.mul_le_mul_right _ hS
      _ = 2^c*(w^4*2^(6*K)) := by ring
      _ < 2^c*2^(4*D+4) := Nat.mul_lt_mul_of_pos_left hL2 (by positivity)
      _ = _ := by simpa only [Nat.add_assoc] using (pow_add (2:ℕ) c (4*D+4)).symm
  have hW : w^4 < 2^(4*K+4) := by
    have hh := Nat.pow_lt_pow_left hU (by decide : 4 ≠ 0)
    convert hh using 1; ring
  have hHi : 2^(3*D) < 2^(c+4*K+4) := by
    calc
      _ ≤ 2^c*w^4 := hS
      _ < 2^c*2^(4*K+4) := Nat.mul_lt_mul_of_pos_left hW (by positivity)
      _ = _ := by simpa only [Nat.add_assoc] using (pow_add (2:ℕ) c (4*K+4)).symm
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hLo
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hHi
  omega

/-- A precise consumer with the logarithm of the constant, using actual paths.
The survival inequality is an explicit, still-unproved arithmetic premise. -/
theorem deep_path_bound {W : List Letter} {w u c K : ℕ}
    (hP : Path W w u) (hU : u < 2^(K+1))
    (hDeep : 2^(5*K) ≤ 3^(2*ternaryCost W))
    (hS : 2^(3*binaryCost W) ≤ 2^c*w^4) : 7*K < 2*c+8 := by
  exact sharp_consumer hS (deep_history_forces_binary_cost hP hU hDeep)
    ((path_le hP).trans_lt hU)

theorem no_deep_two_runs_of_explicit_constant
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ 2 →
      2^(3*binaryCost W) ≤ 2^240*w^4)
    {W : List Letter} {w u K : ℕ} (hP : Path W w u) (hw : 0 < w)
    (hR : runs W ≤ 2) (hU : u < 2^(K+1)) (hK : 70 ≤ K)
    (hDeep : 2^(5*K) ≤ 3^(2*ternaryCost W)) : False := by
  have hh := deep_path_bound hP hU hDeep (hS W w u hP hw hR)
  omega

theorem no_deep_three_runs_of_explicit_constant
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ 3 →
      2^(3*binaryCost W) ≤ 2^480*w^4)
    {W : List Letter} {w u K : ℕ} (hP : Path W w u) (hw : 0 < w)
    (hR : runs W ≤ 3) (hU : u < 2^(K+1)) (hK : 139 ≤ K)
    (hDeep : 2^(5*K) ≤ 3^(2*ternaryCost W)) : False := by
  have hh := deep_path_bound hP hU hDeep (hS W w u hP hw hR)
  omega

theorem path_scaled_A (a m : ℕ) :
    Path (List.replicate a A) (2^a*m) (3^a*m) := by
  induction a generalizing m with
  | zero => simpa using Path.nil m
  | succ a ih =>
    have hA : StepOK A (2^(a+1)*m) (2^a*(3*m)) := by
      simp only [StepOK]; ring
    simpa only [List.replicate_succ, pow_succ, Nat.mul_assoc] using
      (Path.cons hA (ih (3*m)))

theorem one_B_family {a q m v : ℕ} (hq : 3 ≤ q)
    (he : 3^(a+2)*m+1 = 2^q*v) :
    Path (word a [(1,q-3)]) (2^a*m) (3^(q-3)*v) := by
  have hqeq : q-3+3=q := by omega
  have hB : StepOK B (3^a*m) (2^(q-3)*v) := by
    simp only [StepOK]
    calc
      8*(2^(q-3)*v) = 2^((q-3)+3)*v := by ring
      _ = 2^q*v := by rw [hqeq]
      _ = 3^(a+2)*m+1 := he.symm
      _ = 9*(3^a*m)+1 := by ring
  have hTail := RestrictedMinimaPotential.path_append
    (Path.cons hB (Path.nil _)) (path_scaled_A (q-3) v)
  have hAll := RestrictedMinimaPotential.path_append (path_scaled_A a m) hTail
  simpa [word, body] using hAll

theorem one_B_binary_cost (a q : ℕ) (hq : 3 ≤ q) :
    binaryCost (word a [(1,q-3)]) = a+q := by
  rw [(word_costs a [(1,q-3)]).1]
  simp only [dcost]
  omega

theorem one_B_runs (a q : ℕ) : runs (word a [(1,q-3)]) = 1 := by
  have hA : ∀ (n : ℕ) (W : List Letter),
      runs (List.replicate n A ++ W) = runs W := by
    intro n W
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, runs] using ih
  simp only [word, body]
  rw [hA]
  simp only [List.replicate_one, List.cons_append, List.nil_append]
  cases he : q-3 with
  | zero => simp [runs]
  | succ n =>
    simp only [List.replicate_succ, List.append_nil, runs]
    have hh := hA n []
    simpa [runs] using hh

/-- Even the one-B-step subfamily forces this uniform p-adic inequality.
It is necessary for B12, and is not asserted without B12's hypothesis. -/
theorem necessary_valuation_inequality
    (hS : ∀ (W : List Letter) (w u : ℕ), Path W w u → 0 < w → runs W ≤ 2 →
      2^(3*binaryCost W) ≤ 2^240*w^4)
    {a q m v : ℕ} (hm : 0 < m) (hq : 3 ≤ q)
    (he : 3^(a+2)*m+1 = 2^q*v) :
    2^(3*q) ≤ 2^(a+240)*m^4 := by
  have hs := hS (word a [(1,q-3)]) (2^a*m) (3^(q-3)*v)
    (one_B_family hq he) (by positivity) (by rw [one_B_runs]; decide)
  rw [one_B_binary_cost a q hq] at hs
  have hh : 2^(3*a)*2^(3*q) ≤ 2^(3*a)*(2^(a+240)*m^4) := by
    convert hs using 1 <;> ring
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

#print axioms deep_path_bound
#print axioms one_B_family
#print axioms necessary_valuation_inequality

end CollatzConjecture.ExplicitSurvivalReduction
