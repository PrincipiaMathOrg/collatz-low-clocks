import Collatz.Community.Ledger.TriplingDThreeAliasModels

/-! Uniform obstruction for the one-inverse upper alias with target phase three.
No statement about all possible lift/reduce/merge constructions is asserted. -/
namespace CollatzConjecture.TriplingDThreeAliasUniform
open Function TriplingDThreeAliasModels

private theorem num_parity (n d : ℤ) (hd : d % 2 = 1) :
    Even (((n : ℚ) / (d : ℚ)).num) ↔ Even n := by
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨c, hn, hcden⟩ := Rat.num_den_mk hd0 (Rat.intCast_div_eq_divInt n d)
  have hc : c % 2 = 1 := by
    by_contra h
    have hz : c % 2 = 0 := by omega
    have hm := congrArg (fun z : ℤ => z % 2) hcden
    simp only [Int.mul_emod, hz, zero_mul, Int.zero_emod] at hm
    omega
  have hm := congrArg (fun z : ℤ => z % 2) hn
  simp only [Int.mul_emod, hc, one_mul, Int.emod_emod] at hm
  rw [Int.even_iff, Int.even_iff, hm]

private theorem step_from (n d : ℤ) (hd : d%2=1) (q r : ℚ)
    (hq : q = (n : ℚ)/(d : ℚ))
    (hr : (if Even n then q/2 else (3*q+1)/2) = r) :
    modelStep q = r := by
  simpa only [modelStep, hq, num_parity n d hd] using hr

private theorem negative_int_step (z : ℤ) (hz : z ≤ -1) :
    ∃ w : ℤ, w ≤ -1 ∧ modelStep (z : ℚ) = (w : ℚ) := by
  by_cases he : Even z
  · have heSaved := he
    obtain ⟨w, hw⟩ := he
    refine ⟨w, by omega, ?_⟩
    rw [modelStep, Rat.num_intCast, if_pos heSaved, show z=2*w by omega]
    push_cast
    ring
  · obtain ⟨w, hw⟩ := (Int.even_or_odd z).resolve_left he
    refine ⟨3*w+2, by omega, ?_⟩
    rw [modelStep, Rat.num_intCast, if_neg he, show z=2*w+1 by omega]
    push_cast
    ring

private theorem negative_int_iter (z : ℤ) (hz : z ≤ -1) (n : ℕ) :
    ∃ w : ℤ, w ≤ -1 ∧ modelStep^[n] (z : ℚ) = (w : ℚ) := by
  induction n generalizing z with
  | zero => exact ⟨z, hz, rfl⟩
  | succ n ih =>
      obtain ⟨w, hw, hs⟩ := negative_int_step z hz
      obtain ⟨v, hv, hi⟩ := ih w hw
      exact ⟨v, hv, by rw [Function.iterate_succ_apply, hs, hi]⟩

private theorem negative_int_bound (z : ℤ) (hz : z ≤ -1) (n : ℕ) :
    modelStep^[n] (z : ℚ) ≤ -1 := by
  obtain ⟨w, hw, he⟩ := negative_int_iter z hz n
  rw [he]
  exact_mod_cast hw

private theorem from_prefix (q : ℚ) (z : ℤ) (L : ℕ) (hz : z ≤ -1)
    (ht : modelStep^[L] q = (z : ℚ))
    (hb : ∀ i < L, modelStep^[i] q ≤ -1) (n : ℕ) :
    modelStep^[n] q ≤ -1 := by
  by_cases hn : n<L
  · exact hb n hn
  · rw [show n=(n-L)+L by omega, Function.iterate_add_apply, ht]
    exact negative_int_bound z hz _

/-- Uniform negative-integer landing after 6 steps and all-time sign separation. -/
theorem six_bound (m : ℤ) (hm : 3 ≤ m) (n : ℕ) :
    modelStep^[n] (((3:ℚ)+(-64:ℚ)*(m:ℚ))/(81:ℚ)) ≤ -1 := by
  have h0 : modelStep (((3:ℚ)+(-64:ℚ)*(m:ℚ))/(81:ℚ)) = ((15:ℚ)+(-32:ℚ)*(m:ℚ))/(27:ℚ) := by
    apply step_from (3+(-64)*m) 81 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h1 : modelStep (((15:ℚ)+(-32:ℚ)*(m:ℚ))/(27:ℚ)) = ((12:ℚ)+(-16:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (15+(-32)*m) 27 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h2 : modelStep (((12:ℚ)+(-16:ℚ)*(m:ℚ))/(9:ℚ)) = ((6:ℚ)+(-8:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (12+(-16)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h3 : modelStep (((6:ℚ)+(-8:ℚ)*(m:ℚ))/(9:ℚ)) = ((3:ℚ)+(-4:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (6+(-8)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h4 : modelStep (((3:ℚ)+(-4:ℚ)*(m:ℚ))/(9:ℚ)) = ((3:ℚ)+(-2:ℚ)*(m:ℚ))/(3:ℚ) := by
    apply step_from (3+(-4)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h5 : modelStep (((3:ℚ)+(-2:ℚ)*(m:ℚ))/(3:ℚ)) = ((2:ℚ)+(-1:ℚ)*(m:ℚ))/(1:ℚ) := by
    apply step_from (3+(-2)*m) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have ht : modelStep^[6] (((3:ℚ)+(-64:ℚ)*(m:ℚ))/(81:ℚ)) = ((2-m : ℤ) : ℚ) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5] <;> push_cast <;> ring
  apply from_prefix _ (2-m) 6 (by omega) ht ?_ n
  intro i hi
  interval_cases i <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5]
  all_goals
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith

/-- Uniform negative-integer landing after 8 steps and all-time sign separation. -/
theorem four_bound (m : ℤ) (hm : 1 ≤ m) (n : ℕ) :
    modelStep^[n] (((-13:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) ≤ -1 := by
  have h0 : modelStep (((-13:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) = ((7:ℚ)+(-256:ℚ)*(m:ℚ))/(27:ℚ) := by
    apply step_from (-13+(-512)*m) 81 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h1 : modelStep (((7:ℚ)+(-256:ℚ)*(m:ℚ))/(27:ℚ)) = ((8:ℚ)+(-128:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (7+(-256)*m) 27 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h2 : modelStep (((8:ℚ)+(-128:ℚ)*(m:ℚ))/(9:ℚ)) = ((4:ℚ)+(-64:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (8+(-128)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h3 : modelStep (((4:ℚ)+(-64:ℚ)*(m:ℚ))/(9:ℚ)) = ((2:ℚ)+(-32:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (4+(-64)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h4 : modelStep (((2:ℚ)+(-32:ℚ)*(m:ℚ))/(9:ℚ)) = ((1:ℚ)+(-16:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (2+(-32)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h5 : modelStep (((1:ℚ)+(-16:ℚ)*(m:ℚ))/(9:ℚ)) = ((2:ℚ)+(-8:ℚ)*(m:ℚ))/(3:ℚ) := by
    apply step_from (1+(-16)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h6 : modelStep (((2:ℚ)+(-8:ℚ)*(m:ℚ))/(3:ℚ)) = ((1:ℚ)+(-4:ℚ)*(m:ℚ))/(3:ℚ) := by
    apply step_from (2+(-8)*m) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h7 : modelStep (((1:ℚ)+(-4:ℚ)*(m:ℚ))/(3:ℚ)) = ((1:ℚ)+(-2:ℚ)*(m:ℚ))/(1:ℚ) := by
    apply step_from (1+(-4)*m) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have ht : modelStep^[8] (((-13:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) = ((1-2*m : ℤ) : ℚ) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5, h6, h7] <;> push_cast <;> ring
  apply from_prefix _ (1-2*m) 8 (by omega) ht ?_ n
  intro i hi
  interval_cases i <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5, h6, h7]
  all_goals
    have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith

/-- Uniform negative-integer landing after 7 steps and all-time sign separation. -/
theorem five_bound (m : ℤ) (hm : 1 ≤ m) (n : ℕ) :
    modelStep^[n] (((-29:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) ≤ -1 := by
  have h0 : modelStep (((-29:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) = ((-1:ℚ)+(-256:ℚ)*(m:ℚ))/(27:ℚ) := by
    apply step_from (-29+(-512)*m) 81 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h1 : modelStep (((-1:ℚ)+(-256:ℚ)*(m:ℚ))/(27:ℚ)) = ((4:ℚ)+(-128:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (-1+(-256)*m) 27 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h2 : modelStep (((4:ℚ)+(-128:ℚ)*(m:ℚ))/(9:ℚ)) = ((2:ℚ)+(-64:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (4+(-128)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h3 : modelStep (((2:ℚ)+(-64:ℚ)*(m:ℚ))/(9:ℚ)) = ((1:ℚ)+(-32:ℚ)*(m:ℚ))/(9:ℚ) := by
    apply step_from (2+(-64)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h4 : modelStep (((1:ℚ)+(-32:ℚ)*(m:ℚ))/(9:ℚ)) = ((2:ℚ)+(-16:ℚ)*(m:ℚ))/(3:ℚ) := by
    apply step_from (1+(-32)*m) 9 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have h5 : modelStep (((2:ℚ)+(-16:ℚ)*(m:ℚ))/(3:ℚ)) = ((1:ℚ)+(-8:ℚ)*(m:ℚ))/(3:ℚ) := by
    apply step_from (2+(-16)*m) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_pos (by rw [Int.even_iff]; omega)]
      ring
  have h6 : modelStep (((1:ℚ)+(-8:ℚ)*(m:ℚ))/(3:ℚ)) = ((1:ℚ)+(-4:ℚ)*(m:ℚ))/(1:ℚ) := by
    apply step_from (1+(-8)*m) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      ring
  have ht : modelStep^[7] (((-29:ℚ)+(-512:ℚ)*(m:ℚ))/(81:ℚ)) = ((1-4*m : ℤ) : ℚ) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5, h6] <;> push_cast <;> ring
  apply from_prefix _ (1-4*m) 7 (by omega) ht ?_ n
  intro i hi
  interval_cases i <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h0, h1, h2, h3, h4, h5, h6]
  all_goals
    have hmQ : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith

/-- Every upper clock at least six, with no bound on either exponent. -/
theorem high_clock_bound (h a n : ℕ) (ha : 1 ≤ a) :
    modelStep^[n] ((3-(2:ℚ)^(6+h)*((2:ℚ)^a+1))/81) ≤ -1 := by
  let m : ℤ := (2:ℤ)^h*((2:ℤ)^a+1)
  have ph : 0<(2:ℤ)^h := pow_pos (by norm_num) _
  have pa : (2:ℤ)≤(2:ℤ)^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
  have hm : 3≤ m := by dsimp [m]; nlinarith
  have hb := six_bound m hm n
  convert hb using 1 <;> dsimp [m] <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring

theorem clock_four_bound (h n : ℕ) :
    modelStep^[n] ((3-(2:ℚ)^4*((2:ℚ)^(5+h)+1))/81) ≤ -1 := by
  let m : ℤ := (2:ℤ)^h
  have hm : 1≤ m := by dsimp [m]; have := pow_pos (by norm_num : (0:ℤ)<2) h; omega
  have hb := four_bound m hm n
  convert hb using 1 <;> dsimp [m] <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring

theorem clock_five_bound (h n : ℕ) :
    modelStep^[n] ((3-(2:ℚ)^5*((2:ℚ)^(4+h)+1))/81) ≤ -1 := by
  let m : ℤ := (2:ℤ)^h
  have hm : 1≤ m := by dsimp [m]; have := pow_pos (by norm_num : (0:ℤ)<2) h; omega
  have hb := five_bound m hm n
  convert hb using 1 <;> dsimp [m] <;> push_cast <;> rw [pow_add] <;> norm_num <;> ring

theorem all_clocks_bound (G a n : ℕ) (hG : 4≤G) (ha : 1≤a) (hS : 9≤G+a) :
    modelStep^[n] ((3-(2:ℚ)^G*((2:ℚ)^a+1))/81) ≤ -1 := by
  by_cases h4 : G=4
  · subst G
    have ea : a=5+(a-5) := by omega
    rw [ea]
    exact clock_four_bound (a-5) n
  by_cases h5 : G=5
  · subst G
    have ea : a=4+(a-4) := by omega
    rw [ea]
    exact clock_five_bound (a-4) n
  have eG : G=6+(G-6) := by omega
  rw [eG]
  exact high_clock_bound (G-6) a n ha

/-- Uniform reference separation for every admitted-size one-inverse lift in this family. -/
theorem no_reference_merger (x : ℚ) (hx : x∈sourceFrame)
    (G a i j : ℕ) (hG : 4≤G) (ha : 1≤a) (hS : 9≤G+a) :
    modelStep^[i] x ≠ modelStep^[j] ((3-(2:ℚ)^G*((2:ℚ)^a+1))/81) := by
  have hs : modelStep^[i] x ∈ sourceFrame := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using source_closed _ ih
  have hp := source_above _ hs
  have hn := all_clocks_bound G a j hG ha hS
  intro he
  rw [he] at hp
  linarith

/-- The inverse upper cofactor itself is also in the negative reference basin. -/
theorem inverse_cofactor_bound (m : ℤ) (hm : 1 ≤ m) (n : ℕ) :
    modelStep^[n] ((-2*(m:ℚ)-1)/3) ≤ -1 := by
  have hs : modelStep ((-2*(m:ℚ)-1)/3) = (-m : ℤ) := by
    apply step_from (-2*m-1) 3 (by decide +kernel)
    · push_cast
      ring
    · rw [if_neg (by rw [Int.even_iff]; omega)]
      push_cast
      ring
  apply from_prefix _ (-m) 1 (by omega) (by simpa using hs) ?_ n
  intro i hi
  have ei : i=0 := by omega
  rw [ei, Function.iterate_zero_apply]
  have hmQ : (1:ℚ) ≤ (m:ℚ) := by exact_mod_cast hm
  linarith

theorem inverse_power_bound (a n : ℕ) (ha : 1 ≤ a) :
    modelStep^[n] (-((2:ℚ)^a+1)/3) ≤ -1 := by
  let m : ℤ := (2:ℤ)^(a-1)
  have hm : 1 ≤ m := by
    dsimp [m]
    have := pow_pos (by norm_num : (0:ℤ)<2) (a-1)
    omega
  have ea : a=1+(a-1) := by omega
  have hb := inverse_cofactor_bound m hm n
  convert hb using 1 <;> dsimp [m] <;> push_cast <;> rw [ea, pow_add] <;> norm_num <;> ring

/-- The three physical D=3 source shapes fix these residues. -/
theorem source_residues (g u v : ℕ)
    (which : (g=2 ∧ u%9=5) ∨ (g=3 ∧ u%9=1) ∨ (g=3 ∧ u%9=5))
    (shape : 27*u=1+2^g*v) :
    v%81=74 ∨ v%81=64 ∨ v%81=37 := by
  rcases which with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩
  all_goals norm_num at shape
  all_goals omega

/-- Only a short initial exponent range needs a modular check. -/
theorem alias_sum_lower_bound (v G a C : ℕ)
    (hv : v%81=74 ∨ v%81=64 ∨ v%81=37)
    (hG : 4≤G) (ha : 1≤a)
    (target : 81*C+2^G=2^(G+a)*v+3) : 9≤G+a := by
  by_contra hs
  have hGU : G≤7 := by omega
  have haU : a≤4 := by omega
  rcases hv with hv | hv | hv
  all_goals interval_cases G <;> interval_cases a <;> norm_num at target <;> omega

/-- The universal reference obstruction applies to every integral one-inverse
alias from the three admitted D=3 source shapes, not merely the minimal aliases. -/
theorem admitted_alias_reference_no_merge (g u v G a C i j : ℕ)
    (which : (g=2 ∧ u%9=5) ∨ (g=3 ∧ u%9=1) ∨ (g=3 ∧ u%9=5))
    (shape : 27*u=1+2^g*v) (hG : 4≤G) (ha : 1≤a)
    (target : 81*C+2^G=2^(G+a)*v+3) :
    modelStep^[i] (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ≠
      modelStep^[j] ((3-(2:ℚ)^G*((2:ℚ)^a+1))/81) := by
  have hx : (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ∈ sourceFrame := by
    rcases which with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    all_goals subst g; decide +kernel
  exact no_reference_merger _ hx G a i j hG ha
    (alias_sum_lower_bound v G a C (source_residues g u v which shape) hG ha target)

/-- Neither straight nor crossed ordinary endpoint matching can connect the
original lower reference to either lifted endpoint at any pair of clocks. -/
theorem admitted_alias_no_ordinary_pairing (g u v G a C i j : ℕ)
    (which : (g=2 ∧ u%9=5) ∨ (g=3 ∧ u%9=1) ∨ (g=3 ∧ u%9=5))
    (shape : 27*u=1+2^g*v) (hG : 4≤G) (ha : 1≤a)
    (target : 81*C+2^G=2^(G+a)*v+3) :
    (modelStep^[i] (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ≠
      modelStep^[j] ((3-(2:ℚ)^G*((2:ℚ)^a+1))/81)) ∧
    (modelStep^[i] (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ≠
      modelStep^[j] (-((2:ℚ)^a+1)/3)) := by
  refine ⟨admitted_alias_reference_no_merge g u v G a C i j which shape hG ha target, ?_⟩
  have hx : (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ∈ sourceFrame := by
    rcases which with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    all_goals subst g; decide +kernel
  have hi : modelStep^[i] (if g=2 then (-1/9:ℚ) else (-7/27:ℚ)) ∈ sourceFrame := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
        simpa only [Function.iterate_succ_apply'] using source_closed _ ih
  have hp := source_above _ hi
  have hn := inverse_power_bound a j ha
  intro he
  rw [he] at hp
  linarith

#print axioms num_parity
#print axioms six_bound
#print axioms four_bound
#print axioms five_bound
#print axioms all_clocks_bound
#print axioms no_reference_merger
#print axioms alias_sum_lower_bound
#print axioms admitted_alias_reference_no_merge
#print axioms admitted_alias_no_ordinary_pairing
end CollatzConjecture.TriplingDThreeAliasUniform
