import Collatz.Community.Ledger.Row314BatchRationalReturns

namespace CollatzConjecture.Row314RationalLoopPowers

open Function
open Row314BatchRationalReturns (Returns)

private theorem parity {e : ℤ} (he : e%2=1) (x : ℤ) : (e*x)%2=x%2 := by
  rw [Int.mul_emod,he,one_mul,Int.emod_emod]

private theorem half {x : ℤ} (hx : x%2=0) (e : ℤ) : (e*x)/2=e*(x/2) := by
  have even : x=2*(x/2) := by omega
  have prod : e*x=2*(e*(x/2)) :=
    (congrArg (e*·) even).trans (by ac_rfl)
  rw [prod]
  omega

private theorem step_scale {d e : ℤ} (hd : d%2=1) (he : e%2=1) (x : ℤ) :
    shortcutRationalNumeratorStep (e*d) (e*x)=e*shortcutRationalNumeratorStep d x := by
  simp only [shortcutRationalNumeratorStep,parity he x]
  split_ifs with h
  · exact half h e
  · rw [show 3*(e*x)+e*d=e*(3*x+d) by ring]
    exact half (by omega) _

private theorem iter_scale {d e : ℤ} (hd : d%2=1) (he : e%2=1) (n : ℕ) (x : ℤ) :
    (shortcutRationalNumeratorStep (e*d))^[n] (e*x)=e*(shortcutRationalNumeratorStep d)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply,iterate_succ_apply,step_scale hd he,ih]

private theorem count_scale {d e : ℤ} (hd : d%2=1) (he : e%2=1) (n : ℕ) (x : ℤ) :
    shortcutRationalOddCount (e*d) n (e*x)=shortcutRationalOddCount d n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [shortcutRationalOddCount,parity he,step_scale hd he,ih]

private theorem count_append (d x : ℤ) (r s : ℕ) :
    shortcutRationalOddCount d (r+s) x=shortcutRationalOddCount d r x+
      shortcutRationalOddCount d s ((shortcutRationalNumeratorStep d)^[r] x) := by
  induction r generalizing x with
  | zero => simp [shortcutRationalOddCount]
  | succ r ih =>
    rw [Nat.succ_add,shortcutRationalOddCount,shortcutRationalOddCount,iterate_succ_apply,ih,Nat.add_assoc]

/-- Keep the preperiod, repeat the entire rational cycle n times, and add its odd counts. -/
theorem repeated {d a : ℤ} {j p o : ℕ} (loop : Returns d a j p o) (n : ℕ) :
    Returns d a j (p*n) (o*n) := by
  obtain ⟨lap,odds⟩ := loop
  have periodic : (shortcutRationalNumeratorStep d)^[p] ((shortcutRationalNumeratorStep d)^[j] a)=
      (shortcutRationalNumeratorStep d)^[j] a := by
    rwa [← iterate_add_apply,add_comm]
  have localOdds : shortcutRationalOddCount d p ((shortcutRationalNumeratorStep d)^[j] a)=o := by
    rw [count_append] at odds
    omega
  induction n with
  | zero => simp [Returns]
  | succ n ih =>
    obtain ⟨point,count⟩ := ih
    unfold Returns
    simp only [Nat.mul_succ,← Nat.add_assoc]
    constructor
    · rw [add_comm (j+p*n),iterate_add_apply,point,periodic]
    · rw [count_append d a (j+p*n) p,point,count,localOdds]

/-- An odd common numerator/denominator multiplier preserves the trajectory
    and its parity word. The number of complete turns may also be changed. -/
theorem scale_repeat {d a e : ℤ} {j p o : ℕ} (hd : d%2=1) (he : e%2=1)
    (loop : Returns d a j p o) (n : ℕ) : Returns (e*d) (e*a) j (p*n) (o*n) := by
  obtain ⟨back,odds⟩ := repeated loop n
  exact ⟨by simpa only [iter_scale hd he] using congrArg (e*·) back,
         by simpa only [count_scale hd he] using odds⟩

#print axioms repeated
#print axioms scale_repeat
end CollatzConjecture.Row314RationalLoopPowers
