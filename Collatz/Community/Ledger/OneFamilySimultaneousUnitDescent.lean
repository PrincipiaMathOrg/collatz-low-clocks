import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection

namespace CollatzConjecture.OneFamilySimultaneousUnitDescent
open Function OneFamilyRetainedSource TriplingPhysicalBitHorizonWords
open TriplingInverseWordFirstAddress TriplingUniformTernaryWord
set_option maxHeartbeats 1200000

/-- Pull the physical word cylinder back through a positive affine step.
    Its unit part can be inverted after the common power of three is removed. -/
private theorem word_on_progression (a s : ℕ) (positive : 0<s) (unit : a%3≠0) :
    ∃ r E : ℕ, ∃ w : List Bool, Good 1769481 w ∧
      ∀ t, Address w (a+s*(r+3^E*t)) := by
  obtain ⟨v,u,nd,form⟩ := Nat.exists_eq_pow_mul_and_not_dvd positive.ne' 3 (by decide)
  have co : Nat.Coprime 3 u := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr nd
  let E := 5*v+36
  obtain ⟨w,b,_,_,gain,coarse,addr⟩ := uniform_word v a unit
  have split : 6*v+36=v+E := by dsimp [E]; omega
  rw [split] at addr
  let c := b+3^(v+E)*(a+1)
  have lift : c≡b [MOD 3^(v+E)] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have enough : a≤c := by
    have bound := Nat.mul_le_mul_right (a+1)
      (show 1≤(3:ℕ)^(v+E) from Nat.succ_le_of_lt (by positivity))
    dsimp [c]
    omega
  have modA : a≡c [MOD 3^v] := coarse.symm.trans
    (lift.of_dvd (pow_dvd_pow 3 (by omega))).symm
  obtain ⟨h,eqn⟩ := (Nat.modEq_iff_exists_eq_add enough).mp modA
  obtain ⟨r,choice⟩ := mul_class (by positivity : 0<3^E) (co.pow_left E) h
  have hit : a+s*r≡b [MOD 3^(v+E)] := by
    apply Nat.ModEq.trans _ lift
    rw [eqn,pow_add,form]
    simpa only [Nat.mul_assoc] using (choice.mul_left' (3^v)).add_left a
  refine ⟨r,E,w,gain,?_⟩
  intro t
  apply (addr _).mpr
  apply Nat.ModEq.trans _ hit
  have rescale : a+s*(r+3^E*t)=a+s*r+3^(v+E)*(u*t) := by
    rw [form,pow_add]
    ring
  rw [rescale]
  exact Nat.add_modulus_mul_modEq_iff.mpr .rfl

/-- From any positive donor, reach a unit no larger than twice that donor. -/
private theorem reach_unit (z : ℕ) (positive : 0<z) :
    ∃ w j : ℕ, 0<w ∧ w≤2*z ∧ w%3≠0 ∧ shortcutStep^[j] z=w := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases unit : z%3≠0
    · exact ⟨z,0,positive,by omega,unit,rfl⟩
    by_cases even : z%2=0
    · have half : shortcutStep z=z/2 := by rw [step_eq,if_pos even]
      obtain ⟨w,j,wp,small,wu,ends⟩ := ih (z/2) (by omega) (by omega)
      exact ⟨w,j+1,wp,by omega,wu,by rwa [iterate_succ_apply,half]⟩
    · have physical := step_odd (x:=z) (by omega)
      refine ⟨shortcutStep z,1,?_,?_,?_,rfl⟩ <;> omega

private def Paid (n : ℕ) : Prop :=
  ∃ w i j : ℕ, 0<w ∧ w<n ∧ w%3≠0 ∧ shortcutStep^[i] n=shortcutStep^[j] w

/-- Each relative comparison and strict size bound is at the actual source n. -/
private theorem one (a s : ℕ) (increasing : 0<s) :
    ∃ r E : ℕ, ∀ t, Paid (2*(a+s*(r+3^E*t))+1) := by
  obtain ⟨r,E,w,gain,addr⟩ := word_on_progression (3*a+2) (3*s) (by omega) (by omega)
  have gain4 : Good (2*2) w :=
    (Nat.mul_le_mul_right (2^w.length) (by decide : 2*2≤1769481)).trans gain
  refine ⟨r,E,?_⟩
  intro t
  let k := r+3^E*t
  let n := 2*(a+s*k)+1
  let x := 3*a+2+(3*s)*k
  change Paid n
  have source_step : shortcutStep n=x := by
    rw [step_odd (x:=n) (by dsimp [n]; omega)]
    have form : 3*n+1=2*x := by dsimp [n,x]; ring
    rw [form]
    omega
  have xp : 0<x := by dsimp [x]; omega
  have cap : x≤2*n := by
    have he : x=3*(a+s*k)+2 := by dsimp [x]; ring
    rw [he]
    dsimp [n]
    omega
  obtain ⟨z,zp,price,route⟩ := strict_payment_at_most
    (a:=2) (B:=n) (K:=2) (by decide) xp cap gain4 (addr t)
  have contact : shortcutStep^[w.length] z=x := (itinerary route).1
  obtain ⟨v,j,vp,small,vu,hv⟩ := reach_unit z zp
  refine ⟨v,j+1,w.length,vp,by omega,vu,?_⟩
  calc
    shortcutStep^[j+1] n = shortcutStep^[j] x := by rw [iterate_succ_apply,source_step]
    _ = shortcutStep^[j+w.length] z := by rw [iterate_add_apply,contact]
    _ = shortcutStep^[w.length+j] z := by rw [Nat.add_comm j w.length]
    _ = shortcutStep^[w.length] v := by rw [iterate_add_apply,hv]

/-- For a finite list of odd affine source families n(t)=2(a+s*t)+1 of positive
    stride, a single ternary subprogression gives every original source its own
    strictly smaller positive ternary unit with an ordinary orbit meeting. -/
theorem simultaneous_unit_descent (rays : List (ℕ × ℕ))
    (increasing : ∀ p ∈ rays, 0<p.2) :
    ∃ r E : ℕ, ∀ t, ∀ p ∈ rays, let n:=2*(p.1+p.2*(r+3^E*t))+1
      ∃ w i j : ℕ, 0<w ∧ w<n ∧ w%3≠0 ∧ shortcutStep^[i] n=shortcutStep^[j] w := by
  change ∃ r E : ℕ, ∀ t, ∀ p ∈ rays, Paid (2*(p.1+p.2*(r+3^E*t))+1)
  induction rays with
  | nil => exact ⟨0,0,by simp⟩
  | cons p ps ih =>
    obtain ⟨c,d,old⟩ := ih (fun q hq => increasing q (by simp [hq]))
    have sp : 0<p.2 := increasing p (by simp)
    obtain ⟨r,E,new⟩ := one (p.1+p.2*c) (p.2*3^d) (Nat.mul_pos sp (by positivity))
    refine ⟨c+3^d*r,d+E,?_⟩
    intro t q hq
    have coord : c+3^d*r+3^(d+E)*t=c+3^d*(r+3^E*t) := by rw [pow_add]; ring
    rw [coord]
    rcases List.mem_cons.mp hq with eqn | elsewhere
    · subst q
      have physical : 2*(p.1+p.2*(c+3^d*(r+3^E*t)))+1 =
          2*((p.1+p.2*c)+(p.2*3^d)*(r+3^E*t))+1 := by ring
      rw [physical]
      exact new t
    · exact old _ q elsewhere

#print axioms simultaneous_unit_descent
end CollatzConjecture.OneFamilySimultaneousUnitDescent
