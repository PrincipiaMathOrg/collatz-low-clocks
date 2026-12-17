import Collatz.Community.Ledger.ThreeLow303CalibratedResidual

/-! # Retained physical comparisons and the negative-one floor twelve

The three-parent comparison gives negative grade 12 on residue one using the
224 and 303 clauses. The 314 parent gives grade 11 on the same residue. Its
literal upper has centre -127 and coefficient 2^19 * 3^3. All four residual
clauses remain open and their original cofactors stay universally quantified.
The colour-one paths are the comparisons from n-1225289655 and its corrected
retained-314 extension.
-/

namespace CollatzConjecture.ThreeRetainedNegative12Residual

open ThreeHeightSixPositiveResidual ThreeShallowMergeResidual
open ThreeLow303CalibratedResidual (R)
open private run minus_run shallow_two from Collatz.Community.Ledger.ThreeShallowMergeResidual

abbrev Low224 (P : ℕ → Prop) := ∀ k, ¬ 2^28 ∣ 56+72*k → ¬ Shallow k → k%16≠9 → Q P (244+288*k)
abbrev Low314 (P : ℕ → Prop) := ∀ z, ¬ 2^26 ∣ 46+162*z → Q P (82+288*z)
def RetainedPhysical (P : ℕ → Prop) : Prop := Low224 P ∧ Low303 P ∧ Low314 P

def BoundedResidual12 (P : ℕ → Prop) : Prop :=
  Low224 P ∧ Low303 P ∧ Low314 P ∧
  (∀ t e u h w, Coordinates t e u h w → ¬ Shallow (9+16*t) → e ≤ 10 → h ≤ 31 → A P h w)

private abbrev N (P : ℕ → Prop) (g r : ℕ) := P (3^g*r-1)

private theorem subtract {x a c : ℕ} (eq : x=a+c) : x-c=a := by rw [eq,Nat.add_sub_cancel]

private theorem retained (a d i s M m v : ℕ) (small : m ∣ M) (step : m ∣ d*s)
    (residue : (a+d*i)%m≠0) : ¬ M ∣ a+d*(i+s*v) := by
  intro bad
  have mod := Nat.mod_eq_zero_of_dvd (dvd_trans small bad)
  rw [show a+d*(i+s*v)=(a+d*i)+(d*s)*v by ring,Nat.add_mod,Nat.mul_mod,
      Nat.mod_eq_zero_of_dvd step,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at mod
  exact residue mod

private theorem indexed (r : ℕ) (colour : r%3=1) : r=1+3*(r/3) := by
  have x := Nat.mod_add_div r 3
  rwa [colour,eq_comm] at x

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private abbrev Clock (m a b c d : ℕ) : Prop := c ≤ a ∧ d ≤ b ∧ 2^m ∣ a ∧
  shortcutStep^[m] (a-c)=b-d ∧ shortcutSlope m (a-c)*(a/2^m)=b

private theorem path (m a b c d : ℕ) (clock : Clock m a b c d) (r : ℕ) (hr : 0<r) :
    P (a*r-c) ↔ P (b*r-d) := by
  obtain ⟨ca,db,steps⟩ := clock
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hr
  have walk := run hp m (a-c) a (b-d) b steps v
  have left : a*(1+v)-c=(a-c)+a*v := by rw [Nat.mul_add,Nat.mul_one]; omega
  have right : b*(1+v)-d=(b-d)+b*v := by rw [Nat.mul_add,Nat.mul_one]; omega
  rwa [left,right]

omit hp in
private theorem literal_upper (a c r : ℕ) (q : Q P (a*r-c)) :
    P (a*r-c) ↔ P ((9*a)*r-(9*c+1)) := by
  simpa only [Q,Nat.mul_sub,Nat.sub_sub,←Nat.mul_assoc] using q

private theorem old (low : Low303 P) (g r : ℕ) (hr : 0<r) (hg : 13 ≤ g) : N P g r ↔ R P r := by
  simpa only [N,pow_zero,Nat.one_mul] using
    ThreeLow303CalibratedResidual.negative_grid hp low 0 g r hr (by omega)

omit hp in
private theorem parents12 (l224 : Low224 P) (l303 : Low303 P) (r : ℕ) (colour : r%3=1) :
    Q P ((2^13*3^7)*r-53) ∧ Q P ((2^19*3)*r-5) ∧ Q P ((2^20*3^3)*r-44) := by
  let v := r/3
  have f : r=1+3*v := indexed r colour
  rw [f]
  refine ⟨?_,?_,?_⟩
  · rw [show (2^13*3^7)*(1+3*v)-53=91+144*(124415+373248*v) by apply subtract; ring]
    exact l303 _ (retained 272 432 124415 373248 (2^27) 64 v (by decide) (by decide) (by decide))
  · rw [show (2^19*3)*(1+3*v)-5=91+144*(10922+32768*v) by apply subtract; ring]
    exact l303 _ (retained 272 432 10922 32768 (2^27) 32 v (by decide) (by decide) (by decide))
  · let k := 98303+294912*v
    rw [show (2^20*3^3)*(1+3*v)-44=244+288*k by apply subtract; dsimp only [k]; ring]
    apply l224 k (retained 56 72 98303 294912 (2^28) 32 v (by decide) (by decide) (by decide))
    · rintro (bad | bad) <;> dsimp only [k] at bad <;> omega
    · dsimp only [k]; omega

/-- All six endpoint comparisons use the same positive residue-one cofactor. -/
private theorem colour_one_twelve (l224 : Low224 P) (l303 : Low303 P) (r : ℕ) (hr : 0<r)
    (colour : r%3=1) : N P 12 r ↔ R P r := by
  obtain ⟨qa,qz,qb⟩ := parents12 l224 l303 r colour
  have al := path hp 13 (2^13*3^7) (3^12) 53 1 (by decide +kernel) r hr
  have au := path hp 9 (9*(2^13*3^7)) (2^4*3^12) 478 25 (by decide +kernel) r hr
  have zu := path hp 15 (9*(2^19*3)) (2^4*3^12) 46 25 (by decide +kernel) r hr
  have zl := path hp 19 (2^19*3) (3^14) 5 7 (by decide +kernel) r hr
  have bu := path hp 20 (9*(2^20*3^3)) (3^14) 397 7 (by decide +kernel) r hr
  have bl := path hp 20 (2^20*3^3) (3^17) 44 1 (by decide +kernel) r hr
  have left := al.symm.trans ((literal_upper _ _ r qa).trans (au.trans zu.symm))
  have mid := (literal_upper _ _ r qz).symm.trans (zl.trans bu.symm)
  have right := (literal_upper _ _ r qb).symm.trans (bl.trans (old hp l303 17 r hr (by decide)))
  exact left.trans (mid.trans right)

private theorem shallow_parent (l303 : Low303 P) (k : ℕ) (hit : k%27=25) : Q P (244+288*k) := by
  let v := k/27
  have form : k=25+27*v := by have x := Nat.mod_add_div k 27; rwa [hit,eq_comm] at x
  rw [form]
  exact (shallow_two hp v).mpr (l303 _ (retained 272 432 30 32 (2^27) 32 v (by decide) (by decide) (by decide)))

private theorem parents11 (physical : RetainedPhysical P) (r : ℕ) (colour : r%3=1) :
    Q P ((2^19*3)*r-14) ∧ Q P ((2^20*9)*r-44) := by
  let v := r/3
  have f : r=1+3*v := indexed r colour
  rw [f]
  constructor
  · rw [show (2^19*3)*(1+3*v)-14=82+288*(5461+16384*v) by apply subtract; ring]
    exact physical.2.2 _ (retained 46 162 5461 16384 (2^26) 16 v (by decide) (by decide) (by decide))
  · let k := 32767+98304*v
    rw [show (2^20*9)*(1+3*v)-44=244+288*k by apply subtract; dsimp only [k]; ring]
    by_cases hit : k%27=25
    · exact shallow_parent hp physical.2.1 k hit
    apply physical.1 k (retained 56 72 32767 98304 (2^28) 32 v (by decide) (by decide) (by decide))
    · rintro (bad | bad)
      · exact hit bad
      · dsimp only [k] at bad; omega
    · dsimp only [k]; omega

/-- Negative grade eleven for every positive residue-one cofactor. -/
theorem negative_eleven_one (physical : RetainedPhysical P) (r : ℕ) (hr : 0<r) (colour : r%3=1) :
    P (3^11*r-1) ↔ R P r := by
  obtain ⟨qb,qc⟩ := parents11 hp physical r colour
  have bl := path hp 19 (2^19*3) (3^13) 14 7 (by decide +kernel) r hr
  have bu := path hp 19 (2^19*3^3) (3^11) 127 1 (by decide +kernel) r hr
  have cl := path hp 20 (2^20*9) (3^16) 44 1 (by decide +kernel) r hr
  have cu := path hp 20 (9*(2^20*9)) (3^13) 397 7 (by decide +kernel) r hr
  have from_upper := bu.symm.trans ((literal_upper _ _ r qb).symm.trans bl)
  have to_lower := cu.symm.trans ((literal_upper _ _ r qc).symm.trans cl)
  exact from_upper.trans (to_lower.trans (old hp physical.2.1 16 r hr (by decide)))

private theorem double_core (l303 : Low303 P) (r : ℕ) (hr : 0<r) : R P (2*r) ↔ R P r := by
  have left := ThreeLow303CalibratedResidual.negative_grid hp l303 13 0 (2*r) (by omega) (by decide)
  have right := ThreeLow303CalibratedResidual.negative_grid hp l303 14 0 r hr (by decide)
  simp only [pow_zero,Nat.mul_one] at left right
  rw [show 2^13*(2*r)=2^14*r by ring] at left
  exact left.symm.trans right

private theorem triple_core (l303 : Low303 P) (r : ℕ) (hr : 0<r) : R P (3*r) ↔ R P r := by
  have left := old hp l303 13 (3*r) (by omega) (by decide)
  have right := old hp l303 14 r hr (by decide)
  unfold N at left right
  rw [show 3^13*(3*r)=3^14*r by ring] at left
  exact left.symm.trans right

private theorem all_twelve (physical : RetainedPhysical P) (r : ℕ) (hr : 0<r) : N P 12 r ↔ R P r := by
  by_cases one : r%3=1
  · exact colour_one_twelve hp physical.1 physical.2.1 r hr one
  by_cases two : r%3=2
  · have colour : (2*r)%3=1 := by rw [Nat.mul_mod,two]
    have paid := negative_eleven_one hp physical (2*r) (by omega) colour
    have step : P (3^11*(2*r)-1) ↔ N P 12 r := by
      rw [show 3^11*(2*r)=2^1*(3^11*r) by ring]
      change P (2^1*(3^11*r)-1) ↔ P (3^12*r-1)
      rw [show 3^12*r=3^1*(3^11*r) by ring]
      exact minus_run hp 1 (3^11*r) (by positivity)
    exact step.symm.trans (paid.trans (double_core hp physical.2.1 r hr))
  have divides : 3 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨v,rfl⟩ := divides
  have vp : 0<v := by omega
  have lifted := old hp physical.2.1 13 v vp (by decide)
  unfold N at lifted ⊢
  rw [show 3^12*(3*v)=3^13*v by ring]
  exact lifted.trans (triple_core hp physical.2.1 v vp).symm

/-- The full mixed negative-one grid includes grade twelve at every positive cofactor. -/
theorem negative_grid (physical : RetainedPhysical P) (H E r : ℕ) (hr : 0<r) (grade : 12 ≤ H+E) :
    P (2^H*3^E*r-1) ↔ R P r := by
  by_cases high : 13 ≤ H+E
  · exact ThreeLow303CalibratedResidual.negative_grid hp physical.2.1 H E r hr high
  have crest : P (2^H*3^E*r-1) ↔ N P (H+E) r := by
    simpa only [N,pow_add,Nat.mul_assoc] using minus_run hp H (3^E*r) (by positivity)
  rw [show H+E=12 by omega] at crest
  exact crest.trans (all_twelve hp physical r hr)

private theorem halves (a w : ℕ) : P (2^a*w) ↔ P w := by
  induction a with
  | zero => simp
  | succ a ih =>
    have one := run hp 1 0 2 0 1 (by decide +kernel) (2^a*w)
    simp only [Nat.zero_add,Nat.one_mul] at one
    rw [show 2^(a+1)*w=2*(2^a*w) by rw [pow_succ]; ring]
    exact one.trans ih

omit hp in
private theorem coordinate_colour (u t : ℕ) (shape : 2^11*u=449+729*t) : u%3=1 := by
  have mod := congrArg (·%3) shape
  change (2^11*u)%3=(449+729*t)%3 at mod
  rw [show 449+729*t=2+3*(149+243*t) by ring,Nat.add_mul_mod_self_left,
      Nat.mul_mod,show (2^11:ℕ)%3=2 by decide] at mod
  have trits : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases trits with zero | one | two
  · rw [zero] at mod; contradiction
  · exact one
  · rw [two] at mod; contradiction

/-- The removed exponent-eleven comparison already uses only the retained 224 and 303 clauses. -/
private theorem coordinate_eleven (l224 : Low224 P) (l303 : Low303 P) (t u h w : ℕ)
    (co : Coordinates t 11 u h w) : A P h w := by
  obtain ⟨up,_,_,_,_,_,hh,shape,positive⟩ := co
  have small := colour_one_twelve hp l224 l303 u up (coordinate_colour u t shape)
  have large := old hp l303 13 u up (by decide)
  have low_end : N P 12 u ↔ P w := by
    change P (3^12*u-1) ↔ P w
    rw [←positive,show 1+2^(h-1)*w-1=2^(h-1)*w by omega]
    exact halves hp (h-1) w
  have high_end : P (1+2^h*w) ↔ N P 13 u := by
    have coef : 3^13*u=3*(1+2^(h-1)*w) := by rw [positive]; ring
    have bits : 2^h*w=2*(2^(h-1)*w) := by
      conv_lhs => rw [show h=(h-1)+1 by omega,pow_succ]
      ring
    change P (1+2^h*w) ↔ P (3^13*u-1)
    rw [bits,coef,show 3*(1+2^(h-1)*w)-1=2+3*(2^(h-1)*w) by omega]
    exact run hp 1 1 2 2 3 (by decide +kernel) (2^(h-1)*w)
  exact low_end.symm.trans (small.trans (large.symm.trans high_end.symm))

private theorem residual_iff : ThreeLow303CalibratedResidual.BoundedResidual P ↔ BoundedResidual12 P := by
  constructor
  · intro prior
    refine ⟨prior.1,prior.2.1,prior.2.2.1,?_⟩
    intro t e u h w co shallow he hh
    exact prior.2.2.2 t e u h w co shallow (by omega) hh
  · intro reduced
    refine ⟨reduced.1,reduced.2.1,reduced.2.2.1,?_⟩
    intro t e u h w co shallow he hh
    by_cases small : e ≤ 10
    · exact reduced.2.2.2 t e u h w co shallow small hh
    have eq : e=11 := by omega
    subst e
    exact coordinate_eleven hp reduced.1 reduced.2.1 t u h w co

/- The accepted predecessor supplies the two global equivalences. -/

/-- The three bottom comparisons are equivalent to the retained clauses and the bounded coordinates. -/
theorem allBottom_iff_bounded_residual : ThreeGlobalResidual.AllBottomQ P ↔ BoundedResidual12 P :=
  (ThreeLow303CalibratedResidual.allBottom_iff_bounded_residual hp).trans (residual_iff hp)

omit hp in
/-- All cofactors at the remaining index pairs are included in the Collatz criterion. -/
theorem collatz_iff_bounded_residual : (∀ n, 0<n → ReachesOne n) ↔ BoundedResidual12 ReachesOne := by
  have invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact ThreeLow303CalibratedResidual.collatz_iff_bounded_residual.trans (residual_iff invariant)

#print axioms negative_eleven_one
#print axioms negative_grid
#print axioms allBottom_iff_bounded_residual
#print axioms collatz_iff_bounded_residual

end CollatzConjecture.ThreeRetainedNegative12Residual
