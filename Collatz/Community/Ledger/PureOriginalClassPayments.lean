import Collatz.Community.Ledger.HeightThreePhysicalLift
import Collatz.Community.Ledger.PureExitBook
import Collatz.Community.Ledger.PureCurrentIndices
import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.ExactEvenGatePrice
namespace CollatzConjecture.PureOriginalClassPayments
open PureOriginalGuard (covered covered_iff)
open Function TriplingNineStackedThree EvenCoverActualParent MixedLateSquare PureOriginalClassLift

theorem exact_order (t q : ℕ) : 2^(exponent t) ∣ originalClass t q+12 ∧
    ¬2^(exponent t+1) ∣ originalClass t q+12 := by
  let a:=exponent t
  have large : 4≤a := by unfold a exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have room:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
  have seed : source t+12=2^a := by
    unfold source MixedBundleTrajectory.B;rw [Nat.mul_one]
    change 2^a-12+12=2^a;omega
  let z:=288*(2^(4*a)*q)
  have form : originalClass t q+12=2^a*(2*z+1) := calc
    _ = (source t+12)+2^(5*a)*(576*q) := by unfold originalClass a;ring
    _ = _ := by rw [seed,show 5*a=a+4*a by omega,pow_add];unfold z;ring
  rw [form]
  refine ⟨dvd_mul_right ..,?_⟩
  rintro ⟨w,h⟩
  rw [pow_succ,Nat.mul_assoc] at h
  have eq:=Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
  omega

private theorem distinct_order {x y a b : ℕ} (step : a+1≤b)
    (no : ¬ 2^(a+1)∣x) (yes : 2^b∣y) : x≠y := by
  rintro rfl
  exact no (dvd_trans (Nat.pow_dvd_pow 2 step) yes)

theorem disjoint {t u q r : ℕ} (different : t≠u) : originalClass t q≠originalClass u r := by
  intro eq
  have same : originalClass t q+12=originalClass u r+12 := congrArg (·+12) eq
  have ordered (m n v w : ℕ) (lt : m<n) : originalClass m v+12≠originalClass n w+12 := by
    have step : exponent m+1≤exponent n := by unfold exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
    exact @distinct_order (originalClass m v+12) (originalClass n w+12) (exponent m) (exponent n)
      step (exact_order m v).2 (exact_order n w).1
  rcases Nat.lt_or_gt_of_ne different with lt|gt
  · exact ordered t u q r lt same
  · exact ordered u t r q gt same.symm

theorem original_price (t q : ℕ) : W (originalClass t q)=81000*originalClass t q := by
  have e : originalClass t q=HeightThreeNormalForm.source (PureCurrentIndices.centre t+2^(5*exponent t)*q) := by
    unfold originalClass HeightThreeNormalForm.source;rw [PureCurrentIndices.shape t];ring
  rw [e,HeightThreeNormalForm.price]

theorem within (t q : ℕ) (limit : t<192) :
    ∃ i j, i≤5*exponent t ∧ j≤2*exponent t ∧
    fee*shortcutStep^[i] (originalClass t q)<81000*originalClass t q ∧
    fee*shortcutStep^[j] (9*originalClass t q-1)<81000*originalClass t q :=
  clocks (PureExitBook.all t limit) q

theorem physical (t q : ℕ) (limit : t<192) :
    ∃ p,9*p≤exponent t ∧
      196609*shortcutStep^[p+exponent t] (9*originalClass t q-1)<81000*originalClass t q :=
  HeightThreePhysicalLift.early (PureExitBook.all t limit) q

/-- Select the three clocks once per grade, before quantifying over the cofactor. -/
theorem uniform (t : ℕ) (limit : t<192) :
    ∃ p i j, 9*p≤exponent t ∧ i≤5*exponent t ∧ j≤2*exponent t ∧ ∀ q,
    let b:=originalClass t q
    196609*shortcutStep^[p+exponent t] (9*b-1)<81000*b ∧
      fee*shortcutStep^[i] b<81000*b ∧ fee*shortcutStep^[j] (9*b-1)<81000*b := by
  obtain ⟨p,i,j,hp,hl,hu,_,phys,_,low,_,high⟩:=PureExitBook.all t limit
  let a:=exponent t
  let b:=source t
  have large : 6≤a := by unfold a exponent MixedLateSquare.grade MixedBundleTrajectory.a;omega
  have sh:=PureCurrentIndices.shape t
  have bg : 1<b := by unfold b;rw [sh];omega
  have il : i+a≤5*a := by change i≤4*a at hl;omega
  have ju : j+a≤2*a := by change j≤a at hu;omega
  refine ⟨p,i+a,j+a,hp,il,ju,?_⟩
  intro q
  have upper (k F : ℕ) (early : 6≤k) (endClock : k≤5*a)
      (cash : F*shortcutStep^[k] (9*b-1)<81000*b) :
      F*shortcutStep^[k] (9*originalClass t q-1)<81000*originalClass t q := by
    change F*shortcutStep^[k] (9*source t-1)<81000*source t at cash
    rw [sh] at cash
    unfold originalClass;rw [sh]
    exact HeightThreePhysicalLift.lift_upper (PureCurrentIndices.centre t) k (5*a)
      F 81000 (576*q) early endClock cash
  have l:=affine (F:=fee) (G:=81000) (d:=1) (b:=b) (x:=b) il bg (by decide) (by omega) (gap low) (576*q)
  rw [one_mul] at l
  exact ⟨upper (p+a) _ (by omega) (by change 9*p≤a at hp;omega) phys,l,
    upper (j+a) _ (by omega) (by omega) high⟩

theorem pay (t q : ℕ) (limit : t<192) {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (originalClass t q)) :
    P (originalClass t q) ↔ P (9*originalClass t q-1) := by
  let b:=originalClass t q
  have bg : 0<b := by unfold b originalClass;rw [PureCurrentIndices.shape t];omega
  obtain ⟨i,j,_,_,l,r⟩:=within t q limit
  have label (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have finish (k x : ℕ) (pos : 0<x) (cash : fee*shortcutStep^[k] x<81000*b) : P x ↔ P 1 := by
    let z:=shortcutStep^[k] x
    have pz : 0<z := by
      have h:=PureExitOdds.lower k x
      have p:0<3^PureExitOdds.odds k x*x := by positivity
      by_contra! h0;change shortcutStep^[k] x≤0 at h0
      rw [Nat.eq_zero_of_le_zero h0,Nat.mul_zero] at h;omega
    apply (label k x).trans
    apply wallet inv below pz
    intro f fit
    rw [ExactEvenGatePrice.price,original_price]
    have h:=Nat.mul_le_mul_left ExactEvenGatePrice.rate fit.le
    exact h.trans_lt (by
      rw [←Nat.mul_assoc]
      change fee*z<81000*b
      exact cash)
  exact (finish i b bg l).trans (finish j (9*b-1) (by omega) r).symm

theorem pay_covered {b : ℕ} {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P b) (hit : covered b=true) : P b ↔ P (9*b-1) := by
  obtain ⟨t,q,small,rfl⟩:=(covered_iff b).1 hit
  exact pay t q small inv below

#print axioms disjoint
#print axioms uniform
#print axioms pay_covered
#print axioms original_price
#print axioms within
#print axioms pay
end CollatzConjecture.PureOriginalClassPayments
