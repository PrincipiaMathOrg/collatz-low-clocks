import Collatz.Community.Ledger.TriplingClockThirteenResidualCrestReturn
import Collatz.Community.Ledger.TriplingClockThirteenDenseEarlierParents

namespace CollatzConjecture.TriplingClockThirteenCrestFold
open TriplingClockThirteenResidualCrestReturn TriplingClockThirteenDepthZeroPhaseThreeResidual
open Function

private def Coeff (h q : ℕ) : Prop := 19*3^h*3^q ≤ 10*2^h*4^q

private theorem twoMore {h q : ℕ} (hc : Coeff h q) : Coeff (h+2) (q+3) := by
  unfold Coeff at *
  calc
    19*3^(h+2)*3^(q+3) = (19*3^h*3^q)*243 := by simp only [pow_add]; ring
    _ ≤ (10*2^h*4^q)*256 := Nat.mul_le_mul hc (by decide)
    _ = _ := by simp only [pow_add]; ring

private theorem steps {h q : ℕ} (hc : Coeff h q) (n : ℕ) : Coeff (h+2*n) (q+3*n) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => simpa only [Nat.mul_succ, Nat.add_assoc] using twoMore ih

private theorem moreQ {h q q' : ℕ} (hc : Coeff h q) (hqq : q ≤ q') : Coeff h q' := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hqq
  unfold Coeff at *
  calc
    19*3^h*3^(q+u) = (19*3^h*3^q)*3^u := by rw [pow_add]; ring
    _ ≤ (10*2^h*4^q)*4^u := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [pow_add]; ring

private theorem coeff_of_large (h q : ℕ) (hh : 54 ≤ h) (hq : 3*h ≤ 2*q+5) : Coeff h q := by
  let n := (h-54)/2
  by_cases he : h=54+2*n
  · have head : Coeff 54 79 := by unfold Coeff; decide
    have atq := steps head n
    rw [← he] at atq
    exact moreQ atq (by omega)
  · have ho : h=55+2*n := by dsimp [n] at *; omega
    have head : Coeff 55 80 := by unfold Coeff; decide
    have atq := steps head n
    rw [← ho] at atq
    exact moreQ atq (by omega)

/-- The original interval pays the entire high-valuation tail of every crest. -/
theorem crestFold_price (h k m r B : ℕ) (hh : 54 ≤ h) (hk : 3*h-3 ≤ k)
    (hm : 0 < m) (_hr : 0 < r) (ha : 3^(h-1)*m=1+2^k*r)
    (hB : 729*B+8165=8192*(2^h*m)) :
    38*(1+2^((k-1)%2)*3^((k-1)/2+1)*r)<B := by
  let q := (k-1)/2
  let e := (k-1)%2
  have hq : 3*h ≤ 2*q+5 := by dsimp [q]; omega
  have hc := coeff_of_large h q hh hq
  have h3 : 3^(h-1)*3=(3:ℕ)^h := by rw [← pow_succ]; congr 1; omega
  have h2 : (2:ℕ)^k=2^e*2*4^q := by
    have eqn : k=e+(1+2*q) := by dsimp [e,q]; omega
    calc
      (2:ℕ)^k=2^(e+(1+2*q)) := congrArg _ eqn
      _ = _ := by simp only [pow_add,pow_mul,pow_one]; ring
  have sc : (38*(2^e*3^(q+1)))*3^(h-1) ≤ (10*2^h)*2^k := by
    calc
      (38*(2^e*3^(q+1)))*3^(h-1) = (2*2^e)*(19*(3^(h-1)*3)*3^q) := by rw [pow_succ]; ring
      _ = (2*2^e)*(19*3^h*3^q) := by rw [h3]
      _ ≤ (2*2^e)*(10*2^h*4^q) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [h2]; ring
  have hprice : 38*(2^e*3^(q+1)*r) ≤ 10*(2^h*m) := by
    have hmul : (38*(2^e*3^(q+1)*r))*2^k ≤ (10*(2^h*m))*2^k := by
      calc
        (38*(2^e*3^(q+1)*r))*2^k = (38*(2^e*3^(q+1)))*(2^k*r) := by ring
        _ ≤ (38*(2^e*3^(q+1)))*(3^(h-1)*m) := Nat.mul_le_mul_left _ (by omega)
        _ = ((38*(2^e*3^(q+1)))*3^(h-1))*m := by ring
        _ ≤ ((10*2^h)*2^k)*m := Nat.mul_le_mul_right m sc
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hX : 64 ≤ 2^h*m := calc
    64 = (2:ℕ)^6 := by decide
    _ ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^h*m := Nat.le_mul_of_pos_right _ hm
  change 38*(1+2^e*3^(q+1)*r)<B
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem pairStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ) :
    P (1+4*w) ↔ P (1+3*w) := by
  have first : shortcutStep (1+4*w) = 2+6*w := by
    unfold shortcutStep
    split <;> rename_i c <;> simp only [Nat.even_iff] at c <;> omega
  have second : shortcutStep (2+6*w) = 1+3*w := by
    unfold shortcutStep
    split <;> rename_i c <;> simp only [Nat.even_iff] at c <;> omega
  exact (first ▸ hp (1+4*w)).trans (second ▸ hp (2+6*w))

private theorem foldPairs {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q w : ℕ) :
    P (1+4^q*w) ↔ P (1+3^q*w) := by
  induction q generalizing w with
  | zero => rfl
  | succ q ih =>
    rw [show 4^(q+1)*w = 4*(4^q*w) by rw [pow_succ]; ring,
        show 3^(q+1)*w = 3^q*(3*w) by rw [pow_succ]; ring]
    exact (pairStep hp (4^q*w)).trans (by simpa only [mul_left_comm] using ih (3*w))

theorem crestFold_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h k m r : ℕ) (hh : 0 < h) (hk : 0 < k) (ha : 3^(h-1)*m=1+2^k*r) :
    P (3^h*m-1) ↔ P (1+2^((k-1)%2)*3^((k-1)/2+1)*r) := by
  have a3 : 3^h*m=3*(3^(h-1)*m) := by
    conv_lhs => rw [show h=(h-1)+1 by omega, pow_succ]
    ring
  have a2 : 2^k=2*2^(k-1) := by
    conv_lhs => rw [show k=(k-1)+1 by omega, pow_succ]
    ring
  have start : 3^h*m-1=2*(1+3*2^(k-1)*r) := by
    rw [a3,ha,a2,show 3*(1+2*2^(k-1)*r)=2*(1+3*2^(k-1)*r)+1 by ring]
    omega
  have halv (n : ℕ) : P (2*n) ↔ P n := by
    simpa [shortcutStep,Nat.even_iff] using hp (2*n)
  have scales : (2:ℕ)^(k-1)=4^((k-1)/2)*2^((k-1)%2) := by
    conv_lhs => rw [show k-1=2*((k-1)/2)+(k-1)%2 by omega, pow_add, pow_mul]
    rfl
  have f := foldPairs hp ((k-1)/2) (2^((k-1)%2)*(3*r))
  rw [show 4^((k-1)/2)*(2^((k-1)%2)*(3*r))=3*2^(k-1)*r by rw [scales]; ring,
      show 3^((k-1)/2)*(2^((k-1)%2)*(3*r))=2^((k-1)%2)*3^((k-1)/2+1)*r by rw [pow_succ]; ring] at f
  rw [start]
  exact (halv _).trans f

private theorem iterLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem crestFold_parent_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j h k m r : ℕ) (hh : 0 < h) (hk : 0 < k) (hm : 0 < m)
    (physical : crestResidualX13 j=2^h*m) (ha : 3^(h-1)*m=1+2^k*r)
    (price : 38*(1+2^((k-1)%2)*3^((k-1)/2+1)*r)<residualParent13 j)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have e : residualParent13 j=96787+147456*crestResidualIndex13 j := by
    unfold residualParent13 crestResidualIndex13; omega
  have single := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw (crestResidualIndex13 j)
    (by rwa [← e])
  rw [← e] at single
  apply single.mpr
  rw [show 27*(319+486*crestResidualIndex13 j)=crestResidualX13 j-1 by
    unfold crestResidualIndex13 crestResidualX13; omega, physical]
  have run := iterLabel hp h (2^h*m-1)
  rw [adaptive_odd_shift h m hm] at run
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (n:=1+2^((k-1)%2)*3^((k-1)/2+1)*r) (by omega)
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact run.trans ((crestFold_label hp h k m r hh hk ha).trans paid)

theorem crestFold_parent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j h k m r : ℕ) (hh : 54 ≤ h) (hk : 3*h-3 ≤ k) (hm : 0 < m) (hr : 0 < r)
    (physical : crestResidualX13 j=2^h*m) (ha : 3^(h-1)*m=1+2^k*r)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have budget : 729*residualParent13 j+8165=8192*(2^h*m) := by
    rw [←physical]
    unfold residualParent13 crestResidualX13
    omega
  exact crestFold_parent_of_price hp hw j h k m r (by omega) (by omega) hm physical ha
    (crestFold_price h k m r (residualParent13 j) hh hk hm hr ha budget) below

private def DeepCoeff (h q : ℕ) : Prop := 307800*3^h*3^q ≤ 2^h*4^q

private theorem deepTwoMore {h q : ℕ} (hc : DeepCoeff h q) : DeepCoeff (h+2) (q+3) := by
  unfold DeepCoeff at *
  calc
    307800*3^(h+2)*3^(q+3) = (307800*3^h*3^q)*243 := by simp only [pow_add]; ring
    _ ≤ (2^h*4^q)*256 := Nat.mul_le_mul hc (by decide)
    _ = _ := by simp only [pow_add]; ring

private theorem deepSteps {h q : ℕ} (hc : DeepCoeff h q) (n : ℕ) : DeepCoeff (h+2*n) (q+3*n) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => simpa only [Nat.mul_succ, Nat.add_assoc] using deepTwoMore ih

private theorem deepMoreQ {h q q' : ℕ} (hc : DeepCoeff h q) (hqq : q ≤ q') : DeepCoeff h q' := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hqq
  unfold DeepCoeff at *
  calc
    307800*3^h*3^(q+u) = (307800*3^h*3^q)*3^u := by rw [pow_add]; ring
    _ ≤ (2^h*4^q)*4^u := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [pow_add]; ring

private theorem deepCoeff_of_large (h q : ℕ) (hq : 3*h+98 ≤ 2*q) : DeepCoeff h q := by
  let n := h/2
  by_cases he : h=0+2*n
  · have head : DeepCoeff 0 49 := by unfold DeepCoeff; decide
    have atq := deepSteps head n
    rw [← he] at atq
    exact deepMoreQ atq (by omega)
  · have ho : h=1+2*n := by dsimp [n] at *; omega
    have head : DeepCoeff 1 51 := by unfold DeepCoeff; decide
    have atq := deepSteps head n
    rw [← ho] at atq
    exact deepMoreQ atq (by omega)

theorem genericFold_halfBudget (h k m r B : ℕ) (hh : 1≤h) (hk : 3*h+100≤k)
    (ha : 3^(h-1)*m=1+2^k*r) (hX : 2^h*m≤8100*B) :
    76*(2^((k-1)%2)*3^((k-1)/2+1)*r)≤B := by
  let q := (k-1)/2
  let e := (k-1)%2
  have hq : 3*h+98 ≤ 2*q := by dsimp [q]; omega
  have hc := deepCoeff_of_large h q hq
  have h3 : 3^(h-1)*3=(3:ℕ)^h := by rw [← pow_succ]; congr 1; omega
  have h2 : (2:ℕ)^k=2^e*2*4^q := by
    have eqn : k=e+(1+2*q) := by dsimp [e,q]; omega
    calc
      (2:ℕ)^k=2^(e+(1+2*q)) := congrArg _ eqn
      _ = _ := by simp only [pow_add,pow_mul,pow_one]; ring
  have sc : (615600*(2^e*3^(q+1)))*3^(h-1) ≤ (2^h)*2^k := by
    calc
      (615600*(2^e*3^(q+1)))*3^(h-1) = (2*2^e)*(307800*(3^(h-1)*3)*3^q) := by rw [pow_succ]; ring
      _ = (2*2^e)*(307800*3^h*3^q) := by rw [h3]
      _ ≤ (2*2^e)*(2^h*4^q) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [h2]; ring
  have hprice : 615600*(2^e*3^(q+1)*r) ≤ (2^h*m) := by
    have hmul : (615600*(2^e*3^(q+1)*r))*2^k ≤ ((2^h*m))*2^k := by
      calc
        (615600*(2^e*3^(q+1)*r))*2^k = (615600*(2^e*3^(q+1)))*(2^k*r) := by ring
        _ ≤ (615600*(2^e*3^(q+1)))*(3^(h-1)*m) := Nat.mul_le_mul_left _ (by omega)
        _ = ((615600*(2^e*3^(q+1)))*3^(h-1))*m := by ring
        _ ≤ ((2^h)*2^k)*m := Nat.mul_le_mul_right m sc
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  change 76*(2^e*3^(q+1)*r)≤B
  omega

theorem genericFold_price (h k m r B : ℕ) (hh : 1≤h) (hk : 3*h+100≤k)
    (ha : 3^(h-1)*m=1+2^k*r) (hX : 2^h*m≤8100*B) (hB : 100≤B) :
    38*(1+2^((k-1)%2)*3^((k-1)/2+1)*r)<B := by
  have hhf := genericFold_halfBudget h k m r B hh hk ha hX
  rw [Nat.mul_add,Nat.mul_one]
  omega

open TriplingClockThirteenDenseEarlierParents

def deepHeight : Bool → ℕ | false => 37 | true => 51

def deepHead : Bool → ℕ → ℕ
  | false, j => 12813990190816446560 + 36472996377170786403*j
  | true, j => 46427678348808681058780460 + 174449211009120179071170507*j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem deepRelease (deep : Bool) (j : ℕ) :
    shortcutStep^[deepHeight deep] (gate deep j) = deepHead deep j := by
  cases deep with
  | false =>
    change shortcutStep^[37] (230951267109699580+657366253849018368*j) = _
    rw [show 657366253849018368*j=2^37*(4782969*j) by ring, shortcutIterate_add_pow,
      show shortcutStep^[37] 230951267109699580=12813990190816446560 by decide +kernel,
      show shortcutSlope 37 230951267109699580=7625597484987 by decide +kernel]
    unfold deepHead
    ring
  | true =>
    change shortcutStep^[51] (2866390147235707879420+10770288703062316941312*j) = _
    rw [show 10770288703062316941312*j=2^51*(4782969*j) by ring, shortcutIterate_add_pow,
      show shortcutStep^[51] 2866390147235707879420=46427678348808681058780460 by decide +kernel,
      show shortcutSlope 51 2866390147235707879420=36472996377170786403 by decide +kernel]
    unfold deepHead
    ring

theorem deepParentBounds (deep : Bool) (j : ℕ) :
    deepHead deep j+1 ≤ 8100*parent (gate deep j) ∧ 100 ≤ parent (gate deep j) := by
  cases deep <;>
    simp [deepHead,parent,gate,TriplingClockThirteenEarlierGateSelector.targetSeed,
      TriplingClockThirteenEarlierGateSelector.targetStride] <;> omega

theorem deepFold_parent_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j h k m r : ℕ) (hh : 0 < h) (hk : 0 < k) (hm : 0 < m)
    (physical : deepHead deep j+1=2^h*m) (crest : 3^(h-1)*m=1+2^k*r)
    (price : 38*(1+2^((k-1)%2)*3^((k-1)/2+1)*r)<parent (gate deep j))
    (below : TriplingAgreementBelowWith W P (parent (gate deep j))) :
    let c := gate deep j
    let b := parent c
    (P (c/4) ↔ P 1) ∧ (P c ↔ P 1) ∧ (P c ↔ P (9*c-1)) ∧ (P b ↔ P (9*b-1)) := by
  dsimp only
  have atHead := labelIterate hp (deepHeight deep) (gate deep j)
  rw [deepRelease] at atHead
  have start : deepHead deep j=2^h*m-1 := by omega
  have run := labelIterate hp h (deepHead deep j)
  rw [start,adaptive_odd_shift h m hm] at run
  rw [start] at atHead
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (n:=1+2^((k-1)%2)*3^((k-1)/2+1)*r) (by omega)
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have low := atHead.trans (run.trans ((crestFold_label hp h k m r hh hk crest).trans paid))
  obtain ⟨high, bridge⟩ := earlierTransfer hp hw deep j below
  have cg := low.trans high.symm
  have four : 2^2*(gate deep j/4)=gate deep j := by
    cases deep <;>
      simp [gate,TriplingClockThirteenEarlierGateSelector.targetSeed,
        TriplingClockThirteenEarlierGateSelector.targetStride] <;> omega
  have halves := shortcutFork_halvings 2 (gate deep j/4)
  rw [four] at halves
  have down := labelIterate hp 2 (gate deep j)
  rw [halves] at down
  exact ⟨down.symm.trans low,low,cg,bridge.mpr cg⟩

theorem deepFold_parent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j h k m r : ℕ) (hh : 1≤h) (hk : 3*h+100≤k)
    (physical : deepHead deep j+1=2^h*m) (crest : 3^(h-1)*m=1+2^k*r)
    (below : TriplingAgreementBelowWith W P (parent (gate deep j))) :
    let c := gate deep j
    let b := parent c
    (P (c/4) ↔ P 1) ∧ (P c ↔ P 1) ∧ (P c ↔ P (9*c-1)) ∧ (P b ↔ P (9*b-1)) := by
  obtain ⟨ratio, big⟩ := deepParentBounds deep j
  rw [physical] at ratio
  have pos : 0 < m := by
    by_contra! z
    simp [show m=0 by omega] at physical
  exact deepFold_parent_of_price hp hw deep j h k m r hh (by omega) pos physical crest
    (genericFold_price h k m r _ hh hk crest ratio big) below

#print axioms crestFold_parent
#print axioms deepFold_parent
end CollatzConjecture.TriplingClockThirteenCrestFold
