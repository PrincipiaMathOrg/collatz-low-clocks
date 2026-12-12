import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.Row314CriticalTransfer

namespace CollatzConjecture.Row314SparseForward

open TriplingMersenneSupport (S)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open ForwardFreeHalving (E2)
open OneFamilyChainEndToEnd (label_iterate)

set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

def Four (P : ℕ → Prop) (u : ℕ) : Prop :=
  P (4*u-1) ↔ P (64*u-1)

structure Pivot (P : ℕ → Prop) (u : ℕ) : Prop where
  residual : E2 u
  apart : ¬Four P u
  prior : ∀ v, 0<v → v<u → Four P v

variable {P : ℕ → Prop} {u c : ℕ}

theorem up (inv : Inv P) (sp : S c) (step : DirectedFourTowerGap.Forward P) :
    P c → P (9*c-1) := by
  rcases DirectedFourForwardCover.cover (c/144) with one|two
  · exact DirectedFourAddressGates.up_of_certified inv step
      DirectedFourAddressGatesNine.certs_valid sp one
  have e := TriplingSparsePivotWallet.sparse_index sp
  unfold TriplingRankedPivotCore.B at e
  rw [e]
  exact DirectedFourTwoStepCert.up_of_mem inv step DirectedFourForwardCover.two_valid two

private theorem total (inv : Inv P) (sp : S c) (all : ∀ v, 0<v → Four P v) : Q P c := by
  refine ⟨up inv sp (fun v vp => (all v vp).mp),?_⟩
  intro high
  by_contra low
  have reverse : Inv (fun n => ¬P n) := fun n => not_congr (inv n)
  exact (up reverse sp (fun v vp => (not_congr (all v vp)).mp) low) high

private theorem transport {a b : ℕ} (inv : Inv P)
    (go : ∀ F : ℕ → Prop, Inv F →
      ((F (4*a-1) → F (64*a-1)) ↔ (F (4*b-1) → F (64*b-1))))
    (h : Four P b) : Four P a := by
  refine ⟨(go P inv).mpr h.mp,?_⟩
  intro hi
  by_contra no
  exact ((go (fun n => ¬P n) (fun n => not_congr (inv n))).mpr
    (not_congr h).mp no) hi

theorem minimum (inv : Inv P) (sp : S c) (bad : ¬Q P c) : ∃ u, Pivot P u := by
  classical
  have existsU : ∃ u, 0<u ∧ ¬Four P u := by
    by_contra no
    apply bad
    apply total inv sp
    intro v vp
    by_contra fail
    exact no ⟨v,vp,fail⟩
  let u := Nat.find existsU
  obtain ⟨pos,apart⟩ : 0<u ∧ ¬Four P u := Nat.find_spec existsU
  have prior : ∀ v, 0<v → v<u → Four P v := by
    intro v vp lt
    by_contra fail
    exact Nat.find_min existsU lt ⟨vp,fail⟩
  refine ⟨u,⟨⟨pos,?_,?_⟩,?_⟩,apart,prior⟩
  · rintro ⟨q,eq⟩
    have qp : 0<q := by omega
    apply apart
    rw [eq]
    exact transport inv (fun _ hp => ForwardThreeTransfer.three_iff hp q qp)
      (prior (2*q) (by omega) (by omega))
  · intro t eq
    exact apart (ForwardOnE.merge_iff inv u t eq)
  rintro ⟨a,n,odd,crest,eq⟩
  have positive : 0<2^a*n := Nat.mul_pos (by positivity) (by omega)
  apply apart
  rw [eq]
  exact transport inv (fun _ hp => ForwardFreeHalving.rule_iff_half hp odd crest)
    (prior (2^a*n) positive (by omega))

theorem value_at (inv : Inv P) {v} (p : 0<v) :
    (P (4*v-1) ↔ P (9*v-1)) ∧ (P (64*v-1) ↔ P (729*v-1)) := by
  have l := label_iterate inv 2 (2^2*v-1)
  have r := label_iterate inv 6 (2^6*v-1)
  rw [ForwardFreeHalving.iterate_pow_two 2 v p] at l
  rw [ForwardFreeHalving.iterate_pow_two 6 v p] at r
  exact ⟨l,r⟩

private theorem slope_odd (k n : ℕ) : shortcutSlope k n%2=1 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [shortcutSlope]
    have := ih (shortcutStep n)
    split <;> omega

/-- After the four common bits of an odd u the two parities differ. -/
theorem split (odd : u%2=1) :
    let a := shortcutStep^[4] (9*u-1)
    let d := shortcutStep^[4] (729*u-1)
    d=a+shortcutSlope 4 (9*u-1)*(45*u) ∧ d%2≠a%2 := by
  dsimp only
  have eq : 729*u-1=(9*u-1)+2^4*(45*u) := by omega
  rw [eq,shortcutIterate_add_pow]
  refine ⟨rfl,?_⟩
  have prod : (shortcutSlope 4 (9*u-1)*(45*u))%2=1 := by
    rw [Nat.mul_mod,slope_odd,show 45*u%2=1 by omega]
  omega

theorem Pivot.unlinked (p : Pivot P u) (inv : Inv P) {v} (vp : 0<v) (lt : v<u)
    (i j k l : ℕ) :
    let a := shortcutStep^[4+i] (9*u-1)
    let d := shortcutStep^[4+j] (729*u-1)
    let x := shortcutStep^[k] (9*v-1)
    let z := shortcutStep^[l] (729*v-1)
    ¬ (((P a ↔ P x) ∧ (P d ↔ P z)) ∨ ((P a ↔ P z) ∧ (P d ↔ P x))) := by
  obtain ⟨al,dl⟩ := value_at inv p.residual.1.1
  obtain ⟨xl,zl⟩ := value_at inv vp
  have A := al.trans (label_iterate inv (4+i) _)
  have D := dl.trans (label_iterate inv (4+j) _)
  have X := xl.trans (label_iterate inv k _)
  have Z := zl.trans (label_iterate inv l _)
  have same := X.symm.trans ((p.prior v vp lt).trans Z)
  dsimp only
  intro witness
  rcases witness with straight|crossed
  · exact p.apart (A.trans (straight.1.trans (same.trans (straight.2.symm.trans D.symm))))
  exact p.apart (A.trans (crossed.1.trans (same.symm.trans (crossed.2.symm.trans D.symm))))

#print axioms minimum
#print axioms split
#print axioms Pivot.unlinked
end CollatzConjecture.Row314SparseForward
