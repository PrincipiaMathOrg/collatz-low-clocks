import Collatz.Community.Ledger.Row314SparseIntersection
import Collatz.Community.Ledger.SparseLinearPurchase
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.Row314SparseTransport
open TriplingOneFamilySparseRequests (drops sparse_of_request rank_at_sparse RequestRay source parent)
open TriplingMersenneSupport (paperRequests S)
open OneFamilyRetainedSource (live)
open OneFamilyChainEndToEnd (label_iterate V)
open Row314CriticalTransfer (Inv Valid)
open SparseReversePaid (Paid)
open Row314ReverseTernary (PairSmall)
open SparseReverseClock (Mixed)
open ThreeLowPairRank (Q)

set_option maxHeartbeats 14000000
set_option maxRecDepth 60000

def Safe (n x f : ℕ) : Prop :=
  ∀ i, i ≤ f → 0 < shortcutStep^[i] x → n ≤ shortcutStep^[i] x

theorem safe (n x f : ℕ) : drops n f x=false ↔ Safe n x f := by
  induction f generalizing x with
  | zero =>
    constructor
    · intro h i le
      have z : i=0 := by omega
      subst i
      simp only [drops,decide_eq_false_iff_not] at h
      change 0<x → n ≤ x
      omega
    intro h
    have b : 0<x → n ≤ x := h 0 le_rfl
    simp only [drops,decide_eq_false_iff_not]
    omega
  | succ f ih =>
    simp only [drops,Bool.or_eq_false_iff,decide_eq_false_iff_not,ih]
    constructor
    · rintro ⟨h,t⟩ (_|i) le
      · change 0<x → n ≤ x
        omega
      rw [Function.iterate_succ_apply]
      exact t i (by omega)
    intro h
    have b : 0<x → n ≤ x := h 0 (by omega)
    refine ⟨by omega,?_⟩
    intro i le
    rw [←Function.iterate_succ_apply]
    exact h _ (by omega)

structure Relay (n y : ℕ) : Prop where
  small : y ≤ n
  reach : ∃ i j : ℕ, j ≤ i ∧ Safe y y i ∧ shortcutStep^[i] y=shortcutStep^[j] n

variable {n y b c : ℕ} {P : ℕ → Prop}

theorem Relay.preserve (r : Relay n y) (h : live n) : live y := by
  obtain ⟨i,j,ji,before,eq⟩ := r.reach
  have horizon : Nat.size y  ≤  Nat.size n :=
    Nat.size_le.mpr (r.small.trans_lt (Nat.size_le.mp le_rfl))
  have original := (safe n n _).mp h
  apply (safe y y _).mpr
  intro a le
  by_cases lt : a ≤ i
  · exact before a lt
  have link : shortcutStep^[a] y=shortcutStep^[a-i+j] n := by
    calc shortcutStep^[a] y = shortcutStep^[(a-i)+i] y :=
           congrArg (fun k : ℕ => shortcutStep^[k] y) (by omega)
         _ = shortcutStep^[a-i+j] n := by
           rw [Function.iterate_add_apply,eq,Function.iterate_add_apply]
  rw [link]
  exact fun pos => r.small.trans (original _ (by omega) pos)

private def q0 : RequestRay := ⟨615,576,154,144⟩

theorem support (k : ℕ) (life : live (4*(154+144*k)-1)) : S (154+144*k) := by
  have mem : q0∈paperRequests := by
    apply List.mem_append_left
    decide +kernel
  change S (parent q0 k)
  refine sparse_of_request (t:=k) mem (by decide) ?_ ?_
  · change (154+144*k)%144=10
    omega
  have eq : source q0 k=4*(154+144*k)-1 := by
    change 615+576*k=4*(154+144*k)-1
    omega
  rw [eq]
  exact life

def Meet (x y : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] x=shortcutStep^[j] y

theorem Meet.labels {x : ℕ} (a : Meet x y) (inv : Inv P) : P x ↔ P y := by
  obtain ⟨i,j,hit⟩ := a
  have l := label_iterate inv i x
  rw [hit] at l
  exact l.trans (label_iterate inv j y).symm

structure Transfer (b c : ℕ) : Prop where
  less : c<b
  valid : Valid b
  supported : S b → S c
  left : Meet b c
  right : Meet (9*b-1) (9*c-1)

theorem Transfer.price (a : Transfer b c) (s : S b) :
    S c ∧ V c<V b := by
  have t := a.supported s
  have f : V b=b := rank_at_sparse s
  have g : V c=c := rank_at_sparse t
  exact ⟨t,by rw [f,g]; exact a.less⟩

theorem Transfer.paid (a : Transfer b c) : Paid b := by
  intro P inv below
  by_contra bad
  have s := (Row314SparseIntersection.on_sparse ⟨a.valid,P,inv,below,bad⟩).1
  obtain ⟨t,cost⟩ := a.price s
  have pr := TriplingOneFamilySparseRequests.sparse_profile t
  exact bad ((a.left.labels inv).trans
    ((below c (by omega) (by omega) cost).trans (a.right.labels inv).symm))

/-- All six earlier cuts at the original sparse price. -/
def Old (b : ℕ) : Prop :=
  0<b ∧ S b ∧ ¬PairSmall 196609 b ∧ ¬Mixed b ∧
    ¬SparseGate881Blocks.Lane b ∧ ¬SparseMixedPurchase.Lane b ∧
    ¬SparseBalancedPurchase.Lane b ∧ ¬SparseLinearPurchase.Lane b

def Remaining : Prop := ∀ b, Old b → (∀ c, ¬Transfer b c) → Paid b

theorem collatz_iff : (∀ n, 0<n → ReachesOne n) ↔ Remaining := by
  refine SparseLinearPurchase.collatz_iff.trans ⟨?_,?_⟩
  · rintro solve b ⟨p,s,a,d,e,f,g,h⟩ _
    exact solve b p s a d e f g h
  intro solve b p s a d e f g h
  by_cases hit : ∃ c, Transfer b c
  · obtain ⟨c,v⟩ := hit
    exact v.paid
  exact solve b ⟨p,s,a,d,e,f,g,h⟩ (fun c u => hit ⟨c,u⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining :=
  (show (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n, 0<n → ReachesOne n from
    ⟨fun x => collatz_of_open_steps x.1 x.2,open_steps_of_collatz⟩).trans collatz_iff

#print axioms safe
#print axioms Relay.preserve
#print axioms support
#print axioms Transfer.price
#print axioms Transfer.paid
#print axioms collatz_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314SparseTransport
