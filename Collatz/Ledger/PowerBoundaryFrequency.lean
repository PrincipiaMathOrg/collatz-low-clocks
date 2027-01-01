import Collatz.Ledger.PowerBoundaryLinks
import Collatz.Ledger.PowerBoundaryBlockTable
import Collatz.Ledger.PowerBoundaryMiddleTable
import Collatz.Ledger.PowerBoundaryHighTable

/-!
# Propagating a count of adjacent changes to the one-way 729 test

Only an isolated set of initial comparisons is omitted. The four-edge
induction controls those as well. Every other disagreement is assigned
a positive index with a directed failure. Each target index has an
explicit bounded list of possible sources.
-/
namespace CollatzConjecture.PowerBoundaryFrequency
open PowerBoundaryLinks (Link Loss shift)
open PowerPairTransfer (Inv)
open PowerBoundaryPaths (root lost)
open PowerPairMultiplicity (readers)
open PowerBoundaryBlockTable
open PowerBoundaryMiddleTable
open PowerBoundaryHighTable
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxHeartbeats 250000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {n : ℕ}

def Change (P : ℕ → Prop) (i : ℕ) :=
  ¬Exempt i ∧ ¬(P (4+3*i) ↔ P (7+3*i))

abbrev K : ℕ := 146543180519923200
abbrev price (i : ℕ) := 2^135*(4+3*i)

theorem base (inv : Inv P) :
    Link (Change P) (Loss 27 P) (fun i => 2^30*(4+3*i)) 71802 := by
  let l (u : ℕ) := readers ⟨0,1⟩ u Left.table
  let r (u : ℕ) := readers ⟨0,1⟩ u Right.table
  refine ⟨fun u => l u ++ r u,fun u => ?_,?_⟩
  · unfold l r
    rw [List.length_append,PowerPairMultiplicity.count,PowerPairMultiplicity.count,
      Left.volume,Right.volume]
  rintro i ⟨keep,bad⟩
  by_cases w : P (4+3*i) → P (7+3*i)
  · have fail : lost Right.plan.source P i := fun h => bad ⟨w,h⟩
    obtain ⟨u,a,b,c,d⟩:=root (S:=Right.plan) (by decide) (by decide) inv Right.checked keep fail
    refine ⟨u,List.mem_append.mpr (.inr a),b,?_,b,d⟩
    change u<2^30*4+2^30*3*i at c
    change u < 2^30*(4+3*i)
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact c
  have fail : lost Left.plan.source P i := w
  obtain ⟨u,a,b,c,d⟩:=root (S:=Left.plan) (by decide) (by decide) inv Left.checked keep fail
  refine ⟨u,List.mem_append.mpr (.inl a),b,?_,b,d⟩
  change u<2^30*4+2^30*3*i at c
  change u < 2^30*(4+3*i)
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact c

theorem upper (inv : Inv P) :
    Link (Loss 27 P) (Loss 729 P)
      (fun i => (2^32*244)*((2^29*82)*(2^24*28*i))) (98800*(12024*1718)) := by
  have a:=shift (m:=27) (a:=81) (e:=24) inv (by decide) (by decide) Four.checked Four.volume
  have b:=shift (m:=81) (a:=243) (e:=29) inv (by decide) (by decide) Five.checked Five.volume
  have c:=shift (m:=243) (a:=729) (e:=32) inv (by decide) (by decide) Six.checked Six.volume
  exact PowerBoundaryLinks.join (PowerBoundaryLinks.join a b) c

theorem prices (inv : Inv P) : Link (Change P) (Loss 729 P) price K := by
  have b:=upper inv
  let fee := (2^32*244:ℕ)*((2^29*82)*(2^24*28))
  have c : Link (Loss 27 P) (Loss 729 P) (fun i => fee*i) (98800*(12024*1718)) := by
    apply PowerBoundaryLinks.weaken b
    intro i
    unfold fee
    exact le_of_eq (by ring)
  apply PowerBoundaryLinks.weaken (PowerBoundaryLinks.join (base inv) c)
  intro i
  change fee*(2^30*(4+3*i))≤2^135*(4+3*i)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold fee;decide +kernel)

theorem count (inv : Inv P) (u v : Finset ℕ)
    (a : ∀ i∈u, Change P i)
    (b : ∀ i∈u, ∀ d, 0<d → d<price i → Loss 729 P d → d∈v) :
    u.card ≤ v.card*K := PowerBoundaryLinks.count (prices inv) u v a b

theorem exact_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ u, 0 < u → ReachesOne (1+729*u) → ReachesOne (2+729*u) := by
  constructor
  · intro ok u _ _
    exact collatz_of_open_steps ok.1 ok.2 _ (by omega)
  intro h
  apply (PowerBoundaryQuartet.open_steps_iff PowerBoundaryBlockTable.isolated).mpr
  intro i keep
  by_contra bad
  obtain ⟨_,_,s⟩:=prices invariant
  obtain ⟨d,_,p,_,_,z⟩:=s i ⟨keep,bad⟩
  exact z (h d p)

#print axioms base
#print axioms upper
#print axioms prices
#print axioms count
#print axioms exact_iff
end CollatzConjecture.PowerBoundaryFrequency
