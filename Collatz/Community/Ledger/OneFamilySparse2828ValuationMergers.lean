import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse2828ValuationMergers
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private coeff contact from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Entry where
  valuation : ℕ
  unit : ℕ
  bits : ℕ
  residue : ℕ
  clock : ℕ

def modulus (g : Entry) := 2^(g.valuation+g.bits)
def base (g : Entry) := 378082666+339738624*g.residue
def period (g : Entry) := 339738624*modulus g

def good (g : Entry) : Bool := decide (
  0 < g.bits ∧ g.unit < 2^g.bits ∧ g.unit%2 = 1 ∧ g.residue < modulus g ∧
  (15968411+14348907*g.residue) % modulus g = 2^g.valuation*g.unit ∧
  2^g.clock ∣ period g ∧ 2^g.clock ∣ 9*period g ∧
  coeff (base g) (period g) g.clock = coeff (9*base g-1) (9*period g) g.clock)

theorem merged (g : Entry) (verified : good g = true) (k : ℕ) :
    shortcutStep^[g.clock] (base g+period g*k) =
      shortcutStep^[g.clock] (9*(base g+period g*k)-1) := by
  obtain ⟨_,_,_,_,_,ld,ud,same⟩ := of_decide_eq_true verified
  have ub : 9*(base g+period g*k)-1 = (9*base g-1)+(9*period g)*k := by
    have pos : 0 < base g := by unfold base; omega
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [ub]
  exact contact ld ud same k

def entries : List Entry := [
  ⟨0,14037,15,15662,37⟩,
  ⟨1,845,13,12221,36⟩,
  ⟨2,3465,13,1243,37⟩,
  ⟨3,423,12,5911,37⟩,
  ⟨4,881,10,15007,36⟩,
  ⟨5,667,12,911,39⟩,
  ⟨6,153,10,62511,38⟩,
  ⟨7,1851,12,371183,41⟩,
  ⟨8,2029,12,620655,42⟩,
  ⟨9,11505,14,7247727,45⟩,
  ⟨10,13945,15,12787055,47⟩,
  ⟨11,6307,15,31045999,48⟩,
  ⟨12,235,10,819567,44⟩,
  ⟨13,587,12,21533039,47⟩,
  ⟨14,4765,13,10105199,49⟩,
  ⟨15,471,10,16183663,47⟩,
  ⟨16,1709,11,26964335,49⟩,
  ⟨17,1211,13,641102191,52⟩,
  ⟨18,377,12,50360687,52⟩,
  ⟨19,321,9,7106927,50⟩,
  ⟨20,713,10,436498799,52⟩,
  ⟨21,771,10,1232367983,53⟩,
  ⟨22,247,8,966029679,52⟩,
  ⟨23,1055,11,14475882863,56⟩,
  ⟨24,201,9,3948179823,55⟩,
  ⟨25,151,8,5810450799,55⟩,
  ⟨26,107,7,1414820207,55⟩,
  ⟨27,3,4,408187247,53⟩,
  ⟨28,125,8,59061334383,58⟩,
  ⟨29,2517,12,181199466863,63⟩,
  ⟨30,439,13,8570881208687,65⟩,
  ⟨31,793,11,2576180605295,64⟩,
  ⟨32,847,10,1371442278767,64⟩,
  ⟨33,973,11,3162443641199,66⟩,
  ⟨34,375,13,2363579724143,69⟩,
  ⟨35,811,13,267844098224495,70⟩,
  ⟨36,1701,11,92918670193007,69⟩]

theorem all_checks : entries.all good = true := by decide +kernel

theorem valuations : entries.map Entry.valuation = List.range 37 := by decide +kernel

theorem original (g : Entry) (mem : g ∈ entries) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (378082666+339738624*(g.residue+modulus g*k)) := by
  have goodg := (List.all_eq_true.mp all_checks) g mem
  have shape : 378082666+339738624*(g.residue+modulus g*k) = base g+period g*k := by
    unfold base period
    ring
  rw [shape]
  have lo := label_iterate inv g.clock (base g+period g*k)
  have hi := label_iterate inv g.clock (9*(base g+period g*k)-1)
  rw [merged g goodg k] at lo
  exact lo.trans hi.symm

theorem selected_original (g : Entry) (mem : g ∈ entries) (b : ℕ)
    (hit : HeightOneSparseJacobiOriginal.Accepts b (base g) (period g))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P b := by
  have size : period g = 2^(22+(g.valuation+g.bits))*3^4 := by
    unfold period modulus
    rw [pow_add 2 22]
    ring
  rw [size] at hit
  obtain ⟨k,h⟩ := (HeightOneSparseJacobiOriginal.actual_membership b (base g) _ _).mp hit
  rw [←size] at h
  rw [h]
  have raw := original g mem k inv
  have eqn : 378082666+339738624*(g.residue+modulus g*k) = base g+period g*k := by
    unfold base period
    ring
  rwa [eqn] at raw

#print axioms all_checks
#print axioms valuations
#print axioms original
#print axioms selected_original
end CollatzConjecture.OneFamilySparse2828ValuationMergers
