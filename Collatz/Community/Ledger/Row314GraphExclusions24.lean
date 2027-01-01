import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314CompFiveData
import Collatz.Community.Ledger.Row314CostedPointed

namespace CollatzConjecture.Row314GraphExclusions24

open Row314EnvelopeFootprintBatch (Node Header)
open Row314CheckedSegments (Segment ofList append)
open Row314GraphModularAvoid (Ray In Safe Checks append_checks node edge pull disjoint)
open Row314CostedPointed (K)
open Row314CompFiveData (header)
open ThreeHeightSixGateCertificates (Form)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- The 24 target rays: Q(u) itself and the 23 retained helpers. -/
def rays : List (ℕ × ℕ) :=
  (3182690386, 5159780352) ::
    (List.range 23).map (fun l => ((K * 2^30) * 3182690386 + 18 + 576 * l, (K * 2^30) * 5159780352))

/-- The empty bad list at every index. -/
def badEmpty : ℕ → List Ray := fun _ => []

/-- All l < n residue tests for one shared modulus g, descending. -/
def allmod (g a0 A : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => decide (A % g ≠ (a0 + 576 * n) % g) && allmod g a0 A n

theorem allmod_sound {g a0 A n : ℕ} (h : allmod g a0 A n = true) {l : ℕ} (hl : l < n) :
    A % g ≠ (a0 + 576 * l) % g := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    simp only [allmod] at h
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
    by_cases hl2 : l = n
    · subst hl2; exact of_decide_eq_true hhead
    · exact ih htail (by omega)

/-- One primitive edge form passes all 24 ray tests. The 23 helper rays
share slope (K*2^30)*5159780352, hence one gcd for all of them. -/
def primOk (fr : Form) : Bool :=
  decide (fr.constant % Nat.gcd 5159780352 fr.slope ≠
      3182690386 % Nat.gcd 5159780352 fr.slope) &&
    allmod (Nat.gcd ((K * 2^30) * 5159780352) fr.slope)
      ((K * 2^30) * 3182690386 + 18) fr.constant 23

theorem primOk_sound {fr : Form} (h : primOk fr = true) {t : Ray} (ht : t ∈ rays) :
    disjoint fr.constant fr.slope t = true := by
  obtain ⟨h0, hall⟩ := Bool.and_eq_true_iff.mp h
  simp only [rays, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | ⟨l, hl, rfl⟩
  · simp only [disjoint, decide_eq_true_eq]
    exact of_decide_eq_true h0
  · simp only [disjoint, decide_eq_true_eq]
    exact allmod_sound hall hl

/-- Every primitive edge of the node passes all 24 tests. -/
def node24 (n : Node) : Bool :=
  n.edges.all (fun e => match e.prior with
    | none => primOk e.gate.form
    | some _ => true)

def list24 (ns : List Node) : Bool := ns.all node24

/-- A segment whose nodes pass every ray check. -/
def Scanned24 {h : Header} {a b : ℕ} (s : Segment h a b) : Prop :=
  ∀ t ∈ rays, Checks s t badEmpty

theorem packet24 {a : ℕ} {ns : List Node}
    (valid : Row314EnvelopeFootprintBatch.check header a ns = true)
    (ok : list24 ns = true) : Scanned24 (ofList valid) := by
  intro t ht k n h
  have hns : ns[k]? = some n := h
  have h1 : node24 n = true := List.all_eq_true.mp ok n (List.mem_of_getElem? hns)
  apply List.all_eq_true.mpr
  intro e he
  cases hprior : e.prior with
  | none =>
    have heok : primOk e.gate.form = true := by
      simpa [hprior] using List.all_eq_true.mp h1 e he
    simp only [edge, hprior, badEmpty, pull, List.any_nil, Bool.and_false, Bool.or_false]
    exact primOk_sound heok ht
  | some kk =>
    simp [edge, hprior, badEmpty]

theorem merge24 {h : Header} {a b c : ℕ} {xs : Segment h a b} {ys : Segment h (a + b) c}
    (l : Scanned24 xs) (r : Scanned24 ys) : Scanned24 (append xs ys) :=
  fun t ht => append_checks (l t ht) (r t ht)

theorem part024 : Scanned24 Row314CompFiveGraph.part0 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid0 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid1 (by decide +kernel)) (packet24 Row314CompFiveData.valid2 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid3 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid4 (by decide +kernel)) (packet24 Row314CompFiveData.valid5 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid6 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid7 (by decide +kernel)) (packet24 Row314CompFiveData.valid8 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid9 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid10 (by decide +kernel)) (packet24 Row314CompFiveData.valid11 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid12 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid13 (by decide +kernel)) (packet24 Row314CompFiveData.valid14 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid15 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid16 (by decide +kernel)) (packet24 Row314CompFiveData.valid17 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid18 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid19 (by decide +kernel)) (packet24 Row314CompFiveData.valid20 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid21 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid22 (by decide +kernel)) (packet24 Row314CompFiveData.valid23 (by decide +kernel)))))))

theorem part124 : Scanned24 Row314CompFiveGraph.part1 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid24 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid25 (by decide +kernel)) (packet24 Row314CompFiveData.valid26 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid27 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid28 (by decide +kernel)) (packet24 Row314CompFiveData.valid29 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid30 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid31 (by decide +kernel)) (packet24 Row314CompFiveData.valid32 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid33 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid34 (by decide +kernel)) (packet24 Row314CompFiveData.valid35 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid36 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid37 (by decide +kernel)) (packet24 Row314CompFiveData.valid38 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid39 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid40 (by decide +kernel)) (packet24 Row314CompFiveData.valid41 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid42 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid43 (by decide +kernel)) (packet24 Row314CompFiveData.valid44 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid45 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid46 (by decide +kernel)) (packet24 Row314CompFiveData.valid47 (by decide +kernel)))))))

theorem part224 : Scanned24 Row314CompFiveGraph.part2 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid48 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid49 (by decide +kernel)) (packet24 Row314CompFiveData.valid50 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid51 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid52 (by decide +kernel)) (packet24 Row314CompFiveData.valid53 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid54 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid55 (by decide +kernel)) (packet24 Row314CompFiveData.valid56 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid57 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid58 (by decide +kernel)) (packet24 Row314CompFiveData.valid59 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid60 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid61 (by decide +kernel)) (packet24 Row314CompFiveData.valid62 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid63 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid64 (by decide +kernel)) (packet24 Row314CompFiveData.valid65 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid66 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid67 (by decide +kernel)) (packet24 Row314CompFiveData.valid68 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid69 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid70 (by decide +kernel)) (packet24 Row314CompFiveData.valid71 (by decide +kernel)))))))

theorem part324 : Scanned24 Row314CompFiveGraph.part3 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid72 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid73 (by decide +kernel)) (packet24 Row314CompFiveData.valid74 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid75 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid76 (by decide +kernel)) (packet24 Row314CompFiveData.valid77 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid78 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid79 (by decide +kernel)) (packet24 Row314CompFiveData.valid80 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid81 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid82 (by decide +kernel)) (packet24 Row314CompFiveData.valid83 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid84 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid85 (by decide +kernel)) (packet24 Row314CompFiveData.valid86 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid87 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid88 (by decide +kernel)) (packet24 Row314CompFiveData.valid89 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid90 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid91 (by decide +kernel)) (packet24 Row314CompFiveData.valid92 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid93 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid94 (by decide +kernel)) (packet24 Row314CompFiveData.valid95 (by decide +kernel)))))))

theorem part424 : Scanned24 Row314CompFiveGraph.part4 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid96 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid97 (by decide +kernel)) (packet24 Row314CompFiveData.valid98 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid99 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid100 (by decide +kernel)) (packet24 Row314CompFiveData.valid101 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid102 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid103 (by decide +kernel)) (packet24 Row314CompFiveData.valid104 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid105 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid106 (by decide +kernel)) (packet24 Row314CompFiveData.valid107 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid108 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid109 (by decide +kernel)) (packet24 Row314CompFiveData.valid110 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid111 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid112 (by decide +kernel)) (packet24 Row314CompFiveData.valid113 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid114 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid115 (by decide +kernel)) (packet24 Row314CompFiveData.valid116 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid117 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid118 (by decide +kernel)) (packet24 Row314CompFiveData.valid119 (by decide +kernel)))))))

theorem part524 : Scanned24 Row314CompFiveGraph.part5 := (merge24 (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid120 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid121 (by decide +kernel)) (packet24 Row314CompFiveData.valid122 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid123 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid124 (by decide +kernel)) (packet24 Row314CompFiveData.valid125 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid126 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid127 (by decide +kernel)) (packet24 Row314CompFiveData.valid128 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid129 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid130 (by decide +kernel)) (packet24 Row314CompFiveData.valid131 (by decide +kernel)))))) (merge24 (merge24 (merge24 (packet24 Row314CompFiveData.valid132 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid133 (by decide +kernel)) (packet24 Row314CompFiveData.valid134 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid135 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid136 (by decide +kernel)) (packet24 Row314CompFiveData.valid137 (by decide +kernel))))) (merge24 (merge24 (packet24 Row314CompFiveData.valid138 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid139 (by decide +kernel)) (packet24 Row314CompFiveData.valid140 (by decide +kernel)))) (merge24 (packet24 Row314CompFiveData.valid141 (by decide +kernel)) (merge24 (packet24 Row314CompFiveData.valid142 (by decide +kernel)) (packet24 Row314CompFiveData.valid143 (by decide +kernel)))))))

end CollatzConjecture.Row314GraphExclusions24
