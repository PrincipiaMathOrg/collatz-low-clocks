import Collatz.Community.Ledger.OneFamilySparseIndexedCore
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyReduction

/-! Table-agnostic interface for the concrete paper source rule.

`TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests` is reduced to ONE
concrete residue-tree statement, `PaperRow P 0 1` for every `Laws P`, and that
in turn to the six subtrees of the accepted one-family residue tree
(the same top splits as `OneFamilyReduction.root_row`):
(0,2) at address 49062, (1,4) at 81758, (3,24) at 89992, (15,24) at 138258,
(7,12) at 178724, (11,12) at 16365.

`PaperRow P r h` asks, at every source `n = 4(r+hj)+3`, for a positive smaller
companion, assuming the comparison `TriplingOneFamilySparseRequests.Q P` ONLY at the parents of canonical
`TriplingMersenneSupport.paperRequests` rays whose physical source equals `n`. Any request table whose
entries are (transports of) canonical paper requests (`InPaper`) yields
`PaperRow` from the landed source-aware checker `OneFamilySparseIndexedTree.AtRow`,
so different subtrees may be certified with different (faster) tables.
`paperTable` is such a table, decoded with the canonical private Huffman
decoder of TriplingMersenneSupport (no copied data).

Only the one-leaf subtree (11,12) is evaluated here (`walk_11_12`, no
comparison). The five other subtree statements stay hypotheses of the
consumers below; RayBounds is the landed
`OneFamilyPaperRequestBounds.paper_ray_bounds`. -/

namespace CollatzConjecture.OneFamilyPaperSourceAdapter
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

abbrev CReq := OneFamilySparseIndexedChecker.Request

def toReq (r : TriplingOneFamilySparseRequests.RequestRay) : CReq :=
  ⟨r.sourceBase, r.sourceStride, r.parentBase, r.parentStride⟩

/-- Every entry of the table is the transport of a canonical paper request. -/
def InPaper (R : OneFamilySparseIndexedChecker.RequestTable) : Prop :=
  ∀ i q, R i = some q → ∃ r ∈ TriplingMersenneSupport.paperRequests, toReq r = q

/-- Comparisons at the canonical requests of source `n` give the checker's
`Calls` for any paper-closed table. -/
theorem calls_of_paper {R : OneFamilySparseIndexedChecker.RequestTable} (hR : InPaper R)
    {P : ℕ → Prop} {n : ℕ}
    (hyp : ∀ r ∈ TriplingMersenneSupport.paperRequests, ∀ t, TriplingOneFamilySparseRequests.source r t = n → TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent r t)) :
    OneFamilySparseIndexedChecker.Calls P R n := by
  intro i q hq t hs
  obtain ⟨r, mem, rfl⟩ := hR i q hq
  exact hyp r mem t hs

/-! ## The canonical decoded table -/

def decodeChunk (c : ℕ × ℕ × String) : List CReq :=
  (readRows c.1 c.2.1 (unpack c.2.2)).map toReq

/-- Index `i` is the `i`-th canonical paper request: two literal requests,
then blocks of 64 decoded from `TriplingMersenneSupport.chunks`. -/
def paperTable : OneFamilySparseIndexedChecker.RequestTable := fun i =>
  if i < 2 then (TriplingMersenneSupport.initialRequests.map toReq)[i]?
  else
    match TriplingMersenneSupport.chunks[(i - 2) / 64]? with
    | none => none
    | some c => (decodeChunk c)[(i - 2) % 64]?

/-- Structural membership: no Huffman block is evaluated. -/
theorem paperTable_inPaper : InPaper paperTable := by
  intro i q lookup
  change ∃ r ∈ TriplingMersenneSupport.initialRequests ++
    TriplingMersenneSupport.chunks.flatMap (fun c => readRows c.1 c.2.1 (unpack c.2.2)), toReq r = q
  by_cases h : i < 2
  · have hq : (TriplingMersenneSupport.initialRequests.map toReq)[i]? = some q := by
      simpa only [paperTable, if_pos h] using lookup
    obtain ⟨r, mem, e⟩ := List.mem_map.mp (List.mem_of_getElem? hq)
    exact ⟨r, List.mem_append_left _ mem, e⟩
  · cases hc : TriplingMersenneSupport.chunks[(i - 2) / 64]? with
    | none =>
      simp only [paperTable, if_neg h, hc] at lookup
      cases lookup
    | some c =>
      have hq : (decodeChunk c)[(i - 2) % 64]? = some q := by
        simpa only [paperTable, if_neg h, hc] using lookup
      obtain ⟨r, mem, e⟩ := List.mem_map.mp (List.mem_of_getElem? hq)
      exact ⟨r, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, mem⟩), e⟩

/-! ## Rows against the canonical request list -/

/-- Row `(r,h)`: every source `4(r+hj)+3` has a smaller positive companion,
from the comparisons at its own canonical requests only. -/
def PaperRow (P : ℕ → Prop) (r h : ℕ) : Prop :=
  ∀ j, (∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t, TriplingOneFamilySparseRequests.source q t = 4*(r+h*j)+3 → TriplingOneFamilySparseRequests.Q P (TriplingOneFamilySparseRequests.parent q t)) →
    OneFamilyReduction.Smaller P (4*(r+h*j)+3)

theorem paperRow_of_atRow {R : OneFamilySparseIndexedChecker.RequestTable} (hR : InPaper R)
    {P : ℕ → Prop} {r h : ℕ} (a : OneFamilySparseIndexedTree.AtRow P R r h) :
    PaperRow P r h :=
  fun j hyp => a j (calls_of_paper hR hyp)

theorem paperRow_two {P : ℕ → Prop} {r h : ℕ}
    (a : PaperRow P r (2*h)) (b : PaperRow P (r+h) (2*h)) : PaperRow P r h := by
  intro j
  obtain ⟨i,hi|hi⟩ : ∃ i, j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
  · have result := a i
    rwa [show r+2*h*i=r+h*j by rw [hi]; ring] at result
  · have result := b i
    rwa [show r+h+2*h*i=r+h*j by rw [hi]; ring] at result

theorem paperRow_three {P : ℕ → Prop} {r h : ℕ}
    (a : PaperRow P r (3*h)) (b : PaperRow P (r+h) (3*h))
    (c : PaperRow P (r+2*h) (3*h)) : PaperRow P r h := by
  intro j
  obtain ⟨i,hi|hi|hi⟩ : ∃ i, j=3*i ∨ j=3*i+1 ∨ j=3*i+2 := ⟨j/3,by omega⟩
  · have result := a i
    rwa [show r+3*h*i=r+h*j by rw [hi]; ring] at result
  · have result := b i
    rwa [show r+h+3*h*i=r+h*j by rw [hi]; ring] at result
  · have result := c i
    rwa [show r+2*h+3*h*i=r+h*j by rw [hi]; ring] at result

/-- The top of the accepted residue tree (`OneFamilyReduction.root_row`):
six subtrees give the root row. -/
theorem paperRoot_of_six {P : ℕ → Prop}
    (a : PaperRow P 0 2) (b : PaperRow P 1 4) (c : PaperRow P 3 24)
    (d : PaperRow P 15 24) (e : PaperRow P 7 12) (f : PaperRow P 11 12) :
    PaperRow P 0 1 :=
  paperRow_two (r := 0) (h := 1) a
    (paperRow_two (r := 1) (h := 2) b
      (paperRow_three (r := 3) (h := 4)
        (paperRow_two (r := 3) (h := 12) c d) e f))

/-- The one-leaf subtree (11,12) at tree address 16365, certified by the landed
source-aware checker on `paperTable`. Its word is the single letter I
(95+48t -> 63+32t), with no comparison; cofactor 0 is n = 47 (ordinary descent). -/
theorem walk_11_12 : OneFamilySparseTreeWalk.walk
    (OneFamilySparseIndexedTree.leaf OneFamilyReduction.grammar paperTable
      OneFamilyReduction.wordStream)
    OneFamilyReduction.treeStream 64 (1+4*16365) 11 12 0 = some (0, 0) := by
  decide +kernel

theorem paperRow_11_12 {P : ℕ → Prop} (L : OneFamilyReduction.Laws P) : PaperRow P 11 12 :=
  paperRow_of_atRow paperTable_inPaper (OneFamilySparseIndexedTree.checked_row L walk_11_12)

/-- The remaining concrete input: five subtrees of the accepted residue tree. -/
theorem paperRoot_of_five {P : ℕ → Prop} (L : OneFamilyReduction.Laws P)
    (a : PaperRow P 0 2) (b : PaperRow P 1 4) (c : PaperRow P 3 24)
    (d : PaperRow P 15 24) (e : PaperRow P 7 12) : PaperRow P 0 1 :=
  paperRoot_of_six a b c d e (paperRow_11_12 L)

/-- The root row gives the canonical SourceRule. Even `n` halve; `n = 4k+1`
drops to `3k+1` in three shortcut steps; `n = 4k+3` uses the root row. The
cofactor-0 treatment lives inside the row statements, not here. -/
theorem sourceRule_of_paperRoot
    (root : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 1) :
    TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests := by
  intro P hp n hn hyp
  have L := OneFamilyReduction.laws_of_invariant hp
  by_cases even : n%2=0
  · have coordinate : n=2*(n/2) := by omega
    refine ⟨n/2,by omega,by omega,?_⟩
    calc
      P n ↔ P (2*(n/2)) := by rw [←coordinate]
      _ ↔ P (n/2) := L.even _
  · have residue : n=4*(n/4)+1 ∨ n=4*(n/4)+3 := by omega
    rcases residue with first|third
    · have odd_coordinate : n=2*(2*(n/4))+1 := by omega
      have out_coordinate : 3*(2*(n/4))+2=2*(3*(n/4)+1) := by ring
      refine ⟨3*(n/4)+1,by omega,by omega,?_⟩
      calc
        P n ↔ P (2*(2*(n/4))+1) := by rw [←odd_coordinate]
        _ ↔ P (3*(2*(n/4))+2) := L.odd _
        _ ↔ P (2*(3*(n/4)+1)) := by rw [out_coordinate]
        _ ↔ P (3*(n/4)+1) := L.even _
    · have row := root P L (n/4)
      rw [show 4*(0+1*(n/4))+3=n by omega] at row
      exact row hyp

/-- Any paper-closed table certified by the landed source-aware checker. -/
theorem sourceRule_of_tableRoot {R : OneFamilySparseIndexedChecker.RequestTable}
    (hR : InPaper R)
    (root : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P →
      OneFamilySparseIndexedTree.AtRow P R 0 1) :
    TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests :=
  sourceRule_of_paperRoot (fun P L => paperRow_of_atRow hR (root P L))

/-- SourceRule paperRequests from the five remaining concrete subtrees. -/
theorem sourceRule_of_five
    (a : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 2)
    (b : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 1 4)
    (c : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 3 24)
    (d : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 15 24)
    (e : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 7 12) :
    TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests :=
  sourceRule_of_paperRoot (fun P L =>
    paperRoot_of_five L (a P L) (b P L) (c P L) (d P L) (e P L))

/-! ## Consumers, with the concrete root as the only open input -/

/-- Global label constancy from the comparisons on the paper's sparse set
`TriplingMersenneSupport.S c := sparse Nat.size TriplingMersenneSupport.paperRequests c = true`. -/
theorem constant_of_paper_root
    (root : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, 0 < c → TriplingMersenneSupport.S c → TriplingOneFamilySparseRequests.Q P c) (n : ℕ) (pn : 0 < n) : P n ↔ P 1 :=
  TriplingOneFamilySparseRequests.constant_of_sparse (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) (K := 196609)
    (sourceRule_of_paperRoot root) OneFamilyPaperRequestBounds.paper_ray_bounds hp
    (fun c pc hc => gates c pc hc) n pn

/-- The Collatz form. -/
theorem reachesOne_of_paper_root
    (root : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 1)
    (gates : ∀ c, 0 < c → TriplingMersenneSupport.S c → (ReachesOne c ↔ ReachesOne (9*c-1)))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact (constant_of_paper_root root hp gates n pos).mpr
    ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The rank form: the callback on S at rank V(c) = c on S, 9*196609*c off S. -/
theorem agreement_of_paper_root
    (root : ∀ P : ℕ → Prop, OneFamilyReduction.Laws P → PaperRow P 0 1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0 < B → TriplingMersenneSupport.S B →
      TriplingAgreementBelowWith (TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609) P B → TriplingOneFamilySparseRequests.Q P B)
    {B : ℕ} (pB : 0 < B) (adm : B%9=1) : TriplingOneFamilySparseRequests.Q P B :=
  TriplingOneFamilySparseRequests.agreement (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) (K := 196609)
    (sourceRule_of_paperRoot root) OneFamilyPaperRequestBounds.paper_ray_bounds hp
    (fun c pc hc below => callback c pc hc below) pB adm

#print axioms paperTable_inPaper
#print axioms paperRoot_of_six
#print axioms paperRow_11_12
#print axioms paperRoot_of_five
#print axioms sourceRule_of_paperRoot
#print axioms sourceRule_of_tableRoot
#print axioms sourceRule_of_five
#print axioms constant_of_paper_root
#print axioms reachesOne_of_paper_root
#print axioms agreement_of_paper_root

end CollatzConjecture.OneFamilyPaperSourceAdapter
