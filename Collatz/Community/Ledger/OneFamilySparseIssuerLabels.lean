import Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

namespace CollatzConjecture.OneFamilySparseIssuerLabels
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

/-- Literal label paths at a retained issuer and this buyer's original wallet. -/
inductive Evidence (B N : ℕ) : ℕ → ℕ → Prop
  | contact {x y h k : ℕ} (eqn : shortcutStep^[h] x=shortcutStep^[k] y) : Evidence B N x y
  | earlier (r : RequestRay) (j : ℕ) (mem : r ∈ paperRequests) (stride : 0<r.parentStride)
      (raw : parent r j % 144 = 10) (pos : 0 < parent r j)
      (source_eq : source r j=N) (cost : parent r j<B) : Evidence B N (parent r j) (9*parent r j-1)
  | interval (x : ℕ) (pos : 0<x) (cost : 196609*x≤B) : Evidence B N x 1
  | flip {x y : ℕ} (path : Evidence B N x y) : Evidence B N y x
  | join {x y z : ℕ} (left : Evidence B N x y) (right : Evidence B N y z) : Evidence B N x z

theorem label {B N x y : ℕ} (path : Evidence B N x y)
    {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (live : drops N (Nat.size N) N = false)
    (below : TriplingAgreementBelowWith V P B) : P x ↔ P y := by
  have floor : B≤V B := by unfold V rank; split <;> omega
  induction path with
  | contact eqn =>
    exact (label_iterate inv _ _).trans ((Iff.of_eq (congrArg P eqn)).trans (label_iterate inv _ _).symm)
  | earlier r j mem stride raw pos source_eq cost =>
    have paid : S (parent r j) := sparse_of_request mem stride raw (by simpa only [source_eq] using live)
    have fee : V (parent r j) = parent r j := rank_at_sparse paid
    exact below _ pos (by omega) (by rw [fee]; exact lt_of_lt_of_le cost floor)
  | interval x pos cost =>
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (cost.trans floor)
  | flip _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh

/-- Either orientation of the two checked paths gives the equivalence at the original price. -/
theorem original_iff {B N : ℕ}
    (paths : (Evidence B N B 1 ∧ Evidence B N (9*B-1) N) ∨
             (Evidence B N B N ∧ Evidence B N (9*B-1) 1))
    {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (live : drops N (Nat.size N) N = false)
    (below : TriplingAgreementBelowWith V P B) : Q P B ↔ (P N ↔ P 1) := by
  change (P B ↔ P (9*B-1)) ↔ _
  rcases paths with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have a := label lo inv live below
    have b := label hi inv live below
    exact ⟨fun h => b.symm.trans (h.symm.trans a), fun h => a.trans (h.symm.trans b.symm)⟩
  · have a := label lo inv live below
    have b := label hi inv live below
    exact ⟨fun h => a.symm.trans (h.trans b), fun h => a.trans (h.trans b.symm)⟩

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
private def chunk281 := numericGroup17[9]'(by decide)
private theorem member281 (r : RequestRay) (i : ℕ)
    (found : (certifiedReader chunk281.count chunk281.start chunk281.bits)[i]?=some r) :
    r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨chunk281,List.mem_flatten.mpr ⟨numericGroup17,?_,?_⟩,?_⟩
  · exact List.mem_of_getElem? (i:=17) (show verifiedPackedGroups[17]? = some numericGroup17 from rfl)
  · exact List.getElem_mem (n:=9) (by decide : 9<numericGroup17.length)
  · exact List.mem_of_getElem? found

private def r25 : RequestRay := ⟨21442587,17915904,39035039626,32614907904⟩
private def r26 : RequestRay := ⟨21442587,17915904,22589722,18874368⟩
private theorem mem25 : r25 ∈ paperRequests := member281 _ 39 (by decide +kernel)
private theorem mem26 : r26 ∈ paperRequests := member281 _ 40 (by decide +kernel)
abbrev buyer18024 (j : ℕ) := 185055002506+154618822656*j
abbrev source18024 (j : ℕ) := 21442587+17915904*j

theorem paths18024 (j : ℕ) :
    Evidence (buyer18024 j) (source18024 j) (buyer18024 j) 1 ∧
      Evidence (buyer18024 j) (source18024 j) (9*buyer18024 j-1) (source18024 j) := by
  let B := buyer18024 j
  let N := source18024 j
  have first : Evidence B N (parent r25 j) (9*parent r25 j-1) :=
    .earlier r25 j mem25 (by decide) (by dsimp [parent,r25]; omega) (by dsimp [parent,r25]; omega)
      (by rfl) (by dsimp [parent,r25,B,buyer18024]; omega)
  have second : Evidence B N (parent r26 j) (9*parent r26 j-1) :=
    .earlier r26 j mem26 (by decide) (by dsimp [parent,r26]; omega) (by dsimp [parent,r26]; omega)
      (by rfl) (by dsimp [parent,r26,B,buyer18024]; omega)
  have src : Evidence B N (9*B-1) N := by
    apply Evidence.contact (h:=25) (k:=4)
    rw [show 9*B-1=1665495022553+1391569403904*j by dsimp [B,buyer18024]; omega]
    exact (row 1665495022553 1391569403904 25 36184367 30233088 j (by decide) (by decide +kernel)).trans
      (row 21442587 17915904 4 36184367 30233088 j (by decide) (by decide +kernel)).symm
  have a : Evidence B N B (9*parent r25 j-1) := by
    apply Evidence.contact (h:=19) (k:=12)
    rw [show 9*parent r25 j-1=351315356633+293534171136*j by dsimp [parent,r25]; omega]
    exact (row 185055002506 154618822656 19 2315799470 1934917632 j (by decide) (by decide +kernel)).trans
      (row 351315356633 293534171136 12 2315799470 1934917632 j (by decide) (by decide +kernel)).symm
  have b : Evidence B N (parent r25 j) (9*parent r26 j-1) := by
    apply Evidence.contact (h:=10) (k:=4)
    rw [show 9*parent r26 j-1=203307497+169869312*j by dsimp [parent,r26]; omega]
    exact (row 39035039626 32614907904 10 343081403 286654464 j (by decide) (by decide +kernel)).trans
      (row 203307497 169869312 4 343081403 286654464 j (by decide) (by decide +kernel)).symm
  have c : Evidence B N (parent r26 j) (794170+663552*j) := by
    apply Evidence.contact (h:=8) (k:=0)
    exact row 22589722 18874368 8 794170 663552 j (by decide) (by decide +kernel)
  have price : Evidence B N (794170+663552*j) 1 := .interval _ (by omega) (by dsimp [B,buyer18024]; omega)
  exact ⟨a.join (first.flip.join (b.join (second.flip.join (c.join price)))),src⟩

theorem original18024 {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ)
    (live : drops (source18024 j) (Nat.size (source18024 j)) (source18024 j)=false)
    (below : TriplingAgreementBelowWith V P (buyer18024 j)) :
    Q P (buyer18024 j) ↔ (P (source18024 j) ↔ P 1) :=
  original_iff (Or.inl (paths18024 j)) inv live below

#print axioms label
#print axioms original_iff
#print axioms paths18024
#print axioms original18024
end CollatzConjecture.OneFamilySparseIssuerLabels
