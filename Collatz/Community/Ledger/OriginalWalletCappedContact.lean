import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.SymmetricShareRow

/-! A cap on both clocks of every ordinary leg in the exact original wallet.
The original earlier-gate edges remain available. -/
namespace CollatzConjecture.OriginalWalletCappedContact

open Function
open OriginalWalletGraph (Vtx E vB vU)
open TriplingMersenneSupport (S paperRequests initialRequests chunks)
open TriplingOneFamilySparseRequests (RequestRay parent source sparse_of_request)
open OneFamilyPaperRequestBounds (decodeChunk)
open TriplingSparseObstruction (oorWitness sparse_first_contact)

def CappedMeet (H x y : ℕ) : Prop :=
  ∃ i ≤ H, ∃ j ≤ H, shortcutStep^[i] x=shortcutStep^[j] y

def CappedFunded (H B x : ℕ) : Prop :=
  ∃ y, 0 < y ∧ 196609*y ≤ B ∧ CappedMeet H x y

def Edge (H B : ℕ) (a b : Vtx B) : Prop :=
  CappedMeet H a.1 b.1 ∨
    (∃ c, E B c ∧ ((a.1=c ∧ b.1=9*c-1) ∨ (a.1=9*c-1 ∧ b.1=c))) ∨
    (a.1=1 ∧ CappedFunded H B b.1) ∨ (b.1=1 ∧ CappedFunded H B a.1)

private def row : RequestRay := ⟨615,576,154,144⟩

private theorem genuine {B : ℕ} (witness : oorWitness B) : 154 ≤ B ∧ S B := by
  obtain ⟨a,eq,_,alive⟩ := witness
  have mem : row ∈ paperRequests := by
    change row ∈ initialRequests ++ chunks.flatMap decodeChunk
    exact List.mem_append_left _ (by decide +kernel)
  let n := source row a
  have pos : 0 < n := by dsimp [n,source,row]; omega
  have enough : n.log2+1 ≤ n.size := Nat.lt_size.mpr (Nat.log2_self_le pos.ne')
  have live : FullHorizonOccupancy.Live n :=
    ⟨pos, fun i hi => alive i (hi.trans enough)⟩
  have sparse : S (parent row a) :=
    sparse_of_request mem (by decide +kernel) (by dsimp [row,parent]; omega)
      (SymmetricShare.live_no_drops live)
  exact ⟨by omega, by rw [eq]; exact sparse⟩

private theorem shift_three {H x y : ℕ} (m : CappedMeet H x y) :
    CappedMeet (H+3) (shortcutStep^[3] x) y := by
  obtain ⟨i,hi,j,hj,eq⟩ := m
  by_cases late : 3 ≤ i
  · refine ⟨i-3,by omega,j,by omega,?_⟩
    rwa [←iterate_add_apply,Nat.sub_add_cancel late]
  · refine ⟨0,by omega,(3-i)+j,by omega,?_⟩
    simp only [iterate_zero,id_eq]
    rw [iterate_add_apply,←eq,←iterate_add_apply,show 3-i+i=3 by omega]

private theorem frontier_of_first_contact (H : ℕ) :
    ∃ B, 154 ≤ B ∧ S B ∧ ∀ a : Vtx B, Edge H B (vU B) a → a=vU B := by
  obtain ⟨k,witness,noCheap,onlySelf⟩ := sparse_first_contact (H+3)
  let B := 10+144*k
  let U := 9*B-1
  obtain ⟨large,sparse⟩ := genuine witness
  have reject {y : ℕ} (fee : 6*y ≤ B) : ¬ CappedMeet H U y := by
    intro m
    obtain ⟨i,hi,j,hj,eq⟩ := shift_three m
    exact noCheap y i j hi hj fee eq
  have identify {c y : ℕ} (pos : 0 < c) (earlier : c ≤ B) (profile : c%9=1)
      (arm : y=c ∨ y=9*c-1) (m : CappedMeet H U y) : y=U := by
    obtain ⟨i,hi,j,hj,eq⟩ := shift_three m
    exact (onlySelf c y i j pos earlier profile arm hi hj eq).2.1
  refine ⟨B,large,sparse,fun a edge => ?_⟩
  rcases edge with meeting | ⟨c,earlier,gate⟩ | ⟨fromOne,_⟩ | ⟨_,funded⟩
  · apply Subtype.ext
    change a.1=U
    change CappedMeet H U a.1 at meeting
    rcases a.property with lower | upper | one | ⟨c,earlier,arm⟩
    · exact identify (by omega : 0 < B) le_rfl (by dsimp [B]; omega) (Or.inl lower) meeting
    · exact upper
    · rw [one] at meeting
      exact False.elim (reject (y := 1) (by omega) meeting)
    · obtain ⟨pos,hit,lt⟩ := earlier
      have profile : c%9=1 := by
        have p := TriplingOneFamilySparseRequests.sparse_profile hit
        omega
      exact identify pos lt.le profile arm meeting
  · obtain ⟨_,_,cl⟩ := earlier
    rcases gate with ⟨eq,_⟩ | ⟨eq,_⟩
    · change 9*B-1=c at eq
      omega
    · change 9*B-1=9*c-1 at eq
      omega
  · change 9*B-1=1 at fromOne
    omega
  · obtain ⟨y,_,fee,m⟩ := funded
    exact False.elim (reject (y := y) (by omega) m)

/-- The original upper vertex has only self-edges in some genuine sparse
wallet for each uniform cap. This also forbids paths of arbitrary length. -/
theorem exists_isolated_upper (H : ℕ) :
    ∃ B, 0 < B ∧ S B ∧
      (∀ a : Vtx B, Edge H B (vU B) a → a=vU B) ∧
        ¬ Relation.ReflTransGen (Edge H B) (vU B) (vB B) := by
  obtain ⟨B,large,sparse,isolated⟩ := frontier_of_first_contact H
  have same {a : Vtx B} (path : Relation.ReflTransGen (Edge H B) (vU B) a) :
      a=vU B := by
    induction path with
    | refl => rfl
    | tail _ last ih => exact isolated _ (by simpa only [ih] using last)
  refine ⟨B,by omega,sparse,isolated,fun h => ?_⟩
  have bad := congrArg Subtype.val (same h)
  change B=9*B-1 at bad
  omega

#print axioms exists_isolated_upper

end CollatzConjecture.OriginalWalletCappedContact
