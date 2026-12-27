import Collatz.Community.Ledger.OneFamilyOriginalIssuerSieve
import Collatz.Community.Ledger.OneFamilyIssuerPayment

namespace CollatzConjecture.OneFamilyTwoDyadicRows
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilyOriginalIssuerSieve OneFamilySparseIssuerLabels
open OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def ray13713 : RequestRay := ⟨553471, 497664, 268986970, 241864704⟩
def ray13714 : RequestRay := ⟨553471, 497664, 850131658, 764411904⟩
def ray13715 : RequestRay := ⟨553471, 497664, 70844266, 63700992⟩
def ray13718 : RequestRay := ⟨885247, 497664, 430230106, 241864704⟩
def ray13719 : RequestRay := ⟨885247, 497664, 1359739594, 764411904⟩
def ray13720 : RequestRay := ⟨885247, 497664, 113311594, 63700992⟩
def two : Book := .fork 85719754 254803968 (.leaf ray13714) (.leaf ray13719)
def accepted (r : RequestRay) := accepts r two
def decoded (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkOK (p : PackedChunk) := (decoded p).all accepted
def groupOK (g : List PackedChunk) := g.all chunkOK
theorem prepend {p : PackedChunk} {ps : List PackedChunk} (h : chunkOK p=true)
    (t : groupOK ps=true) : groupOK (p::ps)=true := Bool.and_eq_true_iff.mpr ⟨h,t⟩
def AtRow (f : RequestRay) (j : ℕ) := ∀ {P : ℕ → Prop}, (∀ z,P z ↔ P (shortcutStep z)) →
  drops (source f j) (Nat.size (source f j)) (source f j)=false →
  TriplingAgreementBelowWith V P (parent f j) → Q P (parent f j)

theorem split {A : ℕ → Prop} (r m : ℕ)
    (lo : ∀ k,A (r+(2*m)*k)) (hi : ∀ k,A ((r+m)+(2*m)*k)) : ∀ k,A (r+m*k) := by
  intro k
  by_cases bit : k%2=0
  · have addr : r+m*k=r+(2*m)*(k/2) := calc
      _ = r+m*(2*(k/2)) := congrArg (fun z => r+m*z) (by omega)
      _ = _ := by ring
    rw [addr]
    exact lo _
  · have addr : r+m*k=(r+m)+(2*m)*(k/2) := calc
      _ = r+m*(2*(k/2)+1) := congrArg (fun z => r+m*z) (by omega)
      _ = _ := by ring
    rw [addr]
    exact hi _

theorem excluded (a s h k : ℕ) (small : h ≤ Nat.size a)
    (proof : OneFamilySparseDeadCylinder.contracts a s h a s=true) :
    drops (a+s*k) (Nat.size (a+s*k)) (a+s*k)=true :=
  drops_mono _ _ _ (a+s*k) (small.trans (Nat.size_le_size (Nat.le_add_right _ _)))
    (OneFamilySparseDeadCylinder.contracts_sound a s h a s proof k)

end CollatzConjecture.OneFamilyTwoDyadicRows
