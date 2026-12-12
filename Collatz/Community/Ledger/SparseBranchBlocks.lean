import Collatz.Community.Ledger.SparseBranching
import Collatz.Community.Ledger.SparseDigitBlocks
namespace CollatzConjecture.SparseBranchBlocks
open SparseReverseBlocks SparseReverseObstruction SparseReversePaid
open SparseBranching (K X R)
open SparseActualBound SparseAddressBound
open TriplingMersenneSupport (S)
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def index (N H r i : ℕ) := 3^H*(r+width (N+H)*i)

def Live (N H r : ℕ) :=
  ∀ i<3^N, let k:=index N H r i
    Fits (N+H) k ∧ Blocked H (buyer k) ∧ S (buyer k) ∧
      0<shortcutStep^[81] (buyer k) ∧ 196609*shortcutStep^[81] (buyer k)<buyer k

theorem blocks (N H : ℕ) : ∃ r, Live N H r := by
  obtain ⟨r,hr⟩:=impose (by positivity : 0<3^H) (Nat.le_add_left H N)
  refine ⟨r,?_⟩
  intro i hi
  have f:=hr i (by rw [Nat.add_sub_cancel];exact hi)
  rw [zero_add] at f
  have b:=blocked (Nat.le_add_left H N) (dvd_mul_right ..) f
  exact ⟨f,b,member b,SparseReverseClock.low f⟩

theorem size {M k : ℕ} (f : Fits M k) : K*3^(2*(M+4))<buyer k := by
  have p : K < 2^83 := by decide
  calc
    _ < 2^83*3^(2*(M+4)) := Nat.mul_lt_mul_of_pos_right p (by positivity)
    _ ≤ 2^83*4^(2*(M+4)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(4*M+99) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]
      congr 1;ring
    _ ≤ buyer k := (SparseDigitBlocks.height f).1

theorem cheap {N H r i : ℕ} (live : Live N H r) (sm : i<3^N)
    (hit : Cheap K (N+(H+4)) (buyer (index N H r i))) :
    Can R (N+(H+4)) (X (H+4) r (width (N+H)) i) := by
  have b:=size (live i sm).1
  rw [Nat.add_assoc N H 4] at b
  have eq : 9*buyer (index N H r i)-1=X (H+4) r (width (N+H)) i := by
    unfold buyer index X
    rw [pow_add,show 3^4=81 by decide,Nat.sub_eq_iff_eq_add (by omega)];ring
  rw [←eq];exact actual (by decide) b hit

theorem original (N : ℕ) : ∃ r, Live N 0 r ∧
    ∀ s : Finset ℕ, (∀ i∈s,i<3^N) →
      (∀ i∈s,Cheap K (N+4) (buyer (index N 0 r i))) → 1200000*s.card≤3^N := by
  obtain ⟨r,h⟩:=blocks N 0
  refine ⟨r,h,?_⟩
  intro s sm hit
  exact SparseBranching.original (r:=r) (u:=width (N+0))
    ((by decide : Nat.Coprime 3 2).pow_right _) sm (fun i hi => cheap h (sm i hi) (hit i hi))

theorem leaf {N r i : ℕ} (h : Live N 3 r) (hi : i<3^N) :
    index N 3 r i % 864 = 405 := by
  have div := (h i hi).1.1
  have b : 32 ∣ tower (index N 3 r i) :=
    dvd_trans (show 2^5 ∣ width (N+3) from pow_dvd_pow 2 (by omega)) div
  unfold tower index at *
  omega

theorem mixed (N : ℕ) : ∃ r, Live N 3 r ∧ (∀ i<3^N,index N 3 r i%864=405) ∧
    ∀ s : Finset ℕ, (∀ i∈s,i<3^N) →
      (∀ i∈s,Cheap K (N+7) (buyer (index N 3 r i))) → 1300000*s.card≤3^N := by
  obtain ⟨r,h⟩:=blocks N 3
  refine ⟨r,h,fun _ hi => leaf h hi,?_⟩
  intro s sm hit
  exact SparseBranching.mixed (r:=r) (u:=width (N+3))
    ((by decide : Nat.Coprime 3 2).pow_right _) sm (fun i hi => cheap h (sm i hi) (hit i hi))

#print axioms blocks
#print axioms original
#print axioms mixed
end CollatzConjecture.SparseBranchBlocks
