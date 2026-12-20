import Collatz.Community.Ledger.OneFamilySparseIssuerLabels
import Collatz.Community.Ledger.HeightOneE4TensorPort

namespace CollatzConjecture.OneFamilyIssuerPayment
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparseIssuerLabels
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

structure Filing where
  n : ℕ
  s : ℕ
  b : ℕ
  t : ℕ

def issuer (f : Filing) (k : ℕ) := f.n+f.s*k
def buyer (f : Filing) (k : ℕ) := f.b+f.t*k
abbrev Paths (f : Filing) (k : ℕ) :=
  let B:=buyer f k
  let N:=issuer f k
  (Evidence B N B 1 ∧ Evidence B N (9*B-1) N) ∨ (Evidence B N B N ∧ Evidence B N (9*B-1) 1)

structure Receipt where
  r : ℕ
  d : ℕ
  sourceClock : ℕ
  walletClock : ℕ
  walletBase : ℕ
  walletStride : ℕ
  head : ℕ × ℕ
  deriving DecidableEq

def checked (f : Filing) (c : Receipt) : Bool := decide (
    c.r < 3^c.d ∧ 0<c.walletBase ∧ 196609*c.walletBase ≤ f.b+f.t*c.r ∧
    196609*c.walletStride ≤ f.t*3^c.d ∧
    replay c.sourceClock (f.n+f.s*c.r) (f.s*3^c.d) = some c.head ∧
    replay c.walletClock c.walletBase c.walletStride = some c.head)

def reads (c : Receipt) (k : ℕ) : Prop :=
  padicValRat 3 (HeightOneE4TensorPort.charge (3^c.d+k-c.r) c.d) ≤ 0

structure Section where
  id : ℕ
  filing : Filing
  receipts : List Receipt
  paths : ∀ k, Paths filing k
  verified : receipts.all (checked filing) = true

theorem reads_of_lift (c : Receipt) (small : c.r < 3^c.d) (j : ℕ) :
    reads c (c.r+3^c.d*j) := by
  unfold reads
  apply (HeightOneE4TensorPort.charge_selects _ _ (by omega)).mpr
  refine ⟨j+1,?_⟩
  rw [Nat.mul_succ]
  omega

theorem paid (f : Filing) (c : Receipt) (ok : checked f c = true) (k : ℕ) (pick : reads c k)
    {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer f k) (Nat.size (issuer f k)) (issuer f k)=false)
    (below : TriplingAgreementBelowWith V P (buyer f k)) : P (issuer f k) ↔ P 1 := by
  unfold checked at ok
  obtain ⟨small,pos,baseFee,strideFee,sourcePath,walletPath⟩ := of_decide_eq_true ok
  unfold reads at pick
  obtain ⟨z,hz⟩ := (HeightOneE4TensorPort.charge_selects _ _ (by omega)).mp pick
  obtain ⟨j,addr⟩ : ∃ j, k = c.r+3^c.d*j := by
    cases z with
    | zero => rw [Nat.mul_zero] at hz; omega
    | succ z => rw [Nat.mul_succ] at hz; exact ⟨z,by omega⟩
  have src : issuer f k=(f.n+f.s*c.r)+(f.s*3^c.d)*j := by rw [addr];unfold issuer;ring
  have cost : 196609*(c.walletBase+c.walletStride*j) ≤ buyer f k := by
    rw [addr];unfold buyer
    calc _ = 196609*c.walletBase+(196609*c.walletStride)*j := by ring
         _ ≤ (f.b+f.t*c.r)+(f.t*3^c.d)*j := Nat.add_le_add baseFee (Nat.mul_le_mul_right j strideFee)
         _ = _ := by ring
  have meeting : shortcutStep^[c.sourceClock] (issuer f k) =
      shortcutStep^[c.walletClock] (c.walletBase+c.walletStride*j) := by
    rw [src]
    exact (result _ _ _ c.head.1 c.head.2 j sourcePath).trans (result _ _ _ c.head.1 c.head.2 j walletPath).symm
  exact label (B:=buyer f k) (N:=issuer f k)
    (Evidence.join (.contact meeting) (.interval _ (by omega) cost)) inv live below

theorem original (f : Filing) (paths : ∀ k, Paths f k) (c : Receipt) (ok : checked f c=true)
    (k : ℕ) (pick : reads c k) {P : ℕ → Prop} (inv : ∀ z,P z ↔ P (shortcutStep z))
    (live : drops (issuer f k) (Nat.size (issuer f k)) (issuer f k)=false)
    (below : TriplingAgreementBelowWith V P (buyer f k)) : Q P (buyer f k) :=
  (original_iff (paths k) inv live below).mpr (paid f c ok k pick inv live below)

theorem member (g : List PackedChunk) (chunk : PackedChunk) (mg : g ∈ verifiedPackedGroups)
    (mc : chunk ∈ g) (r : RequestRay) (i : ℕ)
    (hit : (certifiedReader chunk.count chunk.start chunk.bits)[i]?=some r) : r ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨chunk,List.mem_flatten.mpr ⟨g,mg,mc⟩,List.mem_of_getElem? hit⟩

theorem contact (B N a s h x y k : ℕ) (p : replay h a s = some (x,y)) :
    Evidence B N (a+s*k) (x+y*k) := .contact (h:=h) (k:=0) (result _ _ _ _ _ k p)

theorem interval (f : Filing) (a s k : ℕ) (pos : 0<a) (base : 196609*a≤f.b) (stride : 196609*s≤f.t) :
    Evidence (buyer f k) (issuer f k) (a+s*k) 1 := by
  apply Evidence.interval _ (by omega)
  rw [Nat.mul_add,←Nat.mul_assoc];exact Nat.add_le_add base (Nat.mul_le_mul_right _ stride)

theorem earlier (f : Filing) (r : RequestRay) (k : ℕ) (mem : r∈paperRequests)
    (good : r.sourceBase=f.n ∧ r.sourceStride=f.s ∧ 0<r.parentStride ∧ 0<r.parentBase ∧
      r.parentBase%144=10 ∧ r.parentStride%144=0 ∧ r.parentBase<f.b ∧ r.parentStride≤f.t) :
    Evidence (buyer f k) (issuer f k) (parent r k) (9*parent r k-1) := by
  obtain ⟨a,s,pos,start,ra,rs,lb,ls⟩ := good
  apply Evidence.earlier r k mem pos
  · unfold parent
    rw [Nat.add_mod,ra,Nat.mul_mod,rs]
    simp
  · unfold parent;omega
  · simp only [source,issuer,a,s]
  · exact Nat.add_lt_add_of_lt_of_le lb (Nat.mul_le_mul_right _ ls)

#print axioms paid
#print axioms original
end CollatzConjecture.OneFamilyIssuerPayment
