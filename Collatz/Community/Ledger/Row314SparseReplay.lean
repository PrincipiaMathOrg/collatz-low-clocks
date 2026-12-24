import Collatz.Community.Ledger.Row314SparseReserve
import Collatz.Community.Ledger.Row314Sparse89Residual

namespace CollatzConjecture.Row314SparseSavings
open Row314SparseReserve (Sharp Need Reserve Short Menu Paid Required smallest)
open Row314FirstPaper (Raw)
open Row314SparseTransport (Old Transfer)
open Row314OnlyZero (buyer helper incoming sizes)
open Row314Sparse89 (B C U D H shared)
open Row314CriticalTransfer (Valid)
open OneFamilyRetainedSource (ForwardPaid step_odd)
open TriplingMersenneSupport (S)
open private affine_run from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

abbrev Test := Row314SparseReserve.Finite 23
theorem menu : Menu Test := Row314SparseReserve.finite 23
theorem sub {b} : Sharp b → Test b := smallest menu

theorem remove {b : ℕ} (guard : ¬Reserve b)
    (hits : ∀ n, Raw n b → Short 23 n) : ¬Test b := by
  rintro ⟨_,p|⟨n,r,no⟩⟩
  · exact guard p
  exact no (hits n r)

theorem clock (t : ℕ) : shortcutStep^[6] (4*buyer t-1)=shortcutStep^[20] (helper t) := by
  rw [show 4*buyer t-1=25959+7739670528*t by
        unfold buyer Row314OnlyZero.A Row314OnlyZero.S; omega,
      show helper t=21607+6442450944*t by unfold helper; omega,
      affine_run 6 25959 7739670528 t (by decide),
      affine_run 20 21607 6442450944 t (by decide),
      show shortcutStep^[6] 25959=98567 by decide +kernel,
      show shortcutStep^[20] 21607=98567 by decide +kernel,
      show shortcutSlope 6 25959*(7739670528/2^6)=29386561536 by decide +kernel,
      show shortcutSlope 20 21607*(6442450944/2^20)=29386561536 by decide +kernel]

theorem one (t : ℕ) : ¬Test (buyer t) := by
  apply remove (by unfold Reserve buyer Row314OnlyZero.A Row314OnlyZero.S; omega)
  rintro n ⟨_,q,mem,j,rfl,addr⟩
  rw [incoming q mem j t addr]
  obtain ⟨_,_,_,p,_,lt⟩ := sizes t
  exact ⟨helper t,6,20,p,lt,by decide,by decide,clock t⟩

theorem two (t : ℕ) : ¬Test (B t) := by
  apply remove (by unfold Reserve B; omega)
  rintro n ⟨_,q,mem,j,rfl,addr⟩
  have cases' : TriplingOneFamilySparseRequests.source q j=U t ∨
      TriplingOneFamilySparseRequests.source q j=D t :=
    Row314Incoming89.incoming q mem j t addr
  rcases cases' with eq|eq
  · rw [eq]
    exact ⟨H t,10,23,by unfold H; omega,by unfold H U; omega,
      by decide,by decide,(shared t).1.symm⟩
  rw [eq]
  exact ⟨H t,5,23,by unfold H; omega,by unfold H D; omega,
    by decide,by decide,(shared t).2.symm⟩

theorem twice {b : ℕ} (pos : 0<b) : shortcutStep^[2] (4*b-1)=9*b-1 := by
  change shortcutStep (shortcutStep (4*b-1))=9*b-1
  rw [step_odd (by omega : (4*b-1)%2=1),
      show (3*(4*b-1)+1)/2=6*b-1 by omega,step_odd (by omega : (6*b-1)%2=1)]
  omega

theorem third (t : ℕ) : ¬Test (Row314Sparse89Residual.A t) := by
  apply remove (by unfold Reserve Row314Sparse89Residual.A; omega)
  rintro n ⟨_,q,mem,j,rfl,addr⟩
  let d:=Row314Sparse89Residual.D t
  let b:=Row314Sparse89Residual.A t
  have dp : 0<d := by unfold d Row314Sparse89Residual.D; omega
  have lt : d<b := (Row314Sparse89Residual.transfer881 t).less
  have eq : TriplingOneFamilySparseRequests.source q j=4*b-1 :=
    Row314Incoming881.incoming q mem j t addr
  rw [eq]
  refine ⟨4*d-1,2,11+2,by omega,by omega,by decide,by decide,?_⟩
  rw [Function.iterate_add_apply,twice dp,twice (dp.trans lt)]
  exact Row314Sparse89Residual.high t

theorem first : Old 6490 ∧ ¬ForwardPaid 6490 := by
  refine ⟨⟨by decide,Row314OnlyZero.first_live,?_,?_,?_,?_,?_,?_⟩,Row314OnlyZero.first_unpaid⟩
  · rintro ⟨x,y,i,j,xp,yp,l,r,fee⟩
    have f := (Nat.mul_le_mul_left 196609 (le_max_left x y)).trans_lt fee
    omega
  · rintro ⟨_,_,y,g,yp,fee,h⟩
    omega
  · rintro ⟨x,h,_⟩
    unfold SparseGate881.B SparseGate881.k SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨l,q,w,x,h,_⟩
    unfold SparseMixedGate.B SparseReverseBlocks.buyer at h
    omega
  · rintro ⟨k,p,q,w,x,h,_,_,⟨z,hz⟩⟩
    unfold SparseReverseBlocks.buyer at h
    unfold SparseReverseBlocks.tower at hz
    omega
  rintro ⟨k,d,q,z,w,x,h,_,_,⟨m,hm⟩⟩
  unfold SparseReverseBlocks.buyer at h
  unfold SparseReverseBlocks.tower at hm
  omega

theorem replay89 {M : ℕ → Prop} (m : Menu M) (t : ℕ) :
    Paid M (B t) ∧ Paid M (Row314Sparse89Residual.A t) := by
  exact ⟨m.transfer (Row314Sparse89Residual.transfer t) (by unfold Reserve C; omega),
    m.transfer (Row314Sparse89Residual.transfer881 t)
      (by unfold Reserve Row314Sparse89Residual.D; omega)⟩

theorem strict :
    (∀ c, Required Test c → Old c ∧ ¬ForwardPaid c) ∧
    (∀ c, Valid c → (¬Old c ∨ ForwardPaid c) → Paid Test c) ∧
    Old 6490 ∧ ¬ForwardPaid 6490 ∧ ¬Test 6490 ∧ ¬Sharp 6490 ∧
    Paid Test 6490 ∧ Paid Sharp 6490 := by
  have off : ¬Test 6490 := one 0
  have fine : ¬Sharp 6490 := fun h => off (sub h)
  have v : Valid 6490 := by decide
  refine ⟨fun _ r => ⟨r.2.1,r.2.2.1⟩,?_,first.1,first.2,off,fine,
    menu.outside v off,Row314SparseReserve.fine.outside v fine⟩
  rintro c valid (no|pay)
  · exact menu.policy.replay valid (.inl no)
  exact menu.forward pay

theorem unbounded (M : ℕ) :
    (∃ c, M<c ∧ S c ∧ ¬Test c ∧ ¬Sharp c ∧ Paid Test c) ∧
    (∃ t, M<B t ∧ S (B t) ∧ ¬Test (B t) ∧ ¬Sharp (B t) ∧ Paid Test (B t)) := by
  obtain ⟨u,l,s⟩ := Row314ZeroCofinal.cofinal M
  obtain ⟨t,r,h,_⟩ := Row314Sparse89Cofinal.cofinal M
  have pr := (sizes u).2.1
  refine ⟨⟨buyer u,?_,s,one u,fun b => one u (sub b),
    menu.outside ⟨(sizes u).1,by omega⟩ (one u)⟩,
    ⟨t,by unfold B; omega,h,two t,fun b => two t (sub b),(replay89 menu t).1⟩⟩
  unfold buyer Row314OnlyZero.A Row314OnlyZero.S
  omega

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314SparseReserve.Remaining Test ReachesOne := menu.policy.open_steps_iff

#print axioms clock
#print axioms one
#print axioms two
#print axioms third
#print axioms first
#print axioms replay89
#print axioms strict
#print axioms unbounded
#print axioms open_steps_iff
end CollatzConjecture.Row314SparseSavings
