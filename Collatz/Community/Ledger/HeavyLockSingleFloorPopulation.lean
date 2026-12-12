import Collatz.Community.Ledger.HeavyLockSingleFloorBook
import Collatz.Community.Ledger.HeavyLockAllPureWallets
namespace CollatzConjecture.HeavyLockSingleFloorScale
open HeavyLockCommonFloorAPI HeavyLockCommonFloorBook
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4000

def pad (H : ℕ) := (H-10567)/660
def countAt (H : ℕ) := 2^(pad H-1084)
def hard (r : Record) (H z : ℕ) := ∃ c, c%2=1 ∧ a0 r+a1 r*q r z=2^H*c ∧
    82+576*q r z<2^(H+pad H) ∧ HeavyLockPureWindows.wall (q r z)
private theorem row_size {r : Record} (ok : Valid r) : 0<3^r.power ∧ 2*3^r.power≤2^1084 := by
  obtain ⟨_,bound,_⟩:=ok
  exact ⟨by positivity,(Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) bound)).trans (by decide +kernel)⟩

theorem each {r : Record} (m : r∈rows) (H : ℕ) (big : 750000 ≤ H) :
    ∃ Z : Fin (countAt H) → ℕ, Function.Injective Z ∧
      ∀ k, hard r H (Z k) := by
  have ok:=valid m
  let N:=(3:ℕ)^r.power
  let n:=H-r.bits
  have nb : r.bits+n=H := by have h:=ok.2.2.1;dsimp [n];omega
  have unit : N%2=1 := by dsimp [N];exact Nat.odd_iff.mp ((by decide : Odd 3).pow)
  obtain ⟨v,c,tiny,odd,seed⟩:=HeavyLockEveryDepth.odd_seed r.digit N n unit
  let Z:=fun k:Fin (countAt H)=>v+2^(n+1)*k.val
  have npos : 0 < N := (row_size ok).1
  have cmax : c<2*N := by
    have sm:=ok.2.2.2.2.1
    have inc : N*(v+1) ≤ N*2^(n+1) := Nat.mul_le_mul_left _ tiny
    rw [pow_succ] at inc
    have h : 2^n*c<2^n*(2*N) := by change r.digit < N at sm;nlinarith
    exact Nat.lt_of_mul_lt_mul_left h
  have eq (k) : e0 r+es r*(v+2^(n+1)*k)=2^H*(c+2*N*k) := by
    unfold e0 es
    change 2^r.bits*r.digit+2^r.bits*N*(v+2^(n+1)*k)=_
    rw [←nb,pow_add 2 r.bits n,pow_succ 2 n]
    linear_combination (2^r.bits)*seed
  have ps : 1084 ≤ pad H := by dsimp [pad];omega
  have span : 132*(5*pad H+80)+7 ≤ H := by dsimp [pad];omega
  refine ⟨Z,?_,?_⟩
  · intro x y h
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel h)
  · intro k
    obtain ⟨_,loc,_⟩:=receipt ok (Z k)
    have raw := loc.trans (eq k.val)
    have md : 2* N≤2^1084 := (row_size ok).2
    have sk : c+2*N*k.val<2^(pad H) := calc
      _ < 2*N*(k.val+1) := by nlinarith
      _ ≤ 2^1084*2^(pad H-1084) := Nat.mul_le_mul md k.isLt
      _ = _ := by rw [←pow_add];congr 1;omega
    have small : a0 r+a1 r*q r (Z k)<2^(H+pad H) := by
      rw [raw,pow_add];exact Nat.mul_lt_mul_of_pos_left sk (Nat.two_pow_pos _)
    have pos : 0<82+576*q r (Z k) := by omega
    have buyer_lt : 82+576*q r (Z k)<2^(H+pad H) := by
      apply lt_of_le_of_lt _ small
      cases h : r.upperSide <;> simp only [a0,a1,h,Bool.false_eq_true,ite_false,ite_true] <;> omega
    have logbound : max 768 (82+576*q r (Z k)).log2 ≤ H+6+pad H := by
      have h:=(Nat.log2_lt (Nat.ne_of_gt pos)).mpr buyer_lt;omega
    have oddc : (c+2*N*k.val)%2=1 := by rw [mul_assoc,Nat.add_mul_mod_self_left];exact odd
    refine ⟨c+2*N*k.val,oddc,raw,buyer_lt,?_⟩
    intro i j hi hj
    have I:=hi.trans logbound
    have J:=hj.trans logbound
    cases side : r.upperSide with
    | false =>
      have h : 112+729*q r (Z k)=2^H*(c+2*N*k.val) := by simpa [a0,a1,side] using raw
      exact HeavyLockLowerExtension.extended ⟨_,h⟩ span I J
    | true =>
      have h : 940+6561*q r (Z k)=2^H*(c+2*N*k.val) := by simpa [a0,a1,side] using raw
      exact HeavyLockExtendedRectangle.extended ⟨_,h⟩ (by omega) I J

theorem population (H : ℕ) (big : 750000 ≤ H) :
    ∃ Z : Fin 76 × Fin (countAt H) → ℕ,
      Function.Injective (fun v=>82+576*q (index v.1) (Z v)) ∧
      ∀ v, hard (index v.1) H (Z v) := by
  have is (i : Fin 76) := each (mem_index i) H big
  choose t inj win using is
  let Z:=fun v:Fin 76 × Fin (countAt H)=>t v.1 v.2
  refine ⟨Z,?_,fun v=>win v.1 v.2⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ eq
  change 82+576*q (index i) (t i x)=82+576*q (index j) (t j y) at eq
  have qeq : q (index i) (t i x)=q (index j) (t j y) := by omega
  have tags:=congrArg (fun n:ℕ=>n%9298091736) qeq
  rw [tag_at (mem_index i),tag_at (mem_index j)] at tags
  obtain rfl:=tag_inj tags
  have qpos : 0 < qd (index i) := by
    have v:=valid (mem_index i)
    have h:=v.2.2.2.2.2.2.1
    have ep:0 < es (index i) := by unfold es;positivity
    by_contra bad
    rw [show qd (index i)=0 by omega] at h;omega
  have xy : x=y := inj i (Nat.eq_of_mul_eq_mul_left qpos (Nat.add_left_cancel qeq))
  exact Prod.ext rfl xy
theorem pure {r : Record} (m : r∈rows) (c floor : ℕ) (unit : c%3≠0) :
    ∃ z H, floor ≤ z ∧ floor ≤ H ∧ a0 r+a1 r*q r z=2^H*c ∧ HeavyLockPureWindows.wall (q r z) := by
  have ok:=valid m
  have n:=ok.1
  have y:=ok.2.2.2.1
  let lim:=floor+HeavyLockPureWindows.enough c
  obtain ⟨H,z,deep,zl,hit⟩:=HeavyLockTernaryTuning.realize unit y (r.power-1) r.bits lim
  rw [show r.power-1+1=r.power by omega] at hit
  obtain ⟨_,e,_⟩:=receipt ok z
  have raw : a0 r+a1 r*q r z=2^H*c := by rw [e,hit];unfold e0 es;ring
  have h : HeavyLockPureWindows.enough c ≤ H := by dsimp [lim] at deep;omega
  refine ⟨z,H,by dsimp [lim] at zl;omega,by dsimp [lim] at deep;omega,raw,?_⟩
  cases side : r.upperSide with
  | false => exact HeavyLockPureWindows.lower (by simpa [a0,a1,side] using raw) h
  | true => exact HeavyLockPureWindows.upper (by simpa [a0,a1,side] using raw) h

#print axioms pure
#print axioms population
end CollatzConjecture.HeavyLockSingleFloorScale

namespace CollatzConjecture.HeavyLockSingleFloorPopulation
open HeavyLockCommonFloorAPI HeavyLockCommonFloorBook HeavyLockSingleFloorScale
open Row314CommonRank (parent)
open Row314CrossedFloorBatchCriterion (weight)
def Funded (r : Record) (z : ℕ) := ∃ v, let D:=HeavyLockFloorTariff.d v
  let B:=82+576*q r z
  weight D < weight B ∧ shortcutStep^[r.i] B=shortcutStep^[r.j] D ∧
  shortcutStep^[r.k] (9*B-1)=shortcutStep^[r.l] (9*D-1) ∧
  ∀ h, parent h=B → Row314PaidCrossed.PaidCrossed weight h
theorem every (H : ℕ) (big : 750000 ≤ H) :
    ∃ Z : Fin 76 × Fin (countAt H) → ℕ,
      Function.Injective (fun v=>82+576*q (index v.1) (Z v)) ∧
      ∀ v, hard (index v.1) H (Z v) ∧ Funded (index v.1) (Z v) := by
  obtain ⟨Z,inj,phys⟩:=population H big
  exact ⟨Z,inj,fun v=>⟨phys v,HeavyLockCommonFloorWallet.original (mem_index _) _⟩⟩
theorem fixed {r : Record} (m : r∈rows) (c floor : ℕ) (unit : c%3≠0) :
    ∃ z H, floor ≤ z ∧ floor ≤ H ∧ a0 r+a1 r*q r z=2^H*c ∧ HeavyLockPureWindows.wall (q r z) ∧ Funded r z := by
  obtain ⟨z,H,zl,deep,raw,wall⟩:=pure m c floor unit
  exact ⟨z,H,zl,deep,raw,wall,HeavyLockCommonFloorWallet.original m z⟩
theorem firstCount : 76*countAt 750000=5222680231936 := by decide +kernel
#print axioms every
#print axioms fixed
end CollatzConjecture.HeavyLockSingleFloorPopulation
