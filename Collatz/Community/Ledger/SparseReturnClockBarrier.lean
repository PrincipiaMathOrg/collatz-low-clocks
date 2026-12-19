import Collatz.Community.Ledger.OriginalReturnClockBarrier
import Collatz.Community.Ledger.SparseRow6138Meeting

/-! # A full physical forward-window barrier on original sparse parents

On paper request 17311, the parent satisfies B=8X+2. An explicit progression
makes the source X a pure Mersenne number, so it survives every step of the
paper's inclusive bit-length test. Both original ordinary windows at these
parents satisfy the forward barrier. -/

namespace CollatzConjecture.SparseReturnClockBarrier

open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OriginalReturnClockBarrier (Barrier)
open private decode row_count decoded_count from Collatz.Community.Ledger.SparseRow6138Meeting

/-- Literal zero-based request 17311 of the original table. -/
def row : RequestRay := ⟨4358143,2985984,34865146,23887872⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem row_at : paperRequests[17311]?=some row := by
  let c:=chunks[270]!
  have i : 270<chunks.length := by decide +kernel
  have split : chunks=chunks.take 270 ++ c::chunks.drop 271 := by
    dsimp only [c]
    rw [getElem!_pos chunks 270 i,←List.drop_eq_getElem_cons i,List.take_append_drop]
  have sz : ((chunks.take 270).flatMap decode).length=17280 :=
    (decoded_count _).trans (by decide +kernel)
  have len : (decode c).length=64 := (row_count _ _ _).trans (by decide +kernel)
  have entry : (decode c)[29]?=some row := by decide +kernel
  change (initialRequests ++ chunks.flatMap decode)[17311]?=some row
  rw [List.getElem?_append_right (by decide : initialRequests.length ≤ 17311)]
  change (chunks.flatMap decode)[17309]?=some row
  conv_lhs => rw [split,List.flatMap_append,List.flatMap_cons]
  rw [List.getElem?_append_right (by omega : ((chunks.take 270).flatMap decode).length ≤ 17309),sz]
  exact (List.getElem?_append_left (by omega : 29<(decode c).length)).trans entry

private theorem coordinates (t : ℕ) :
    parent row t+6=8*(source row t+1) := by
  change 34865146+23887872*t+6=8*(4358143+2985984*t+1)
  omega

private theorem address (m : ℕ) :
    ∃ t, source row t+1=2^(241+486*m) := by
  have base : 2^229 ≡ 1064 [MOD 729] := by decide +kernel
  have per : 2^486 ≡ 1 [MOD 729] := by decide +kernel
  have con := base.mul (per.pow m)
  rw [one_pow,Nat.mul_one,←pow_mul,←pow_add] at con
  have le : 1064 ≤ 2^(229+486*m) := by
    exact (by decide : 1064 ≤ 2^11).trans
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  obtain ⟨t,et⟩ := (Nat.modEq_iff_exists_eq_add le).mp con.symm
  refine ⟨t,?_⟩
  rw [show 241+486*m=12+(229+486*m) by omega,pow_add,et]
  change 4358143+2985984*t+1=4096*(1064+729*t)
  omega

private theorem supported {r t : ℕ} (mersenne : source row t+1=2^r) : S (parent row t) := by
  apply sparse_of_request (List.mem_of_getElem? row_at) (by decide)
  · change (34865146+23887872*t)%144=10
    omega
  · have no : ¬drops (source row t) (Nat.size (source row t)) (source row t)=true := by
      rintro test
      obtain ⟨i,lim,_,drop⟩ := (OneFamilySparseNeverDrops.drops_iff _ _ _).mp test
      have size : Nat.size (source row t) ≤ r := Nat.size_le.mpr (by omega)
      have gr := TriplingProfile214ThickOriginalS.odd_run_survives r 1 (by decide) i (lim.trans size)
      rw [Nat.mul_one,show 2^r-1=source row t by omega] at gr
      exact (Nat.not_lt_of_ge gr) drop
    cases e : drops (source row t) (Nat.size (source row t)) (source row t) <;> simp_all

/-- Every parameter gives a genuine original sparse parent whose two
forward windows do not meet or return to a smaller original pair in either orientation. -/
theorem progression (m : ℕ) :
    let d:=244+486*m
    ∃ t, let B:=parent row t
      source row t+1=2^(241+486*m) ∧ B+6=2^d ∧ S B ∧ B.log2+1=d ∧
      Barrier B (B.log2+1) := by
  dsimp only
  obtain ⟨t,src⟩ := address m
  let B:=parent row t
  let d:=244+486*m
  have dp : 244 ≤ d := by dsimp [d];omega
  have val : B+6=2^d := by
    rw [show B+6=8*(source row t+1) from coordinates t,src,
      show d=3+(241+486*m) by dsimp [d];omega,pow_add 2 3]
    rfl
  have base : 8 ≤ 2^(d-1) :=
    (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have pow : 2^d=2^(d-1)*2 := by
    conv_lhs => rw [show d=d-1+1 by omega,pow_succ]
  have bp : 0<B := by omega
  have log : B.log2=d-1 := (Nat.log2_eq_iff (by omega : B≠0)).mpr ⟨by omega,by
    rw [show d-1+1=d by omega];omega⟩
  have sz : B.log2+1=d := by omega
  refine ⟨t,src,val,supported src,sz,?_⟩
  change Barrier B (B.log2+1)
  rw [sz]
  exact OriginalReturnClockBarrier.full bp dp (by decide : Odd (1:ℕ)) (by simpa using val)

/-- Both the parent and its obstructed horizon exceed any prescribed cutoffs. -/
theorem cofinal (N H : ℕ) :
    ∃ B, N<B ∧ H<B.log2+1 ∧ S B ∧ Barrier B (B.log2+1) := by
  obtain ⟨t,_,form,sp,sz,wall⟩ := progression (N+H)
  have pw := @Nat.lt_two_pow_self (N+6)
  have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show N+6 ≤ 244+486*(N+H) by omega)
  exact ⟨parent row t,by omega,by omega,sp,wall⟩

open private mag gain shift gain_add low_at gain_one from Collatz.Community.Ledger.OriginalReturnClockBarrier

/-- At the valuation the lower arm is a ternary tower minus one. Its next
two ordinary steps land at the stated quotient whenever the tower is 1 mod 4. -/
theorem lower_exit {B d a : ℕ} (hd : 4 ≤ d) (row : B+6=2^d) (phase : 3^(d-2)=1+4*a) :
    shortcutStep^[d] B+1=3^(d-3) ∧
    shortcutStep^[d+1] B=(3^(d-3)-1)/2 ∧ shortcutStep^[d+2] B=a := by
  have arm := shift (a:=6) (w:=1) (by simpa using row : B+6=2^d*1) d le_rfl
  rw [Nat.sub_self,pow_zero,one_mul,Nat.mul_one] at arm
  have atWall : shortcutStep^[d] B+1=3^(d-3) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [low_at,gain_add,show gain 4 6=3 by decide,show mag^[4] 6=1 by decide,gain_one] at arm
    rw [show 4+s-3=s+1 by omega,pow_succ];omega
  have relation : 3*(shortcutStep^[d] B+1)=1+4*a := by
    rw [atWall,←pow_succ',show d-3+1=d-2 by omega,phase]
  have even : Even (shortcutStep^[d] B) := Nat.even_iff.mpr (by omega)
  have one : shortcutStep^[d+1] B=(shortcutStep^[d] B)/2 := by
    rw [Function.iterate_succ_apply',shortcutStep,ite_eq_left even]
  have odd : ¬Even ((shortcutStep^[d] B)/2) := by rw [Nat.even_iff];omega
  refine ⟨atWall,by omega,?_⟩
  rw [show d+2=(d+1)+1 by omega,Function.iterate_succ_apply',one,shortcutStep,ite_eq_right odd]
  omega

private theorem lift_squares (A c k : ℕ) (eqn : A=1+4*c) :
    ∃ v, A^(2^k)=1+4*(2^k*v) := by
  induction k with
  | zero => exact ⟨c,by simpa using eqn⟩
  | succ k ih =>
    obtain ⟨a,ea⟩ := ih
    refine ⟨a+2*(2^k*a^2),?_⟩
    rw [pow_succ 2 k,pow_mul,pow_two,ea]
    ring

private theorem halves (i a : ℕ) : shortcutStep^[i] (2^i*a)=a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply,show 2^(i+1)*a=2*(2^i*a) by ring,
      shortcutStep,ite_eq_left (show Even (2*(2^i*a)) from ⟨2^i*a,by ring⟩),
      show 2*(2^i*a)/2=2^i*a by omega,ih]

private theorem exit_above {B d k z : ℕ} (ed : d=2+242*2^k) (row : B+6=2^d)
    (ez : 3^(d-2)=1+4*(2^k*z)) : B<z := by
  let n:=121*2^k
  have growth := @Nat.lt_two_pow_self k
  have hn : k+5 ≤ n := by dsimp [n];omega
  have dh : d=2+2*n := by dsimp [n];omega
  have pw : 2^(d+k+3) ≤ 3^(d-2) := calc
    _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
    _ = (8:ℕ)^n := pow_mul (2:ℕ) 3 n
    _ ≤ (9:ℕ)^n := Nat.pow_le_pow_left (by decide) n
    _ = 3^(2*n) := (pow_mul (3:ℕ) 2 n).symm
    _ = _ := by rw [show d-2=2*n by omega]
  rw [show 2^(d+k+3)=8*(2^k*2^d) by rw [pow_add,pow_add];ring,ez] at pw
  by_contra! le
  have h := Nat.mul_lt_mul_of_pos_left (show z<2^d by omega) (by positivity : 0<2^k)
  omega

/-- Arbitrarily long runs of ordinary halvings begin two steps beyond the
physical horizon on this same sparse family. Even their terminal value
still exceeds the original parent. -/
theorem post_wall (h : ℕ) :
    let k:=162*(h+1)
    ∃ t m z, let d:=244+486*m; let B:=parent row t
      0<z ∧ B<z ∧ h ≤ k ∧ d=2+242*2^k ∧ B.log2+1=d ∧ S B ∧ Barrier B d ∧
      ∀ t' ≤ k, shortcutStep^[d+2+t'] B=2^(k-t')*z := by
  let k:=162*(h+1)
  have per := (show 2^162≡1 [MOD 243] by decide +kernel).pow (h+1)
  rw [one_pow,←pow_mul] at per
  change 2^k≡1 [MOD 243] at per
  obtain ⟨s,es⟩ := (Nat.modEq_iff_exists_eq_add
    (Nat.succ_le_of_lt (by positivity : 0<2^k))).mp per.symm
  let m:=121*s
  let d:=244+486*m
  have ed : d=2+242*2^k := by dsimp [d,m];omega
  obtain ⟨t,_,roweq,sp,sz,wall⟩ := progression m
  let B:=parent row t
  change B+6=2^d at roweq
  change B.log2+1=d at sz
  change Barrier B (B.log2+1) at wall
  rw [sz] at wall
  obtain ⟨z,ez⟩ := lift_squares (3^242) ((3^242-1)/4) k (by decide +kernel)
  rw [←pow_mul,show 242*2^k=d-2 by omega] at ez
  have high : 3 ≤ 3^(d-2) := (by decide : 3 ≤ 3^1).trans
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by dsimp [d];omega))
  have zp : 0<z := by
    by_contra! e
    have zero : z=0 := by omega
    rw [zero] at ez
    simp only [Nat.mul_zero,Nat.add_zero] at ez
    omega
  have fin := (lower_exit (show 4 ≤ d by dsimp [d];omega) roweq ez).2.2
  refine ⟨t,m,z,zp,exit_above ed roweq ez,by omega,ed,sz,sp,wall,?_⟩
  intro j bound
  change shortcutStep^[d+2+j] B=2^(k-j)*z
  rw [Nat.add_comm (d+2) j,Function.iterate_add_apply,fin]
  rw [show 2^k*z=2^j*(2^(k-j)*z) by rw [←Nat.mul_assoc,←pow_add,show j+(k-j)=k by omega]]
  exact halves j _

end CollatzConjecture.SparseReturnClockBarrier
