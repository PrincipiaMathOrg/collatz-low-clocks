import Collatz.Community.Ledger.OriginalRelayClockSeparation
import Collatz.Community.Ledger.TowerGradeRotation
import Collatz.Community.Ledger.SparseRow6138Transplant

/-!
# Original sparse inputs with prescribed ordinary relays beyond their bit horizon

Two fixed small cofactors suffice for all finite nonempty relay lists.
Rotating the grade chooses the dyadic address while retaining the literal
paper row and its inclusive survival condition. For any prescribed list
the uniquely optimal pair of independent clocks is attained cofinally.
Its excess over the parent's bit horizon is exact and unbounded.
-/
namespace CollatzConjecture.OriginalSparseRelayHorizons

open RelayTowerWords (Head Hop elapsed Accept)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (parent)
open SparseRow6138Meeting (row)
open TowerClockChart (FirstPair)
open private parent_of_grade from Collatz.Community.Ledger.SparseRow6138Transplant
open private power_gain from Collatz.Community.Ledger.OriginalRelayClockSeparation

def seed : Head → ℕ | .six => 1787 | .seven => 815
def bitOffset : Head → ℕ | .six => 22 | .seven => 20

private theorem low (h : Hop) (xs : List Hop) : 6≤elapsed (h::xs) := by
  obtain ⟨hd,n⟩:=h
  cases hd <;> simp [elapsed,Hop.clock,Head.width] <;> omega

private theorem rotation (h : Hop) (xs : List Hop) :
    ∃ a : Fin (2^(elapsed (h::xs)+2-3)), ∀ m,
      Accept (h::xs) (3^((9+162*m)+2)*seed h.head) ↔
      m ≡ a.val [MOD 2^(elapsed (h::xs)+2-3)] := by
  obtain ⟨r,_,test⟩:=RelayTowerWords.single_class (h::xs)
  have src:=RelayTowerWords.head_residue ((test r).mpr (Nat.ModEq.refl _))
  have phase : r%8=(3^11*seed h.head)%8 := by
    cases e:h.head with
    | six => rw [e] at src;exact src
    | seven => rw [e] at src;exact src
  have odd : Odd (3^11*seed h.head) := by cases h.head <;> decide
  obtain ⟨a,cl⟩:=TowerGradeRotation.exact_class odd phase (elapsed (h::xs)+2)
  refine ⟨a,fun m => ?_⟩
  have eq : 3^((9+162*m)+2)*seed h.head=3^11*seed h.head*(3^162)^m := by
    rw [show (9+162*m)+2=11+162*m by omega,pow_add,pow_mul];ring
  rw [test,eq,cl]

private theorem row_for (h : Head) {m : ℕ} (deep : 21≤9+162*m) :
    ∃ t, 27*parent row t+7282=2^(16+(9+162*m))*seed h := by
  have lift := (show (2:ℕ)^162 ≡ 1 [MOD 243] by decide +kernel).pow m
  rw [one_pow,←pow_mul] at lift
  have base : seed h ≡ 329 [MOD 243] := by cases h <;> decide
  apply parent_of_grade deep (show 0<seed h by cases h <;> decide)
  simpa only [show 9+162*m-9=162*m by omega,one_mul] using lift.mul base

private theorem reserve {g w : ℕ} (deep : 22≤g) (wp : 0<w) (small : w≤2048) :
    2^(Nat.size (w-1))*(2^(g+2)*w-1)≤3^(g+2)*w-1 := by
  have size : Nat.size (w-1)≤11 := Nat.size_le.mpr (by norm_num;omega)
  have cap : 2^(Nat.size (w-1))*2^(g+2)≤3^(g+2) := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show Nat.size (w-1)+(g+2)≤(g+2)+11 by omega)).trans
      (power_gain (by omega))
  have cash:=Nat.mul_le_mul_right w cap
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,←Nat.mul_assoc]
  have p : 0<(2:ℕ)^(Nat.size (w-1)) := by positivity
  omega

private theorem bit_length (h : Head) {B g : ℕ}
    (eqn : 27*B+7282=2^(16+g)*seed h) : B.log2=g+bitOffset h := by
  rw [pow_add (2:ℕ) 16] at eqn
  have p : 1≤(2:ℕ)^g := Nat.succ_le_of_lt (by positivity)
  have nz : B≠0 := by
    intro hz
    subst B
    cases h <;> norm_num [seed] at eqn <;> linarith only [eqn,p]
  apply (Nat.log2_eq_iff nz).mpr
  rw [Nat.add_assoc g (bitOffset h) 1,pow_add (2:ℕ) g (bitOffset h),
    pow_add (2:ℕ) g (bitOffset h+1)]
  constructor <;> cases h <;> norm_num [bitOffset,seed] at eqn ⊢ <;> linarith only [eqn,p]

/-- All the data concern one literal original sparse parent, including
the independent clock square for B and 9B−1 themselves. -/
structure Witness (h : Hop) (xs : List Hop) (m t : ℕ) : Prop where
  sparse : S (parent row t)
  source : TriplingOneFamilySparseRequests.source row t=2^((9+162*m)+2)*seed h.head-1
  row_eq : 27*parent row t+7282=2^(16+(9+162*m))*seed h.head
  bits : (parent row t).log2=(9+162*m)+bitOffset h.head
  relays : Accept (h::xs) (3^((9+162*m)+2)*seed h.head)
  meeting : ∃ z, FirstPair (parent row t) (9*parent row t-1)
    ((9+162*m)+18+elapsed (h::xs)) z
  independent : OriginalRelayClockSeparation.Exact (parent row t) ((9+162*m)+18+elapsed (h::xs))

private theorem witness_of {h : Hop} {xs : List Hop} {m : ℕ} (deep : 4*(elapsed (h::xs)+2)+64≤9+162*m)
    (hit : Accept (h::xs) (3^((9+162*m)+2)*seed h.head)) : ∃ t, Witness h xs m t := by
  let g:=9+162*m
  have odd : Odd (seed h.head) := by cases h.head <;> decide
  have pos : 0<seed h.head := by cases h.head <;> decide
  obtain ⟨t,eqn⟩:=row_for h.head (by omega : 21≤9+162*m)
  have inside:=SparseRow6138Meeting.sparse_of_reserve pos eqn
    (reserve (by omega) pos (by cases h.head <;> decide))
  obtain ⟨z,stop⟩:=IteratedTowerMeetings.direct (by simp) hit
  obtain ⟨f,sq⟩:=OriginalRelayClockSeparation.original odd (by omega) deep eqn stop.adjacent
  have time : (9+162*m)+16+(elapsed (h::xs)+2)=(9+162*m)+18+elapsed (h::xs) := by omega
  rw [time] at f sq
  exact ⟨t,inside,SparseRow6138Meeting.source_coordinate eqn,eqn,bit_length _ eqn,hit,⟨z,f⟩,sq⟩

/-- For each list the permissible grades form one explicit-period class.
All sufficiently high representatives give actual sparse parents. -/
theorem grade_class (h : Hop) (xs : List Hop) :
    ∃ a : Fin (2^(elapsed (h::xs)+2-3)), ∀ m, 4*(elapsed (h::xs)+2)+64≤9+162*m →
      ((∃ t, Witness h xs m t) ↔ m ≡ a.val [MOD 2^(elapsed (h::xs)+2-3)]) := by
  obtain ⟨a,cl⟩:=rotation h xs
  exact ⟨a,fun m deep => ⟨fun ⟨_,w⟩ => (cl m).mp w.relays,fun hm => witness_of deep ((cl m).mpr hm)⟩⟩

/-- The original parents can exceed any prescribed lower bound while the
cofactor, the relay list, and the excess over bit length remain fixed. -/
theorem cofinal (h : Hop) (xs : List Hop) (D : ℕ) :
    ∃ m t, D<parent row t ∧ D < m ∧ Witness h xs m t := by
  let L:=elapsed (h::xs)
  obtain ⟨a,cl⟩:=grade_class h xs
  let M:=(2:ℕ)^(L+2-3)
  let m:=a.val+M*(D+L+10)
  have mp : 0<M := by dsimp only [M];positivity
  have high := Nat.le_mul_of_pos_left (D+L+10) mp
  have dm : D < m := by dsimp only [m];omega
  have deep : 4*(L+2)+64≤9+162*m := by dsimp only [m];omega
  have res : m ≡ a.val [MOD M] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  obtain ⟨t,w⟩:=(cl m deep).mpr res
  have bits:=w.bits
  have hb : D<parent row t := (by omega : D<(parent row t).log2).trans_le (Nat.log2_le_self _)
  exact ⟨m,t,hb,dm,w⟩

/-- A representative from the second period is already high enough for
the original independent-clock theorem. Its bit length is at most
2^(elapsed+11), uniformly over all lists. -/
theorem bounded (h : Hop) (xs : List Hop) :
    ∃ m t, Witness h xs m t ∧ elapsed (h::xs)<parent row t ∧
      (parent row t).log2+1≤2^(elapsed (h::xs)+11) := by
  let q:=elapsed (h::xs)+2
  have ql : 8≤q := by have e:=low h xs;dsimp only [q];omega
  let M:=(2:ℕ)^(q-3)
  have room : q+1≤M := by
    obtain ⟨b,eq⟩:=Nat.exists_eq_add_of_le ql
    have grow:=@Nat.lt_two_pow_self b
    dsimp only [M];rw [eq,show 8+b-3=5+b by omega,pow_add]
    norm_num;omega
  obtain ⟨a,cl⟩:=grade_class h xs
  let m:=a.val+M
  have deep : 4*q+64≤9+162*m := by dsimp only [m];omega
  have res : m ≡ a.val [MOD M] := by
    change (a.val+M)%M=a.val%M
    exact Nat.add_mod_right _ _
  obtain ⟨t,w⟩:=(cl m deep).mpr res
  have bits:=w.bits
  have sb : bitOffset h.head≤22 := by cases h.head <;> decide
  have large : elapsed (h::xs)<parent row t :=
    (show elapsed (h::xs)<(parent row t).log2 by dsimp only [q] at room;dsimp only [m] at bits;omega).trans_le
      (Nat.log2_le_self _)
  have kp : M≤2^q := Nat.pow_le_pow_right (by decide) (by omega)
  have small : m<2*M := by have e:a.val<M:=a.isLt;dsimp only [m];omega
  have pos : 0<(2:ℕ)^q := by positivity
  refine ⟨m,t,w,large,?_⟩
  rw [show elapsed (h::xs)+11=q+9 by rfl,pow_add (2:ℕ) q 9]
  norm_num
  omega

/-- Every positive excess over the literal bit horizon is realized
cofinally on fixed cofactor 1787 and the original paper row 6138. -/
theorem every_excess (n D : ℕ) : ∃ B>D, S B ∧
    OriginalRelayClockSeparation.Exact B ((B.log2+1)+(n+1)) := by
  let h : Hop:=⟨.six,n⟩
  obtain ⟨m,t,high,_,w⟩:=cofinal h [] D
  have bits:=w.bits
  change (parent row t).log2=9+162*m+22 at bits
  have time : 9+162*m+18+elapsed [h]=((parent row t).log2+1)+(n+1) := by
    simp only [h,elapsed,Hop.clock,Head.width];omega
  exact ⟨_,high,w.sparse,time ▸ w.independent⟩

/-- Along genuine sparse inputs the excess is at least log2(bit length)
minus sixteen. The two clocks in the entire closed independent square
meet only at its top corner. -/
theorem logarithmic_excess (n : ℕ) : ∃ B>n, S B ∧
    (B.log2+1).log2≤n+17 ∧ OriginalRelayClockSeparation.Exact B ((B.log2+1)+(n+1)) := by
  let h : Hop:=⟨.six,n⟩
  obtain ⟨m,t,w,gt,cap⟩:=bounded h []
  have bits:=w.bits
  change (parent row t).log2=9+162*m+22 at bits
  have len : elapsed [h]=n+6 := by simp [h,elapsed,Hop.clock,Head.width]
  rw [len] at gt cap
  have size : ((parent row t).log2+1).log2≤n+17 := by
    by_contra! high
    have big : 2^((n+17)+1)≤(parent row t).log2+1 :=
      (Nat.le_log2 (Nat.succ_ne_zero _)).mp high
    rw [pow_succ] at big
    change (parent row t).log2+1≤2^(n+17) at cap
    have pos : 0<(2:ℕ)^(n+17) := by positivity
    omega
  have time : 9+162*m+18+elapsed [h]=((parent row t).log2+1)+(n+1) := by rw [len];omega
  exact ⟨_,by omega,w.sparse,size,time ▸ w.independent⟩

#print axioms grade_class
#print axioms cofinal
#print axioms every_excess
#print axioms logarithmic_excess
end CollatzConjecture.OriginalSparseRelayHorizons
