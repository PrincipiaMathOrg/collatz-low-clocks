import Collatz.Community.Ledger.OriginalOddForwardTransfer
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # The same smaller index for the original pair and the directed tower pairs

Replacing nine copies of the displacement from -266678 by eight gives
a return of three steps on all seven physical trajectories. The return
composes for every length. After 128 repetitions the smaller index is
strictly earlier even at the original paper rank.
-/
namespace CollatzConjecture.OriginalCenteredPairAndTowerReturn

open Function
open OriginalSinglePairReduction (Invariant Coupled Q)
open OriginalOddForwardTransfer (Unmerged At)
open OneFamilyChainEndToEnd (V)
open OriginalSignedWallIterationTariff (tariff)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 350000

inductive Arm | original | originalUpper | lower | adjacent | sixteen | thirtyTwo | upper
  deriving DecidableEq

def weight : Arm → ℕ
  | .original => 1 | .originalUpper => 9 | .lower => 4 | .adjacent => 8
  | .sixteen => 16 | .thirtyTwo => 32 | .upper => 64

def offset : Arm → ℕ
  | .original => 0 | _ => 1

def tip (a : Arm) (v : ℕ) := weight a*v-offset a
abbrev stride : ℕ := 2^73
abbrev center : ℕ := 266678
def label (q w : ℕ) := q*stride*w-center

def Return (B C lag : ℕ) : Prop :=
  ∀ a, T^[73] (tip a B)=T^[73+lag] (tip a C)

private theorem table (a : Arm) :
    T^[73] (tip a (label 9 1))=T^[76] (tip a (label 8 1)) ∧
    shortcutSlope 73 (tip a (label 9 1))*9=shortcutSlope 76 (tip a (label 8 1)) := by
  cases a <;> decide +kernel

private theorem affine (a : Arm) {q : ℕ} (qp : 0 < q) (t : ℕ) :
    tip a (label q (1+t))=tip a (label q 1)+q*stride*(weight a*t) := by
  have large : center+1 ≤ q*stride :=
    (by decide : center+1 ≤ stride).trans (Nat.le_mul_of_pos_left _ qp)
  have exactLabel : label q (1+t)=label q 1+(q*stride)*t := by
    unfold label; rw [Nat.mul_add,Nat.mul_one]; omega
  have enough : offset a ≤ weight a*label q 1 := by
    have pos : 0 < label q 1 := by unfold label;rw [Nat.mul_one];omega
    cases a <;> dsimp only [weight,offset] <;> omega
  rw [exactLabel]
  unfold tip
  rw [Nat.mul_add,show weight a*(q*stride*t)=q*stride*(weight a*t) by ring]
  omega

/-- A single three-step return, at fixed clocks for every one of the seven arms. -/
theorem one {w : ℕ} (wp : 0 < w) : Return (label 9 w) (label 8 w) 3 := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le wp
  intro a
  have co:=congrArg (fun z : ℕ => z*(weight a*t)) (table a).2
  rw [affine a (by decide : 0 < 9),affine a (by decide : 0 < 8),
    show 9*stride*(weight a*t)=2^73*(9*(weight a*t)) by ring,
    show 8*stride*(weight a*t)=2^76*(weight a*t) by rfl,
    shortcutIterate_add_pow,shortcutIterate_add_pow,(table a).1]
  apply Nat.add_left_cancel_iff.mpr
  simpa only [Nat.mul_assoc] using co

theorem Return.trans {B C D l m : ℕ} (a : Return B C l) (b : Return C D m) :
    Return B D (l+m) := by
  intro s
  rw [a s,show 73+l=l+73 by omega,show 73+(l+m)=l+(73+m) by omega,
    iterate_add_apply T l 73,iterate_add_apply T l (73+m),b s]

private theorem combine (a b w : ℕ) : label (a*b) w=label a (b*w) := by
  have scale : (a*b)*stride*w=a*stride*(b*w) := by ring
  exact congrArg (fun z : ℕ => z-center) scale

/-- The lag is exactly three times the number of factors of nine traded for eight. -/
theorem power (n : ℕ) {w : ℕ} (wp : 0 < w) : Return (label (9^n) w) (label (8^n) w) (3*n) := by
  induction n generalizing w with
  | zero => exact fun _ => rfl
  | succ n ih =>
    have first:=one (Nat.mul_pos (pow_pos (by decide : 0 < 9) n) wp)
    have next:=ih (Nat.mul_pos (by decide : 0 < 8) wp)
    rw [←combine 9 (9^n) w,←combine 8 (9^n) w,Nat.mul_comm 8 (9^n),combine (9^n) 8 w] at first
    have both:=first.trans next
    simpa only [←combine,pow_succ,Nat.mul_comm 9 (9^n),Nat.mul_add,Nat.mul_one,
      Nat.add_comm 3 (3*n)] using both

theorem Return.labels {B C l : ℕ} (h : Return B C l) {P : ℕ→Prop} (inv : Invariant P)
    (a : Arm) : P (tip a B) ↔ P (tip a C) := of_meet inv ⟨_,_,h a⟩

theorem Return.original {B C l : ℕ} (h : Return B C l) : Coupled B C := by
  have low:=h .original
  simp only [tip,weight,offset,Nat.one_mul,Nat.sub_zero] at low
  exact .inl ⟨⟨_,_,low⟩,⟨_,_,h .originalUpper⟩⟩

theorem Return.forward {B C l : ℕ} (h : Return B C l) {P : ℕ→Prop} (inv : Invariant P) :
    At P B ↔ At P C := imp_congr (h.labels inv .lower) (h.labels inv .upper)

theorem Return.adjacent {B C l : ℕ} (h : Return B C l) {P : ℕ→Prop} (inv : Invariant P) :
    (P (4*B-1) → P (8*B-1)) ↔ (P (4*C-1) → P (8*C-1)) :=
  imp_congr (h.labels inv .lower) (h.labels inv .adjacent)

private theorem tail (u d : ℕ) : Unmerged u ↔
    ∀ t, T^[t+2] (T^[d] (4*u-1))≠T^[t+6] (T^[d] (64*u-1)) := by
  constructor
  · intro h t eqn
    rw [←iterate_add_apply,←iterate_add_apply,
      show t+2+d=(t+d)+2 by omega,show t+6+d=(t+d)+6 by omega] at eqn
    exact h (t+d) eqn
  · intro h t eqn
    apply h t
    rw [←iterate_add_apply,←iterate_add_apply,
      Nat.add_comm (t+2) d,Nat.add_comm (t+6) d,iterate_add_apply T d (t+2),iterate_add_apply T d (t+6)]
    exact congrArg (T^[d]) eqn

theorem Return.unmerged {B C l : ℕ} (h : Return B C l) : Unmerged B ↔ Unmerged C := by
  rw [tail B 73,tail C (73+l)]
  have lo : T^[73] (4*B-1)=T^[73+l] (4*C-1) := h .lower
  have hi : T^[73] (64*B-1)=T^[73+l] (64*C-1) := h .upper
  rw [lo,hi]

theorem positive {q w : ℕ} (qp : 0<q) (wp : 0<w) : 0<label q w := by
  have big : center<q*stride*w :=
    (by decide : center<stride).trans_le ((Nat.le_mul_of_pos_left _ qp).trans (Nat.le_mul_of_pos_right _ wp))
  unfold label;omega

theorem profile {q w : ℕ} (qp : 0<q) (wp : 0<w) (nine : 9∣w) : label q w%144=10 := by
  obtain ⟨k,rfl⟩:=nine
  have pos:=positive qp wp
  have eqn : q*stride*(9*k)=144*(q*(stride/16)*k) := by ring_nf
  unfold label at pos ⊢
  rw [eqn] at pos ⊢
  dsimp only [center] at pos ⊢
  omega

theorem earlier {n w : ℕ} (enough : 128 ≤ n) (wp : 0 < w) :
    V (label (8^n) w)<V (label (9^n) w) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le enough
  have rate : tariff*8^(128+k)<9^(128+k) := by
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (by decide +kernel : tariff*8^128<9^128) (by positivity)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 8≤9) _))
  have total:=Nat.mul_lt_mul_of_pos_right rate (Nat.mul_pos (by decide : 0<stride) wp)
  have cp:=positive (pow_pos (by decide : 0<8) (128+k)) wp
  have bp:=positive (pow_pos (by decide : 0<9) (128+k)) wp
  dsimp only [label] at cp bp
  have charge : tariff*label (8^(128+k)) w<label (9^(128+k)) w := by
    unfold label;rw [Nat.mul_sub]
    simp only [←Nat.mul_assoc] at total ⊢
    have save : center ≤ tariff*center := Nat.le_mul_of_pos_left _ (by decide : 0<tariff)
    omega
  exact (rank_bounds _).2.trans_lt (charge.trans_le (rank_bounds _).1)

theorem callback {n w : ℕ} (enough : 128 ≤ n) (wp : 0 < w) (nine : 9∣w)
    {P : ℕ→Prop} (inv : Invariant P) (below : TriplingAgreementBelowWith V P (label (9^n) w)) :
    Q P (label (9^n) w) := by
  apply ((power n wp).original.agreement inv).mpr
  have cp:=positive (pow_pos (by decide : 0<8) n) wp
  have cls:=profile (pow_pos (by decide : 0<8) n) wp nine
  exact below _ cp (by omega) (earlier enough wp)

#print axioms power
#print axioms callback
end CollatzConjecture.OriginalCenteredPairAndTowerReturn
