import Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn

/-! # Binary reductions after the factors of nine are spent

Only the binary address of the input is fixed. The first smaller
index receives all seven trajectories. The second receives all five
tower trajectories and the original upper trajectory. Its displacement
is three parts in 65536 of the parent's displacement.
-/
namespace CollatzConjecture.OriginalCenteredBinaryPartners

open Function OriginalCenteredPairAndTowerReturn
open OriginalOddForwardTransfer (At Unmerged)
open OriginalSinglePairReduction (Invariant)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private tail from Collatz.Community.Ledger.OriginalCenteredPairAndTowerReturn
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 350000

def ray (j m c t : ℕ) := 2^j*m*t-c
abbrev source (w : ℕ) := ray 73 1 266678 w
abbrev common (w : ℕ) := ray 65 1 1488 w
abbrev tower (w : ℕ) := ray 57 3 22 w

private theorem affine (a : Arm) {j m c : ℕ} (room : c<2^j*m) (t : ℕ) :
    tip a (ray j m c (1+t))=tip a (ray j m c 1)+2^j*(m*(weight a*t)) := by
  have value : ray j m c (1+t)=ray j m c 1+(2^j*m)*t := by
    unfold ray;rw [Nat.mul_add,Nat.mul_one];omega
  have pos : 0 < ray j m c 1 := by unfold ray;rw [Nat.mul_one];omega
  have paid : offset a ≤ weight a*ray j m c 1 := by
    cases a <;> dsimp only [weight,offset] <;> omega
  rw [value];unfold tip
  rw [Nat.mul_add,show weight a*(2^j*m*t)=2^j*(m*(weight a*t)) by ring]
  omega

private theorem lift {p q m n c d w : ℕ} {a : Arm} (wp : 0<w)
    (left : c<2^p*m) (right : d<2^q*n)
    (constant : T^[p] (tip a (ray p m c 1))=T^[q] (tip a (ray q n d 1)))
    (slope : shortcutSlope p (tip a (ray p m c 1))*m=shortcutSlope q (tip a (ray q n d 1))*n) :
    T^[p] (tip a (ray p m c w))=T^[q] (tip a (ray q n d w)) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le wp
  rw [affine a left,affine a right,shortcutIterate_add_pow,shortcutIterate_add_pow,constant]
  apply Nat.add_left_cancel_iff.mpr
  simpa only [Nat.mul_assoc] using congrArg (fun z : ℕ => z*(weight a*t)) slope

/-- A 256-fold change of displacement on every ordinary arm. -/
theorem seven {w : ℕ} (wp : 0<w) (a : Arm) :
    T^[73] (tip a (source w))=T^[65] (tip a (common w)) := by
  exact lift (p:=73) (q:=65) (m:=1) (n:=1) (c:=266678) (d:=1488) (a:=a) wp
    (by decide) (by decide) (by cases a <;> decide +kernel) (by cases a <;> decide +kernel)

/-- A second return on the entire tower, including every adjacent comparison. -/
theorem six {w : ℕ} (wp : 0<w) (a : Arm) (useArm : a≠.original) :
    T^[73] (tip a (source w))=T^[57] (tip a (tower w)) := by
  apply lift (p:=73) (q:=57) (m:=1) (n:=3) (c:=266678) (d:=22) (a:=a) wp (by decide) (by decide)
  all_goals cases a <;> first | exact (useArm rfl).elim | decide +kernel

def Links (u v p q : ℕ) : Prop :=
  T^[p] (4*u-1)=T^[q] (4*v-1) ∧ T^[p] (64*u-1)=T^[q] (64*v-1)

theorem Links.forward {u v p q : ℕ} (links : Links u v p q) {P : ℕ→Prop} (inv : Invariant P) :
    At P u ↔ At P v := imp_congr (of_meet inv ⟨_,_,links.1⟩) (of_meet inv ⟨_,_,links.2⟩)

theorem Links.unmerged {u v p q : ℕ} (links : Links u v p q) : Unmerged u ↔ Unmerged v := by
  rw [tail u p,tail v q,links.1,links.2]

theorem direct {w : ℕ} (wp : 0<w) : Links (source w) (tower w) 73 57 :=
  ⟨six wp .lower (by decide),six wp .upper (by decide)⟩

/-- A three-to-two step before the binary return reaches the same child.
The original index may already have left the integer-centered class. -/
theorem pulled {q w : ℕ} (wp : 0<w) (qp : 0<q) (eqn : source w=3*q) :
    Links (2*q) (tower w) 74 57 := by
  have step {a : ℕ} (ap : 0<a) : T (a*(2*q)-1)=a*(3*q)-1 := by
    have h : 0<a*q := Nat.mul_pos ap qp
    have form : a*(2*q)=2*(a*q) := by ring
    rw [form,show 2*(a*q)-1=2*(a*q-1)+1 by omega]
    unfold shortcutStep
    rw [ite_eq_right (by rw [Nat.even_iff];omega)]
    rw [show a*(3*q)=3*(a*q) by ring]
    omega
  have d:=direct wp
  have move (a : ℕ) (ap : 0<a) :
      T^[74] (a*(2*q)-1)=T^[73] (a*source w-1) := by
    calc
      _ = T^[73] (T (a*(2*q)-1)) := iterate_succ_apply T 73 _
      _ = _ := congrArg (T^[73]) ((step ap).trans (by rw [eqn]))
  exact ⟨(move 4 (by decide)).trans d.1,(move 64 (by decide)).trans d.2⟩

private theorem positive_ray {A c w : ℕ} (base : c<A) (wp : 0<w) : 0<A*w-c :=
  Nat.sub_pos_of_lt (base.trans_le (Nat.le_mul_of_pos_right _ wp))

private theorem price {A B c d k l w : ℕ} (wp : 0<w) (a : c≤A) (b : d≤B)
    (base : k*(B-d)<l*(A-c)) (slope : k*B≤l*A) : k*(B*w-d)<l*(A*w-c) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le wp
  have expand {v f : ℕ} (paid : f≤v) : v*(1+t)-f=(v-f)+v*t := by
    rw [Nat.mul_add,Nat.mul_one];omega
  rw [expand a,expand b]
  simp only [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ slope)

theorem cheaper {w : ℕ} (wp : 0<w) :
    0<tower w ∧ 21845*tower w<source w ∧ 0<common w ∧ common w<source w := by
  refine ⟨positive_ray (by decide) wp,?_,positive_ray (by decide) wp,?_⟩
  · exact (Nat.one_mul (source w)) ▸ price (A:=2^73*1) (B:=2^57*3) (c:=266678)
      (d:=22) (k:=21845) (l:=1) wp (by decide) (by decide) (by decide) (by decide)
  · dsimp only [source,common,ray]
    simpa only [Nat.one_mul] using price (A:=2^73*1) (B:=2^65*1) (c:=266678)
      (d:=1488) (k:=1) (l:=1) wp (by decide) (by decide) (by decide) (by decide)

theorem pulled_cheaper {q w : ℕ} (wp : 0<w) (eqn : source w=3*q) :
    14563*tower w<2*q := by
  have strong : (3*14563)*tower w<2*source w :=
    price (A:=2^73*1) (B:=2^57*3) (c:=266678) (d:=22) wp
      (by decide) (by decide) (by decide) (by decide)
  rw [Nat.mul_assoc,eqn,Nat.mul_left_comm 2 3 q] at strong
  exact Nat.lt_of_mul_lt_mul_left strong

#print axioms seven
#print axioms six
#print axioms pulled
end CollatzConjecture.OriginalCenteredBinaryPartners
