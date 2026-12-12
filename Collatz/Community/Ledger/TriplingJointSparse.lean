import Collatz.Community.Ledger.TriplingJointExit
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TriplingSparseWitness
import Collatz.Community.Ledger.TriplingSparseMergeDescents
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.TriplingJointSparse
open Function TriplingMersenneArithmetic TriplingMersenneSupport
open TriplingJointExit TriplingMersenneIndexPrecision TriplingOneFamilySparseRequests
open TriplingSparseWitness TriplingSparseMergeDescents

set_option maxHeartbeats 1500000

private theorem no_drop (n f x : ℕ) (h : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    drops n f x = false := by
  have hx : n ≤ x := h 0 (Nat.zero_le _)
  cases f with
  | zero => simp [drops,Nat.not_lt.mpr hx]
  | succ f =>
    have tail : ∀ i ≤ f, n ≤ shortcutStep^[i] (shortcutStep x) := by
      intro i hi
      rw [← iterate_succ_apply]
      exact h _ (by omega)
    simp [drops,Nat.not_lt.mpr hx,no_drop n f _ tail]

theorem survives (J m : ℕ) (pos : 0 < m) (bound : 2*m ≤ J) :
    let n := 2^J*m-1
    drops n (Nat.size n) n = false := by
  let n := 2^J*m-1
  apply no_drop
  intro i hi
  change n ≤ shortcutStep^[i] n
  change i ≤ n.size at hi
  have size : n.size ≤ J+m := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity))
  by_cases early : i ≤ J
  · dsimp only [n]
    rw [tower_prefix _ _ _ early pos]
    have cmp := Nat.mul_le_mul_right (2^(J-i)*m) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) i)
    rw [←mul_assoc,←pow_add,show i+(J-i)=J by omega] at cmp
    omega
  let d := i-J
  have eq : i=d+J := by dsimp [d]; omega
  rw [eq, iterate_add_apply,show n=2^J*m-1 by rfl,tower _ _ pos]
  have h : 2^d * 2^J ≤ 3^J := by
    have pp := Nat.pow_le_pow_left (show (2:ℕ)^3 ≤ 3^2 by decide) d
    rw [←pow_mul,←pow_mul] at pp
    calc
      _ = 2^(3*d)*2^(J-2*d) := by rw [←pow_add,←pow_add]; congr 1; omega
      _ ≤ 3^(2*d)*3^(J-2*d) := Nat.mul_le_mul pp (Nat.pow_le_pow_left (by decide) _)
      _ = 3^J := by rw [←pow_add]; congr 1; omega
  have cmp := Nat.mul_le_mul_right m h
  rw [mul_assoc] at cmp
  have loss := half_bound d (3^J*m-1)
  have lt : 2^d*(2^J*m-1) < 2^d*(2^J*m) := Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt (by positivity) (by decide)) (by positivity)
  exact Nat.le_of_mul_le_mul_left (by omega : 2^d*(2^J*m-1) ≤ 2^d*shortcutStep^[d] (3^J*m-1)) (by positivity)

def buyer (j m : ℕ) := (32*(2^(exponent j)*m)-34)/3

theorem member (j m : ℕ) (hm : m%27=1) (bound : 2*m ≤ exponent j) :
    S (buyer j m) ∧ 3*buyer j m+34=32*(2^(exponent j)*m) := by
  obtain ⟨t,_,ht⟩ := request_coordinates j
  have e : 2^(exponent j)=12800+6912*t := by omega
  let z := t + 50*(m/27)+27*t*(m/27)
  have x : 2^(exponent j)*m = 12800+6912*z := by
    rw [e]
    conv_lhs => rhs; rw [show m=1+27*(m/27) by omega]
    dsimp [z]
    ring
  have bp : buyer j m = parent mersenneRay z := by
    change (32*(2^(exponent j)*m)-34)/3=136522+73728*z
    omega
  constructor
  · unfold S
    rw [bp]
    apply sparse_of_request (List.mem_of_getElem? request_at_one) (by decide)
    · change (136522+73728*z)%144=10
      omega
    · rw [show source mersenneRay z = 2^(exponent j)*m-1 by
            change 12799+6912*z = _; omega]
      exact survives _ _ (by omega) bound
  · rw [bp]
    change 3*(136522+73728*z)+34=_
    omega

theorem exits {B L m : ℕ} (pos : 0 < m) (shape : 3*B+34=8192*(2^L*m)) :
    shortcutStep^[L+13] B=27*(3^(L+5)*m)-1 ∧
    shortcutStep^[L+13] (9*B-1)=3^(L+5)*m-1 := by
  have p : 0 < 2^L*m := by positivity
  have lower : shortcutStep^[5] B = 2^(L+8)*m-1 := by
    have e : 2^(L+8)*m=256*(2^L*m) := by rw [pow_add]; ring
    rw [show B=10+2^5*(B/32) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 10=1 by decide,show shortcutSlope 5 10=3 by decide,e]
    omega
  have upper : shortcutStep^[13] (9*B-1)=2^L*(243*m)-1 := by
    rw [show 9*B-1=8089+2^13*(3*(2^L*m)-1) by omega,shortcutIterate_add_pow,
        show shortcutStep^[13] 8089=80 by decide, show shortcutSlope 13 8089=81 by decide,
        show 2^L*(243*m)=243*(2^L*m) by ring]
    omega
  constructor
  · rw [show L+13=(L+8)+5 by omega,iterate_add_apply,lower,tower _ _ pos,
        show 3^(L+8)*m=27*(3^(L+5)*m) by rw [show L+8=(L+5)+3 by omega,pow_add]; ring]
  · rw [iterate_add_apply, upper,tower _ _ (by positivity),
        show 3^L*(243*m)=3^(L+5)*m by rw [pow_add]; ring]

def Receipt (j m t : ℕ) : Prop :=
  let B := buyer j m
  let c := exponent j + 5
  S B ∧ 3*B+34=32*(2^(exponent j)*m) ∧
  (∀ i ≤ c, shortcutStep^[i] B ≠ shortcutStep^[i] (9*B-1)) ∧
  shortcutStep^[t+c] B = shortcutStep^[t+c] (9*B-1)

theorem receipt {j m t : ℕ} (hm : m%27=1) (bound : 2*m ≤ exponent j)
    (hit : Hit t (centerPower j) m) : Receipt j m t := by
  obtain ⟨mem,eq⟩ := member j m hm bound
  let L := 245+4374*j
  have form : exponent j = L+8 := by dsimp [L,exponent]; omega
  have shape : 3*buyer j m+34=8192*(2^L*m) := by rw [eq,form,pow_add]; ring
  have e := exits (by omega : 0 < m) shape
  have ce : centerPower j = 3^(L+5) := by
    unfold centerPower; congr 1; dsimp [L]; omega
  rw [← ce, show L+13=exponent j+5 by omega] at e
  obtain ⟨l,r⟩ := e
  refine ⟨mem,eq,?_,?_⟩
  · intro i hi h
    have neq : shortcutStep^[exponent j+5] (buyer j m) ≠
        shortcutStep^[exponent j+5] (9*buyer j m-1) := by
      have mp : 0 < m := by omega
      have cp : 0 < centerPower j*m := by unfold centerPower; positivity
      rw [l,r]
      omega
    apply neq
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd,add_comm i d,iterate_add_apply,iterate_add_apply,h]
  · rw [iterate_add_apply _ t,iterate_add_apply _ t,l,r]
    unfold Hit at hit
    exact hit.symm

theorem Receipt.pay {j m t : ℕ} (r : Receipt j m t) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) : Q P (buyer j m) :=
  Q_of_arm_merge hp r.2.2.2

/-- One shared progression, arbitrary finite list, one common clock at each index.
Every member is on the actual paper list and has no synchronous meeting by J+5. -/
theorem uniform (ms : List ℕ) (adm : ∀ m ∈ ms, m%27=1)
    (a M N : ℕ) (pM : 0 < M) :
    ∃ b D t : ℕ, 0 < D ∧ ∀ z : ℕ,
      let j := b+D*z
      N ≤ j ∧ j ≡ a [MOD M] ∧ ∀ m ∈ ms, Receipt j m t := by
  obtain ⟨b,D,t,p,h⟩ := indices ms (fun m hm => by have := adm m hm; omega) a M
    (N+2*ms.sum) pM
  refine ⟨b,D,t,p,fun z => ?_⟩
  obtain ⟨le,md,all⟩ := h z
  refine ⟨by omega,md,fun m hm => receipt (adm m hm) ?_ (all m hm)⟩
  have mm : m ≤ ms.sum := List.single_le_sum (fun x _ => Nat.zero_le x) m hm
  unfold exponent
  omega

/-- The precise part removed from the sparse induction. -/
def Paid (B : ℕ) : Prop :=
  ∃ j m t, B = buyer j m ∧ m%27=1 ∧ 2*m ≤ exponent j ∧ Hit t (centerPower j) m

theorem paid {B : ℕ} (h : Paid B) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    S B ∧ Q P B := by
  obtain ⟨j,m,t,rfl,hm,le,hit⟩ := h
  have r := receipt hm le hit
  exact ⟨r.1,r.pay hp⟩

/-- No transfer between ranks. This works inside any previous residual
at OneFamilyChainEndToEnd.V, retaining every earlier exclusion. -/
theorem cut (R : ℕ → Prop) :
    OneFamilyResidual.StepOn R ↔ OneFamilyResidual.StepOn (fun B => R B ∧ ¬ Paid B) := by
  constructor
  · intro all P hp B pos mem ok below
    exact all P hp B pos mem ok.1 below
  intro rest P hp B pos mem ok below
  by_cases h : Paid B
  · exact (paid h hp).2
  · exact rest P hp B pos mem ⟨ok,h⟩ below

theorem reduction :
    (∀ n, 0 < n → ReachesOne n) ↔
      OneFamilyResidual.StepOn (fun B => TriplingFullHorizonResidual.Residual4 B ∧ ¬ Paid B) :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans (cut _)

#print axioms uniform
#print axioms paid
#print axioms reduction
end CollatzConjecture.TriplingJointSparse
