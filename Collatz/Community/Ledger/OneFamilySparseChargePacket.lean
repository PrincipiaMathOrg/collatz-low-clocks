import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseChargePacket
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)

structure Charge where
  h : ℕ
  a : ℕ
  ol : ℕ
  ou : ℕ
  m : ℕ
  t : ℕ

def x0 (c : Charge) := 1459+4096*c.t
def xs (c : Charge) := 4096*3^c.m
def b0 (c : Charge) := 154+432*c.t
def bs (c : Charge) := 432*3^c.m
def buyer (c : Charge) (j : ℕ) := b0 c+bs c*j
def q0 (c : Charge) := (2^c.h*x0 c-c.a)/3^c.m
def start (c : Charge) (amp o : ℕ) := 2^(c.m-o)*amp*q0 c-1
def stride (c : Charge) (amp o : ℕ) := 2^(c.m-o)*amp*2^c.h*4096
def ticks (c : Charge) (o : ℕ) := c.h+(c.m-o)
def head (c : Charge) (amp o j : ℕ) := start c amp o+stride c amp o*j

def HeadCheck (c : Charge) (amp o target : ℕ) : Prop :=
  0<start c amp o ∧ 196609*start c amp o≤b0 c ∧ 196609*stride c amp o≤bs c ∧
  2^(ticks c o) ∣ stride c amp o ∧
  (shortcutStep^[ticks c o] (start c amp o),
    shortcutSlope (ticks c o) (start c amp o) * (stride c amp o/2^(ticks c o)))
    = (target,amp*xs c)

def Valid (c : Charge) : Prop :=
  c.t<3^c.m ∧ 2^c.h*x0 c=c.a+3^c.m*q0 c ∧
  HeadCheck c 1 c.ol (x0 c) ∧ HeadCheck c 9 c.ou (9*x0 c-1)

instance (c : Charge) : Decidable (Valid c) := by unfold Valid HeadCheck;infer_instance

private theorem affine (h a s t : ℕ) (dv : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*t := by
  obtain ⟨r,rfl⟩ := dv
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem target (c : Charge) (amp o base j : ℕ) (test : HeadCheck c amp o base) :
    shortcutStep^[ticks c o] (head c amp o j)=base+(amp*xs c)*j ∧
    0<head c amp o j ∧ 196609*head c amp o j≤buyer c j := by
  obtain ⟨pos,price,slope,dvd,read⟩ := test
  refine ⟨?_,?_,?_⟩
  · unfold head
    rw [affine _ _ _ _ dvd]
    exact congrArg (fun p : ℕ × ℕ => p.1+p.2*j) read
  · unfold head;omega
  · unfold head buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add price (Nat.mul_le_mul_right j slope)

private theorem route (h a s b d j : ℕ) (dv : 2^h ∣ s)
    (read : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h))=(b,d)) :
    shortcutStep^[h] (a+s*j)=b+d*j := by
  rw [affine _ _ _ _ dv]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*j) read

private theorem receiver (t : ℕ) :
    shortcutStep^[8] (1459+4096*t)=154+432*t ∧
    shortcutStep^[11] (13130+36864*t)=shortcutStep^[3] (1385+3888*t) := by
  constructor
  · exact route 8 _ _ _ _ t (by decide) (by decide +kernel)
  · rw [route 11 13130 36864 1559 4374 t (by decide) (by decide +kernel),
      route 3 1385 3888 1559 4374 t (by decide) (by decide +kernel)]

private theorem labels {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0,_ => Iff.rfl
  | h+1,n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem of_sources (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {c : Charge}
    (ok : Valid c) (j b : ℕ) (below : TriplingAgreementBelowWith V P b) (fund : buyer c j≤V b) :
    (P (buyer c j) ↔ P 1) ∧ (P (9*buyer c j-1) ↔ P 1) := by
  obtain ⟨_,_,cl,cu⟩ := ok
  obtain ⟨hl,pl,fl⟩ := target c 1 c.ol _ j cl
  obtain ⟨hu,pu,fu⟩ := target c 9 c.ou _ j cu
  let t := c.t+3^c.m*j
  have beq : buyer c j=154+432*t := by unfold buyer b0 bs;dsimp [t];ring
  have leq : x0 c+(1*xs c)*j =1459+4096*t := by unfold x0 xs;dsimp [t];ring
  have ueq : 9*x0 c-1+(9*xs c)*j =13130+36864*t := by
    unfold x0 xs;dsimp [t]
    rw [show 9*(1459+4096*c.t)-1=13130+36864*c.t by omega]
    ring
  have L := labels inv (ticks c c.ol) (head c 1 c.ol j)
  have U := labels inv (ticks c c.ou) (head c 9 c.ou j)
  rw [hl,leq] at L
  rw [hu,ueq] at U
  obtain ⟨r0,r1⟩ := receiver t
  have rl := labels inv 8 (1459+4096*t)
  have ru := labels inv 11 (13130+36864*t)
  rw [r0,←beq] at rl
  rw [r1] at ru
  have bu : 9*buyer c j-1 =1385+3888*t := by rw [beq];omega
  have low := TriplingOneFamilySparseRequests.interval source bounds inv below pl (fl.trans fund)
  have high := TriplingOneFamilySparseRequests.interval source bounds inv below pu (fu.trans fund)
  exact ⟨(L.trans rl).symm.trans low,
    (labels inv 3 _).trans (by rw [bu];exact (U.trans ru).symm.trans high)⟩

theorem paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {c : Charge}
    (ok : Valid c) (j : ℕ) (below : TriplingAgreementBelowWith V P (buyer c j)) :
    (P (buyer c j) ↔ P 1) ∧ (P (9*buyer c j-1) ↔ P 1) :=
  of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv ok j _ below (by
      unfold V TriplingOneFamilySparseRequests.rank
      split <;> omega)

theorem residual_iff : StepOn Residual4 ↔
    StepOn (fun b => Residual4 b ∧ ∀ c j, Valid c → b≠buyer c j) := by
  constructor
  · intro all P inv c pos guard req below
    exact all P inv c pos guard req.1 below
  · intro outside P inv b pos guard req below
    by_cases hit : ∃ c j, Valid c ∧ b=buyer c j
    · obtain ⟨c,j,ok,rfl⟩ := hit
      obtain ⟨l,u⟩ := paid inv ok j below
      exact l.trans u.symm
    · exact outside P inv b pos guard ⟨req,fun c j ok eq => hit ⟨c,j,ok,eq⟩⟩ below

def oneEighth : Charge := ⟨3,1,2,2,43,157927584563442292138⟩

theorem oneEighth_valid : Valid oneEighth := by decide +kernel

theorem oneEighth_class {v : ℕ} (hv : v%3^44=473782753690326876415) :
    10+144*v=buyer oneEighth (v/3^44) := by
  dsimp [buyer,b0,bs,oneEighth]
  have restore := Nat.mod_add_div v (3^44)
  rw [hv] at restore
  omega

theorem oneEighth_wallet {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {v : ℕ}
    (hv : v%3^44=473782753690326876415) (below : TriplingAgreementBelowWith V P (10+144*v)) :
    (P (10+144*v) ↔ P 1) ∧ (P (9*(10+144*v)-1) ↔ P 1) := by
  rw [oneEighth_class hv] at below ⊢
  exact paid inv oneEighth_valid _ below

end CollatzConjecture.OneFamilySparseChargePacket
