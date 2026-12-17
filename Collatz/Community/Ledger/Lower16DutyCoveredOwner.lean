import Collatz.Community.Ledger.Lower16OwnerCrossed
import Collatz.Community.Ledger.Lower16DutyPlacement
namespace CollatzConjecture.Lower16DutyCoveredOwner
open Lower16OwnerOldPaid (Cell d)
open Lower16DutyEndpoints (X z)
open Lower16OwnerCrossed (Purchases buy)
open NativeProfileFlow (Ready interior called from127 admitFloor)
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 12000
def chart : Cell:=⟨168466305000096684688,590295810358705651712,163880234299350667353041024902199414578,574226494179083657094444650041108856832,98,124,1⟩
private theorem ready : Ready 421110646307721011 972777519512027136 421110646307721010 972777519512027136 := called .of729_357 .of81_73 0 0 (by decide +kernel) (by decide +kernel) 3718540812 8589934592 421110646307721010 972777519512027136 (by decide +kernel) (by decide +kernel)
theorem source_exit : Purchases chart :=by
  apply buy _ (by decide +kernel)
  intro L t
  have shape : 421110646307721010+972777519512027136*(168466305000096684688+590295810358705651712*t)=163880234299350667353041024902199414578+574226494179083657094444650041108856832*t :=by ring
  have bound:=Lower16OwnerOldPaid.floor_bill ready L (168466305000096684688+590295810358705651712*t)
  rw [shape] at bound
  change Lower16SiblingPrice.stock L (163880234299350667353041024902199414578+574226494179083657094444650041108856832*t)≤1*(163880234299350667353041024902199414578+574226494179083657094444650041108856832*t)
  rw [Nat.one_mul]
  exact bound.le
private theorem index_nonnegative {p r t n : ℤ} (hp : 0≤p) (hr : r<p) (ht : 0≤t)
    (edge : p*n=t-r) : 0≤n :=by
  by_contra! hn
  have neg : n≤ -1 :=by omega
  have bound:=mul_le_mul_of_nonneg_left neg hp
  rw [edge,mul_neg_one] at bound
  omega
private theorem solveIndex {a c p s r v i k t u : ℤ} (pp : 0<p) (hr : r<p)
    (ht : 0≤t) (base : a+s*r=c+p*v) (bez : i*s=1+p*k) (raw : a+s*t=c+p*u) :
    ∃ n : ℕ,t=r+p*n ∧ u=v+s*n :=by
  have diff : p*(u-v)=s*(t-r) :=by linear_combination base-raw
  let n:=i*(u-v)-k*(t-r)
  have edge : p*n=t-r :=by
    calc
      _ = i*(p*(u-v))-(p*k)*(t-r) :=by dsimp [n];ring
      _ = (i*s-p*k)*(t-r) :=by rw [diff];ring
      _ = t-r :=by rw [bez];ring
  have pos:=index_nonnegative pp.le hr ht edge
  have h₂ : p*((u-v)-s*n)=0 :=by linear_combination diff-s*edge
  have h₃:=(mul_eq_zero.mp h₂).resolve_left pp.ne'
  refine ⟨n.toNat,?_,?_⟩
  · rw [Int.toNat_of_nonneg pos]
    linear_combination -edge
  · rw [Int.toNat_of_nonneg pos]
    linear_combination h₃
private theorem addr {t u : ℕ} (hit : X t=1+2^49*u) : ∃ n,t=160661988258454+562949953421312*n ∧ u=1156570960622844005+4052555153018976267*n :=by

  have raw : ( 89603608130323343 : ℤ)+4052555153018976267*(t:ℤ)=1+562949953421312*(u:ℤ) :=by exact_mod_cast (show 89603608130323343+4052555153018976267*t=1+562949953421312*u from hit)
  obtain ⟨n,ht,hu⟩:=solveIndex (r:= 160661988258454) (v:= 1156570960622844005) (i:= 357745154642851) (k:= 2575330117898489068) (by decide) (by decide) (Int.natCast_nonneg _) (by decide +kernel) (by decide +kernel) raw
  exact ⟨n,by exact_mod_cast ht,by exact_mod_cast hu⟩
theorem branch {t v : ℕ} (eq : X t=1+2^49*v) : ∃ n,z t=Lower16OwnerOldPaid.z chart n :=by
  obtain ⟨n,rep,_⟩:=addr eq
  refine ⟨n,?_⟩
  calc
    z t = z (160661988258454+2^49*n) :=congrArg z rep
    _ = _ :=by change 23184+2^20*(160661988258454+2^49*n)=168466305000096684688+590295810358705651712*n;ring
#print axioms source_exit
#print axioms branch
end CollatzConjecture.Lower16DutyCoveredOwner
