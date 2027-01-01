import Mathlib.Data.Nat.ChineseRemainder
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparseValuationBall

open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)

def radius : ℕ := 3^70
def residue : ℕ := 296335269585363538046124774847900
def parameter (j : ℕ) := residue+radius*j
def buyer (j : ℕ) := 42672278820292349478641967578097610+360454392719026790589442365996362256*j
def lower (j : ℕ) := 18758801720934957311466668031+158456325028528675187087900672*j
def upper (j : ℕ) := 168829215488414615803200012287+1426106925256758076683791106048*j

theorem buyer_eq (j : ℕ) : buyer j=10+144*parameter j := by
  unfold buyer parameter residue radius
  omega

theorem cofactor (v : ℕ) : v%radius=residue ↔ ∃ j, v=parameter j := by
  constructor
  · intro h
    exact ⟨v/radius,by unfold parameter;rw [←h,Nat.mod_add_div]⟩
  · rintro ⟨j,rfl⟩
    unfold parameter
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide : residue<radius)]

private theorem digit (t m : ℕ) (hm : 0 < m) : (1+3*t)%(3*m)=1+3*(t%m) := by
  have eqn : 1+3*t=(1+3*(t%m))+(3*m)*(t/m) := by
    calc
      1+3*t=1+3*(t%m+m*(t/m)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hlt : 1+3*(t%m)<3*m := by have := Nat.mod_lt t hm; omega
  rw [eqn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

private theorem affine_class {m l a b : ℕ} (ha : a < m) (cop : m.Coprime l)
    (initial : b+l*a ≡ 0 [MOD m]) (t : ℕ) :
    (m ∣ b+l*t) ↔ (1+3*t)%(3*m)=1+3*a := by
  rw [←Nat.modEq_zero_iff_dvd,digit t m (by omega)]
  constructor
  · intro hits
    have sol := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) (hits.trans initial.symm))
    change t%m=a%m at sol
    rw [Nat.mod_eq_of_lt ha] at sol
    rw [sol]
  · intro hv
    have sol : t ≡ a [MOD m] := by
      change t%m=a%m
      rw [Nat.mod_eq_of_lt ha]
      omega
    exact ((sol.mul_left l).add_left b).trans initial

theorem ball_iff (t : ℕ) : (3^69 ∣ (2^27*(1459+4096*t)-15548057)) ↔
    (1+3*t)%radius=residue := by
  have form : 2^27*(1459+4096*t)-15548057 = 195808117095+549755813888*t := by omega
  rw [form]
  exact affine_class (a:=98778423195121179348708258282633) (by decide)
    (((by decide : Nat.Coprime 3 2).pow_left 69).pow_right 39)
    (by decide +kernel) t

private theorem affine (h a s t : ℕ) (dv : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*t := by
  obtain ⟨r,rfl⟩ := dv
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
  simp only [Nat.mul_assoc]

private theorem lift_eq (h k a b s d t : ℕ) (hs : 2^h ∣ s) (hd : 2^k ∣ d)
    (eqn : (shortcutStep^[h] a,shortcutSlope h a*(s/2^h)) =
      (shortcutStep^[k] b,shortcutSlope k b*(d/2^k))) :
    shortcutStep^[h] (a+s*t) = shortcutStep^[k] (b+d*t) := by
  rw [affine _ _ _ _ hs,affine _ _ _ _ hd]
  exact congrArg (fun p : ℕ × ℕ => p.1+p.2*t) eqn

theorem contacts (j : ℕ) : shortcutStep^[93] (lower j)=buyer j ∧
    shortcutStep^[96] (upper j)=shortcutStep^[3] (9*buyer j-1) := by
  have u : 9*buyer j-1 =
    384050509382631145307777708202878489+3244089534471241115304981293967260304*j := by unfold buyer;omega
  constructor
  · exact lift_eq 93 0 _ _ _ _ j (by decide) (by decide) (by decide +kernel)
  · rw [u]
    exact lift_eq 96 3 _ _ _ _ j (by decide) (by decide) (by decide +kernel)

theorem tariff (j : ℕ) :
    0<lower j ∧ lower j≤upper j ∧ 500*196609*upper j<389*buyer j := by
  unfold lower upper buyer
  exact ⟨by omega,by omega,by omega⟩

private theorem labels {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0,_ => Iff.rfl
  | h+1,n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv h (shortcutStep n))

theorem of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b j : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : 389*buyer j≤500*V b) :
    (P (buyer j) ↔ P 1) ∧ (P (9*buyer j-1) ↔ P 1) := by
  obtain ⟨pos,order,price⟩ := tariff j
  have low : P (lower j) ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval source bounds inv below pos (show 196609*lower j≤V b by omega)
  have high : P (upper j) ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval source bounds inv below (by omega) (show 196609*upper j≤V b by omega)
  obtain ⟨lo,hi⟩ := contacts j
  have l := labels inv 93 (lower j)
  have u := labels inv 96 (upper j)
  rw [lo] at l
  rw [hi] at u
  exact ⟨l.symm.trans low,(labels inv 3 _).trans (u.symm.trans high)⟩

theorem shared_wallet {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b j : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : 389*buyer j≤500*V b) :
    (P (buyer j) ↔ P 1) ∧ (P (9*buyer j-1) ↔ P 1) :=
  of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv b j below fund

theorem self_wallet {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  have base : buyer j≤V (buyer j) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  obtain ⟨a,b⟩ := shared_wallet inv (buyer j) j below (by omega)
  exact a.trans b.symm

theorem raw_wallet {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {v : ℕ}
    (hv : v%radius=residue) (below : TriplingAgreementBelowWith V P (10+144*v)) :
    Q P (10+144*v) := by
  obtain ⟨j,rfl⟩ := (cofactor v).mp hv
  rw [←buyer_eq] at below ⊢
  exact self_wallet inv j below

theorem residual_iff : StepOn Residual4 ↔
    StepOn (fun c => Residual4 c ∧ ∀ j, c≠buyer j) := by
  constructor
  · intro all P inv c pos guard req below
    exact all P inv c pos guard req.1 below
  · intro outside P inv c pos guard req below
    by_cases hit : ∃ j,c=buyer j
    · obtain ⟨j,rfl⟩ := hit
      exact self_wallet inv j below
    · exact outside P inv c pos guard ⟨req,fun j eqn => hit ⟨j,eqn⟩⟩ below

end CollatzConjecture.OneFamilySparseValuationBall
