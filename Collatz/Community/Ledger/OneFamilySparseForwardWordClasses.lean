import Collatz.Community.Ledger.OneFamilySparseExactWordRays
import Collatz.Community.Ledger.OneFamilySparseForwardedRay

namespace CollatzConjecture.OneFamilySparseForwardWordClasses
open OneFamilySparse2828PairedCentres (slope offset authentic)
open OneFamilySparseExactWordRays (oddCount slope_eq)
open OneFamilySparseForwardedRay (Selected exact_support)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

structure Rail where
  base : ℕ
  twos : ℕ
  threes : ℕ

def Rail.stride (r : Rail) := 2^r.twos * 3^r.threes
def buyer (v : ℕ) := 10+144*v

def forward : Bool → Fin 5 → Rail
  | false,0 => ⟨10,4,2⟩ | false,1 => ⟨5,3,2⟩ | false,2 => ⟨8,2,3⟩
  | false,3 => ⟨4,1,3⟩ | false,4 => ⟨2,0,3⟩
  | true,0 => ⟨89,4,4⟩ | true,1 => ⟨134,3,5⟩ | true,2 => ⟨67,2,5⟩
  | true,3 => ⟨101,1,6⟩ | true,4 => ⟨152,0,7⟩

def port (i : Bool) (v : ℕ) := if i then 9*buyer v-1 else buyer v

theorem forward_eq (i : Bool) (j : Fin 5) (v : ℕ) :
    shortcutStep^[j.val] (port i v) = (forward i j).base+(forward i j).stride*v := by
  let a : ℕ := if i then 89 else 10
  let s : ℕ := if i then 1296 else 144
  have form : port i v=a+s*v := by cases i <;> simp [port,buyer,a,s]; omega
  have hd : 2^(j.val) ∣ s := by cases i <;> fin_cases j <;> decide
  have hb : shortcutStep^[j.val] a=(forward i j).base := by cases i <;> fin_cases j <;> decide
  have hs : shortcutSlope j.val a*(s/2^(j.val))=(forward i j).stride := by
    cases i <;> fin_cases j <;> decide
  have fac := Nat.mul_div_cancel' hd
  rw [form,show a+s*v = a+2^j.val*((s/2^j.val)*v) by rw [←Nat.mul_assoc,fac],
    shortcutIterate_add_pow,hb,←Nat.mul_assoc,hs]

/-- Positive true sender and pointwise payment, with the raw-wallet slope test. -/
def Accepts (r : Rail) (w : List Bool) (v : ℕ) : Prop :=
    196609*2^w.length*r.stride ≤ 144*slope w ∧
    ∃ x, 0<x ∧ slope w*(x+1)+offset w = 2^w.length*(r.base+r.stride*v+1) ∧
       196609*x ≤ buyer v

private theorem cancel_ternary (p e t : ℕ) : 3^p ∣ 3^e*t ↔ 3^(p-e) ∣ t := by
  rcases le_total p e with le|le
  · rw [Nat.sub_eq_zero_of_le le,pow_zero,iff_true_intro (one_dvd t)]
    exact iff_true_intro (dvd_mul_of_dvd_left (pow_dvd_pow 3 le) _)
  · have exp : p=e+(p-e) := by omega
    conv_lhs => lhs; rw [exp,pow_add]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(3:ℕ)^e),Nat.mul_dvd_mul_left _⟩

private theorem reduced (r : Rail) (w : List Bool) (t : ℕ) :
    slope w ∣ 2^w.length*r.stride*t ↔ 3^(oddCount w-r.threes) ∣ t := by
  rw [slope_eq,Rail.stride,show 2^w.length*(2^r.twos*3^r.threes)*t =
    2^(w.length+r.twos)*(3^r.threes*t) by rw [pow_add]; ring]
  have cp := ((by decide : Nat.Coprime 3 2).pow_left (oddCount w)).pow_right (w.length+r.twos)
  exact ⟨fun d => (cancel_ternary _ _ _).1 (cp.dvd_of_dvd_mul_left d),
         fun d => dvd_mul_of_dvd_right ((cancel_ternary _ _ _).2 d) _⟩

theorem shift_iff (r : Rail) (w : List Bool) {v : ℕ} (ok : Accepts r w v) (t : ℕ) :
    Accepts r w (v+t) ↔ 3^(oddCount w-r.threes) ∣ t := by
  obtain ⟨fee,x,pos,hx,cash⟩ := ok
  have rhs : 2^w.length*(r.base+r.stride*(v+t)+1)=
      2^w.length*(r.base+r.stride*v+1)+2^w.length*r.stride*t := by ring
  rw [← reduced]
  constructor
  · rintro ⟨_,y,_,hy,_⟩
    rw [rhs,←hx] at hy
    have h : slope w*(y+1)=slope w*(x+1)+2^w.length*r.stride*t := by omega
    exact (Nat.dvd_add_iff_right (dvd_mul_right (slope w) (x+1))).mpr
      (show slope w ∣ slope w*(x+1)+2^w.length*r.stride*t by rw [←h]; exact dvd_mul_right _ _)
  · rintro ⟨q,hq⟩
    have balance : slope w*(196609*q) ≤ slope w*(144*t) := by
      calc
        _ = 196609*(slope w*q) := by ring
        _ = (196609*2^w.length*r.stride)*t := by rw [←hq]; ring
        _ ≤ (144*slope w)*t := Nat.mul_le_mul_right t fee
        _ = _ := by ring
    have posm : 0<slope w := by rw [slope_eq]; positivity
    have small := Nat.le_of_mul_le_mul_left balance posm
    refine ⟨fee,x+q,by omega,?_,?_⟩
    · rw [rhs,←hx,hq]; ring
    · unfold buyer at cash ⊢
      rw [Nat.mul_add,Nat.mul_add]; omega

def Good (j k : Fin 5) (l u : List Bool) (v : ℕ) :=
    Accepts (forward false j) (true::l) v ∧ Accepts (forward true k) (true::u) v

def exponent (j k : Fin 5) (l u : List Bool) := max
    (oddCount (true::l)-(forward false j).threes) (oddCount (true::u)-(forward true k).threes)

theorem both_shift (j k : Fin 5) (l u : List Bool) {v : ℕ} (ok : Good j k l u v) (t : ℕ) :
    Good j k l u (v+t) ↔ 3^(exponent j k l u) ∣ t := by
  unfold Good
  rw [shift_iff _ _ ok.1,shift_iff _ _ ok.2]
  unfold exponent
  generalize oddCount (true::l)-(forward false j).threes = a
  generalize oddCount (true::u)-(forward true k).threes = b
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact ⟨And.right,fun d => ⟨(pow_dvd_pow 3 h).trans d,d⟩⟩
  · rw [max_eq_left h]
    exact ⟨And.left,fun d => ⟨d,(pow_dvd_pow 3 h).trans d⟩⟩

theorem classification (j k : Fin 5) (l u : List Bool) :
    (∀ v, ¬ Good j k l u v) ∨
    ∃ r, Good j k l u r ∧ ∀ v, Good j k l u v ↔ ∃ z, v=r+3^(exponent j k l u)*z := by
  classical
  by_cases h : ∃ v, Good j k l u v
  · let r := Nat.find h
    have first : Good j k l u r := Nat.find_spec h
    refine Or.inr ⟨r,first,?_⟩
    intro v
    constructor
    · intro hv
      have le : r≤v := Nat.find_min' h hv
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
      obtain ⟨z,hz⟩ := (both_shift _ _ _ _ first t).1 (ht ▸ hv)
      exact ⟨z,by rw [ht,hz]⟩
    · rintro ⟨z,rfl⟩; exact (both_shift _ _ _ _ first _).2 (dvd_mul_right _ _)
  · exact Or.inl fun v hv => h ⟨v,hv⟩

private theorem along {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0,_ => Iff.rfl
  | h+1,x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

theorem rail_pay (i : Bool) (j : Fin 5) (w : List Bool) {v : ℕ}
    (h : Accepts (forward i j) w v) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer v)) : P (port i v) ↔ P 1 := by
  obtain ⟨_,x,pos,eqn,cash⟩ := h
  have pay : buyer v ≤ V (buyer v) := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have root := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (cash.trans pay)
  have mov := along inv w.length x
  rw [authentic _ _ _ eqn,← forward_eq i j v] at mov
  exact (along inv j.val _).trans (mov.symm.trans root)

theorem original (j k : Fin 5) (l u : List Bool) {v : ℕ} (h : Good j k l u v)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) :=
  (rail_pay false j _ h.1 inv below).trans (rail_pay true k _ h.2 inv below).symm

theorem physical_reading (r v e : ℕ) :
    Selected (buyer v) (buyer r) 4 (2+e) ↔ ∃ z, v=r+3^e*z := by
  rw [exact_support]
  have eqn : 2^4*3^(2+e)=144*3^e := by rw [pow_add]; ring
  rw [eqn]
  constructor <;> rintro ⟨z,hz⟩ <;> refine ⟨z,?_⟩
  · unfold buyer at hz
    have : 144*v=144*(r+3^e*z) := by rw [Nat.mul_add,←Nat.mul_assoc]; omega
    omega
  · unfold buyer; rw [hz]; ring

/-- A nonempty pair has one first charge at the physical buyer and one selector.
Every retained cofactor, including zero when applicable, is represented. -/
theorem first_charge (j k : Fin 5) (l u : List Bool)
    (nonempty : ∃ v, Good j k l u v) :
    ∃ r, Good j k l u r ∧ ∀ v,
      Selected (buyer v) (buyer r) 4 (2+exponent j k l u) ↔ Good j k l u v := by
  rcases classification j k l u with empty|⟨r,first,iff⟩
  · obtain ⟨v,h⟩ := nonempty
    exact (empty v h).elim
  · exact ⟨r,first,fun v => (physical_reading r v _).trans (iff v).symm⟩

theorem remaining_iff (j k : Fin 5) (l u : List Bool) :
    StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧
      ¬ ∃ v, B=buyer v ∧ Good j k l u v) := by
  constructor
  · intro all P inv B pos S hf below; exact all P inv B pos S hf.1 below
  · intro rest P inv B pos S hf below
    by_cases yes : ∃ v, B=buyer v ∧ Good j k l u v
    · obtain ⟨v,rfl,ok⟩ := yes
      exact original j k l u ok inv below
    · exact rest P inv B pos S ⟨hf,yes⟩ below

#print axioms classification
#print axioms physical_reading
#print axioms original
#print axioms first_charge
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseForwardWordClasses
