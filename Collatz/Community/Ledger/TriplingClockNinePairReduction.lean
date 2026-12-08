import Collatz.Community.Ledger.TriplingClockTenPoleTwoForms
import Collatz.Community.Ledger.TriplingOddZeroFold

/-! Exact original-parent prices for paired affine words at clock nine. -/
namespace CollatzConjecture.TriplingAffinePairRoute
open TriplingAffinePriceBank TriplingAffineRoute
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute

inductive Route where
  | join (left right : List ℕ)
  | interval (left right : List ℕ)
  | split (even odd : Route)

private def child (x : Form) (j : ℕ) : Form := (x.1+j*x.2,2*x.2)
private theorem child_value (x : Form) (j k : ℕ) :
    value (child x j) k=value x (2*k+j) := by dsimp [value,child];ring

private def afford (r : Rule) (b x : Form) : Bool := r.permit x &&
  decide (r.fee x*x.1<b.1 ∧ r.fee x*x.2≤b.2)
private def small (b x : Form) : Bool := decide (0<x.1 ∧ 38*x.1<b.1 ∧ 38*x.2≤b.2)

def accepts (r : Rule) : Route → Form → Form → Form → Bool
  | .join l u,b,x,y =>
    match walk (afford r b) x l,walk (afford r b) y u with
    | some a,some c => decide (a=c)
    | _,_ => false
  | .interval l u,b,x,y =>
    match walk (afford r b) x l,walk (afford r b) y u with
    | some a,some c => small b a && small b c
    | _,_ => false
  | .split l u,b,x,y => accepts r l (child b 0) (child x 0) (child y 0) &&
    accepts r u (child b 1) (child x 1) (child y 1)

private theorem strict {F : ℕ} {b x : Form} (k : ℕ)
    (a : F*x.1<b.1) (s : F*x.2≤b.2) : F*value x k<value b k := by
  simpa only [value,Nat.mul_add,Nat.mul_assoc] using
    Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right k s)

/-- A dyadic child inherits the same original parent. At a join both
terminal affine forms coincide. At an interval leaf both labels are funded. -/
theorem sound {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (pay : ∀ n,0<n → 38*n<V B → (P n ↔ P 1))
    (route : Route) (b x y : Form) (k : ℕ) (budget : value b k≤V B)
    (pass : accepts r route b x y=true) : P (value x k) ↔ P (value y k) := by
  induction route generalizing b x y k with
  | split l u ihl ihu =>
    obtain ⟨okl,oku⟩:=Bool.and_eq_true_iff.mp pass
    rcases Nat.even_or_odd k with ⟨j,side⟩|⟨j,side⟩
    · have eq : k=2*j+0 := by omega
      simpa only [child_value,← eq] using ihl _ _ _ j (by rwa [child_value,←eq]) okl
    · have eq : k=2*j+1 := by omega
      simpa only [child_value,← eq] using ihu _ _ _ j (by rwa [child_value,←eq]) oku
  | join l u | interval l u =>
    have gate (c : Form) (p : 0<value c k) (adm : value c k%9=1) (ok : afford r b c=true) :
        P (value c k) ↔ P (9*value c k-1) := by
      obtain ⟨allowed,price⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨start,slope⟩:=of_decide_eq_true price
      exact below _ p adm ((prices c k allowed).trans_lt ((strict k start slope).trans_le budget))
    cases hl : walk (afford r b) x l with
    | none => simp [accepts,hl] at pass
    | some a =>
      cases hu : walk (afford r b) y u with
      | none => simp [accepts,hl,hu] at pass
      | some c =>
        have sl:=walk_label hp gate l x a hl
        have su:=walk_label hp gate u y c hu
        simp only [accepts,hl,hu] at pass
        first
        | have eq : a=c := of_decide_eq_true pass
          exact sl.trans (eq ▸ su.symm)
        | obtain ⟨sa,sc⟩:=Bool.and_eq_true_iff.mp pass
          have funded (z : Form) (test : small b z=true) : P (value z k) ↔ P 1 := by
            obtain ⟨p,aa,ss⟩:=of_decide_eq_true test
            exact pay _ (show 0<value z k by dsimp [value];omega) ((strict k aa ss).trans_le budget)
          exact sl.trans ((funded a sa).trans ((funded c sc).symm.trans su.symm))
end CollatzConjecture.TriplingAffinePairRoute

namespace CollatzConjecture.TriplingClockNinePairReduction
open TriplingAffinePairRoute TriplingAffineRoute TriplingAffinePriceBank Function
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private large from Collatz.Community.Ledger.TriplingAffineTwelveReduction
open private masked_budget from Collatz.Community.Ledger.TriplingAffineElevenReduction
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private def part (l r : String) : Route := .interval (decode l) (decode r)
private def rows : Array (ℕ × Route) := #[
  (7187,part "" ""),
  (689,part "" ""),
  (8881,part "" ""),
  (3643,part "" ""),
  (7739,part "" ""),
  (5993,.join [] (decode "DIDDDIRHOOHODDIIIIDI")),
  (8041,part "OHOOOOHHIDIII" "DIDDDIRHI"),
  (4387,part "" ""),
  (5411,part "I" "DIDDDIRHOOHOHODDDDDDDDIIRHHOHOHHHOH"),
  (7265,part "I" "DIDDDIRHORH"),
  (3169,.split (part "" "ODDIDDDDIIIDROOOHHOHHHOHODDIDDIDIIDIRHOHHH") (part "" "DIDDDIRHOOHOHOODDDDIDIDIIDDIRHOOOHHHOOHHHH")),
  (6859,part "" "DIDDDIRHORHI"),
  (4811,part "" "DIDDDIRHOR"),
  (9113,part "" "DIDDDIRHORHI")]
private def row (d e : ℕ) := rows[(d-1)*2+(e-2)]? |>.getD (0,part "" "")
private def stride (g : ℕ) := 9*2^(g+1)
private def upperSeed (g d e : ℕ) := (3^(d+e)*(row d e).1-1)/2^g
private def upperStride (d e : ℕ) := 18*3^(d+e)
private def Good (r : Rule) (d e : ℕ) : Prop :=
  let a := (row d e).1
  0<a ∧ a<stride 9 ∧ (3^(d+e)*a)%2^(9+1)=1+2^9 ∧ Nat.Coprime (2^(9+1)) (3^(d+e)) ∧
    (2^d*a)%9=1 ∧ Nat.Coprime 9 (2^d) ∧ 3^(d+e)*a=1+2^9*upperSeed 9 d e ∧
    TriplingAffinePairRoute.accepts r (row d e).2 (2^d*a,2^d*stride 9) (a,stride 9)
      (upperSeed 9 d e,upperStride d e)=true
private instance (r : Rule) (d e : ℕ) : Decidable (Good r d e) := by unfold Good;infer_instance
private def Certified (r : Rule) : Prop := ∀ d : Fin 7, ∀ e : Fin 2,
  6≤(d.val+1)+(e.val+2) → (d.val+1≠4 ∨ e.val+2≠3) → Good r (d.val+1) (e.val+2)
private instance (r : Rule) : Decidable (Certified r) := by unfold Certified;infer_instance
private theorem checked : Certified TriplingClockTenPolePriceBank.rule := by decide +kernel
private theorem paired_row {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    (cert : Certified rule) {d D u v : ℕ} (pos : 1≤d) (hd : d≤7) (hv : Odd v) (proper : 6≤D) (away : d≠4 ∨ D≠7)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^9*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P u ↔ P v := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have ok := cert ⟨d-1,by omega⟩ ⟨e-2,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp only at ok
  rw [show d-1+1=d by omega,show e-2+2=e by omega] at ok
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,path⟩ := ok
  let a := (row d e).1
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(9+1)] := by
    change (3^(d+e)*u)%2^(9+1)=(3^(d+e)*a)%2^(9+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^9*v=(1+2^9)+2^(9+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^9 := by decide
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(9+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride 9=a%stride 9 at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride 9
  have origin : a+stride 9*k=u := by change (row d e).1+stride 9*(u/stride 9)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed 9 d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 9)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^9*(upperSeed 9 d e+upperStride d e*k) =
          (1+2^9*upperSeed 9 d e)+(3^(d+e))*(stride 9*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride 9*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^9*v := by rw [origin,←hD,physical]
  have wallet : value (2^d*a,2^d*stride 9) k = 2^d*u := by
    dsimp [value];rw [←origin];ring
  have hit := TriplingAffinePairRoute.sound hp price below interval (row d e).2
    (2^d*a,2^d*stride 9) (a,stride 9) (upperSeed 9 d e,upperStride d e) k
    (wallet ▸ rank) path
  change P (a+stride 9*k) ↔ P (upperSeed 9 d e+upperStride d e*k) at hit
  rwa [origin,vOrigin] at hit

private theorem seven_paid {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {u v : ℕ} (shape : 2187*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (16*u)) :
    P u ↔ P 1 := by
  have md : 2187*u ≡ 2187*291 [MOD 512] := by
    rw [shape]
    change (1+512*v)%512=1
    omega
  have ur : u%512=291 := md.cancel_left_of_coprime (by decide)
  let k:=u/512
  have uk : u=291+512*k := by dsimp [k];rw [←ur,Nat.mod_add_div]
  have hit:=shortcutIterate_add_pow 9 291 k
  rw [show (2:ℕ)^9=512 by decide,show shortcutStep^[9] 291=47 by decide,
    show shortcutSlope 9 291=81 by decide,←uk] at hit
  have raw := (extendedTriplingWeight_ge (16*u)).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)
  exact (labels hp hit).trans (TriplingClockTenPolePriceBank.initial_interval hp
    (TriplingClockTenPolePriceBank.prices hb) below (by omega)
    ((show 38*(47+81*k)<16*u by clear * -uk;omega).trans_le raw))

/-- Every physical clock-nine parent reduces to the indicated two common
comparisons and the one remaining funded-lower profile at depth four. -/
theorem clock_nine_iff {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (odd : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+512*v)
    (below : TriplingAgreementBelowWith (TriplingClockTenPolePriceBank.rank base) P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔
      ((D=3 → (P (3*v) ↔ P v)) ∧ ((D=4 ∨ D=5) → (P (v+1) ↔ P v)) ∧
       (d=4 → D=7 → (P v ↔ P 1))) := by
  have pos : 0<u := by by_contra! no;simp [Nat.eq_zero_of_le_zero no] at shape;omega
  have lower := labels hp (shortcutFork_halvings d u)
  have upper := triplingUpperHalving_upperLabel hp (h:=d) (d:=D) (g:=9) pos (by decide) phase shape
  have pair := iff_congr lower upper
  have t3 (d3 : D=3) : P u ↔ P (3*v) := by
    have e := TriplingOddZeroFold.odd_merger (b:=u) (v:=v) 1 odd
      (by change 27*u=1+512*v; simpa only [d3,show (3:ℕ)^3=27 by decide] using shape)
    simpa only [pow_one] using (labels hp e).trans (hp _).symm
  have t45 (r : D=4 ∨ D=5) : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine r shape)
  have t7 (d4 : d=4) (d7 : D=7) : P u ↔ P 1 := by
    subst d;subst D
    exact seven_paid hp hb shape below
  constructor
  · intro agr
    have uv := pair.mp agr
    exact ⟨fun h => (t3 h).symm.trans uv, fun h => (t45 h).symm.trans uv,
      fun h j => uv.symm.trans (t7 h j)⟩
  rintro ⟨three,four,seven⟩
  by_cases mark : mask (2^d*u)
  · exact large hp (TriplingClockTenPolePriceBank.initial_interval hp (TriplingClockTenPolePriceBank.prices hb))
      (by positivity) ((masked_budget base _ mark).trans (TriplingClockTenPolePriceBank.extends_rank base _)) below
  apply pair.mpr
  by_cases is3 : D=3
  · exact (t3 is3).trans (three is3)
  by_cases is45 : D=4 ∨ D=5
  · exact (t45 is45).trans (four is45)
  by_cases special : d=4 ∧ D=7
  · exact (t7 special.1 special.2).trans (seven special.1 special.2).symm
  have dmax : d≤7 := by
    by_contra! big
    exact mark (Or.inl (Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 big).trans (dvd_mul_right _ _))))
  have high : 6≤D := by
    by_contra! low
    obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by clear * -phase is3 is45 low;omega
    change 9*u=1+512*v at shape
    exact mark (Or.inr (Or.inr (show (2^0*u)%4=1 by simp only [pow_zero,one_mul];clear * -shape;omega)))
  have raw := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)
  apply paired_row hp (TriplingClockTenPolePriceBank.prices hb) checked (by omega) dmax odd high
    (by omega) phase adm shape raw _ below
  exact fun _ pn hf => TriplingClockTenPolePriceBank.initial_interval hp
    (TriplingClockTenPolePriceBank.prices hb) below pn hf

#print axioms TriplingAffinePairRoute.sound
#print axioms clock_nine_iff
end CollatzConjecture.TriplingClockNinePairReduction
