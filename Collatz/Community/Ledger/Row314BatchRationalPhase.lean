import Collatz.Community.Ledger.Row314BatchRationalReturns

namespace CollatzConjecture.Row314BatchRationalPhase

open Row314BatchRationalReturns (Returns arm)
open Row314CommonRank (parent Paid)
open Row314BatchRetainedShield (K stock)
open Row314BatchShieldCrossed (cost)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

/-- A caller on a ray with rational parameter k/d determines its own helper.
    The displacement v is (d*u-k)/2^p. Only the remaining prefix precision
    must divide the physical stride times v. No helper membership or endpoint
    identity is required from the caller. -/
theorem paid {a s j p o u v h m r : ℕ} {d k : ℤ}
    (odd : d%2=1) (slope : d=(2:ℤ)^p-3^o)
    (lower : Returns d (d*(a:ℤ)+(s:ℤ)*k) j p o)
    (upper : Returns d (9*(d*(a:ℤ)+(s:ℤ)*k)-d) j p o)
    (phase : d*(u:ℤ)-k=2^p*(v:ℤ)) (precision : 2^j ∣ s*v)
    (positive : 0<v) (bounded : v≤u) (apos : 0<a) (step : 0<s)
    (ray : ∀ t, (a+s*t)%576=82 ∧ Shield (a+s*t))
    (reg : (m,r)∈Row314BatchShieldGeometry.charts)
    (addr : (a+s*u)%m=r) (caller : parent h=a+s*u) (extra : ℕ → Prop) :
    Paid (cost extra) h := by
  classical
  obtain ⟨q,hq⟩ := precision
  let A := d*(a:ℤ)+(s:ℤ)*k
  let b := a+s*u
  let c := a+s*(u-v)
  have cp : 0<c := Nat.add_pos_left apos _
  have less : c<b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (by omega : u-v<u) step) _
  have offset : (s:ℤ)*(v:ℤ)=2^j*(q:ℤ) := by exact_mod_cast hq
  have B : d*(b:ℤ)=A+2^(j+p)*(q:ℤ) := by
    dsimp only [b,A]; push_cast; rw [pow_add]
    linear_combination (s:ℤ)*phase + (2:ℤ)^p*offset
  have C : d*(c:ℤ)=A+2^j*(3^o*(q:ℤ)) := by
    dsimp only [c,A]; rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub bounded]
    linear_combination (s:ℤ)*phase + (3:ℤ)^o*offset - ((s:ℤ)*(v:ℤ))*slope
  have upper_cast (n : ℕ) (pos : 0<n) : ((9*n-1:ℕ):ℤ)=9*(n:ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have right : Row314SmallerTransfers.Meets (9*b-1) (9*c-1) := by
    apply arm (t:=9*(q:ℤ)) odd upper
    · rw [upper_cast b (cp.trans less)]
      linear_combination 9*B
    · rw [upper_cast c cp]
      linear_combination 9*C
  have rb := ray u
  have rc := ray (u-v)
  have bs : stock b=2^30*b := shield_stock rb.1 rb.2
  have cs : stock c=2^30*c := shield_stock rc.1 rc.2
  have full : cost extra b=K*stock b :=
    Row314CostlyTerminalLift.at_retained (Row314BatchShieldCrossed.unmarked reg addr)
  have cheaper : cost extra c<cost extra b := by
    rw [full,bs]
    apply (Row314BatchMixedPrice.ceiling extra _).trans_lt
    rw [cs]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left less (by decide)) (Nat.succ_pos _)
  have unit : c%9=1 := by
    have hc : c%576=82 := rc.1
    omega
  refine Or.inr (Or.inr (Or.inl ⟨c,cp,unit,?_,?_,?_⟩))
  · exact caller ▸ cheaper
  · exact caller ▸ arm odd lower B C
  · exact caller ▸ right

private theorem lift_residue (d k : ℤ) (odd : d%2=1) (n : ℕ) :
    ∃ u : ℕ, ∃ w : ℤ, d*(u:ℤ)-k=2^n*w := by
  induction n with
  | zero => exact ⟨0,-k,by simp⟩
  | succ n ih =>
    obtain ⟨u,w,eq⟩ := ih
    by_cases even : w%2=0
    · refine ⟨u,w/2,?_⟩
      rw [eq,pow_succ,mul_assoc,show 2*(w/2)=w by omega]
    · refine ⟨u+2^n,(w+d)/2,?_⟩
      push_cast
      rw [pow_succ,mul_assoc,show 2*((w+d)/2)=w+d by omega,mul_add]
      linear_combination eq

/-- A positive rational contraction has a whole dyadic class with positive
    physical displacement and a nonnegative helper coordinate. -/
private theorem start {d k : ℤ} {j p o : ℕ} (odd : d%2=1) (pos : 0<d)
    (slope : d=(2:ℤ)^p-3^o) :
    ∃ u w : ℕ, 0<w ∧ 2^j*w≤u ∧ d*(u:ℤ)-k=2^(j+p)*(w:ℤ) := by
  obtain ⟨a,q,eq⟩ := lift_residue d k odd (j+p)
  let g : ℤ := max 1 (max (1-q) ((2:ℤ)^j*q-(a:ℤ)))
  have gp : 1≤g := le_max_left _ _
  have one : 1-q≤g := (le_max_left ..).trans (le_max_right ..)
  have floor : (2:ℤ)^j*q-(a:ℤ)≤g := (le_max_right ..).trans (le_max_right ..)
  have dg : g≤d*g := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (by omega : 1≤d) (by omega : 0≤g))
  have fg : g≤((2:ℤ)^j*3^o)*g := by
    have positive : (0:ℤ)<2^j*3^o := by positivity
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (by omega : (1:ℤ)≤2^j*3^o) (by omega : 0≤g))
  let x : ℤ := a+2^(j+p)*g
  let y : ℤ := q+d*g
  have xp : 0≤x := by dsimp only [x]; positivity
  have yp : 0<y := by dsimp only [y]; omega
  have small : (2:ℤ)^j*y≤x := by
    have gap : x-2^j*y=(a:ℤ)-(2:ℤ)^j*q+((2:ℤ)^j*3^o)*g := by
      dsimp only [x,y]; rw [slope,pow_add]; ring
    omega
  refine ⟨x.toNat,y.toNat,by omega,?_,?_⟩
  · exact_mod_cast (show (2:ℤ)^j*(y.toNat:ℤ)≤(x.toNat:ℤ) by
      rw [Int.toNat_of_nonneg yp.le,Int.toNat_of_nonneg xp]; exact small)
  · rw [Int.toNat_of_nonneg yp.le,Int.toNat_of_nonneg xp]
    dsimp only [x,y]
    linear_combination eq

/-- Every compatible nonintegral or integral center supplies an entire binary
    subprogression for every promotion predicate. The starting residue and
    helper are constructed from the two rational loops. -/
theorem cylinder {a s j p o m r : ℕ} {d k : ℤ}
    (odd : d%2=1) (pos : 0<d) (slope : d=(2:ℤ)^p-3^o)
    (lower : Returns d (d*(a:ℤ)+(s:ℤ)*k) j p o)
    (upper : Returns d (9*(d*(a:ℤ)+(s:ℤ)*k)-d) j p o)
    (apos : 0<a) (step : 0<s) (reg : (m,r)∈Row314BatchShieldGeometry.charts)
    (ray : ∀ t, (a+s*t)%576=82 ∧ Shield (a+s*t) ∧ (a+s*t)%m=r) :
    ∃ u : ℕ, ∀ z h : ℕ, parent h=a+s*(u+2^(j+p)*z) →
      ∀ extra : ℕ → Prop, Paid (cost extra) h := by
  obtain ⟨u,w,wp,small,eq⟩ := start (k:=k) (j:=j) odd pos slope
  refine ⟨u,?_⟩
  intro z h caller extra
  let v := 2^j*(w+d.toNat*z)
  have dn : (d.toNat:ℤ)=d := Int.toNat_of_nonneg pos.le
  have width : d.toNat ≤ 2^p := by
    have nonneg : (0:ℤ)≤3^o := by positivity
    exact_mod_cast (show (d.toNat:ℤ)≤(2:ℤ)^p by rw [dn]; omega)
  have budget : v≤u+2^(j+p)*z := by
    dsimp only [v]
    rw [pow_add,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add small (Nat.mul_le_mul_right z (Nat.mul_le_mul_left _ width))
  apply paid odd slope lower upper (v:=v) _ _ (by dsimp only [v]; positivity)
    budget apos step (fun t=>⟨(ray t).1,(ray t).2.1⟩) reg (ray _).2.2 caller extra
  · dsimp only [v]; push_cast; rw [dn,pow_add] at *
    linear_combination eq
  · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

#print axioms paid
#print axioms cylinder
end CollatzConjecture.Row314BatchRationalPhase
