import Collatz.Community.Ledger.Row314BatchRationalDiscount
import Collatz.Community.Ledger.Row314RationalLoopPowers

namespace CollatzConjecture.Row314BatchRationalAllCallers

open Row314BatchRationalReturns (Returns)
open Row314BatchRationalDiscount (cap of_margin)
open Row314BatchShieldCrossed (cost)
open Row314CommonRank (Paid parent)

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

/-- Even an arbitrarily small strict contraction eventually absorbs the full price cap. -/
private theorem amplification {x y : ℕ} (positive : 0<y) (lt : y<x) :
    ∃ n : ℕ, 0<n ∧ cap*y^n < x^n := by
  have grow (n : ℕ) : (y+n)*y^n ≤ y*x^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have increment : (y+n+1)*y ≤ (y+n)*x := by
        calc (y+n+1)*y ≤ (y+n)*(y+1) := by nlinarith only [Nat.zero_le n]
             _ ≤ _ := Nat.mul_le_mul_left _ lt
      calc
        (y+(n+1))*y^(n+1) = ((y+n+1)*y)*y^n := by rw [pow_succ]; ring
        _ ≤ ((y+n)*x)*y^n := Nat.mul_le_mul_right _ increment
        _ = ((y+n)*y^n)*x := by ring
        _ ≤ (y*x^n)*x := Nat.mul_le_mul_right _ ih
        _ = y*x^(n+1) := by rw [pow_succ]; ring
  let n := y*cap
  have cut : y*(cap*y^n)<(y+n)*y^n := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [n]; omega) (Nat.pow_pos positive)
  exact ⟨n,Nat.mul_pos positive (by decide),lt_of_mul_lt_mul_left (cut.trans_le (grow n)) (by omega)⟩

private theorem three_odd (n : ℕ) : (3:ℤ)^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- A chosen number of loops gives the indicated exact binary stride as soon
    as its contraction exceeds the uniform fee ratio on height one. -/
theorem at_power {a s j p o n : ℕ} {d k : ℤ} (pos : 0<d)
    (slope : d=(2:ℤ)^p-3^o) (gain : cap*3^(o*n)<2^(p*n))
    (lower : Returns d (d*(a:ℤ)+(s:ℤ)*k) j p o)
    (upper : Returns d (9*(d*(a:ℤ)+(s:ℤ)*k)-d) j p o)
    (apos : 0<a) (step : 0<s) (ray : ∀ t, (a+s*t)%576=82) :
    ∃ u : ℕ, ∀ z h : ℕ, parent h=a+s*(u+2^(j+p*n)*z) →
      ∀ extra : ℕ → Prop, Paid (cost extra) h := by
  have one : (0:ℤ)<3^o := by positivity
  have pp : 0<p := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at slope; omega
  have cp : 1≤cap := by decide
  have nn : 0<n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at gain
  have two_even (v : ℕ) (hv : 0<v) : (2:ℤ)^v%2=0 := by
    obtain ⟨t,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    rw [eq,pow_succ]
    omega
  have diff_odd (u r : ℕ) (hu : 0<u) : ((2:ℤ)^u-3^r)%2=1 := by
    have := two_even u hu
    have := three_odd r
    omega
  have hd : d%2=1 := slope ▸ diff_odd p o pp
  obtain ⟨e,eq⟩ := sub_dvd_pow_sub_pow ((2:ℤ)^p) (3^o) n
  rw [← slope,← pow_mul,← pow_mul,mul_comm d e] at eq
  have den : e*d=(2:ℤ)^(p*n)-3^(o*n) := eq.symm
  have hscaled : (e*d)%2=1 := den ▸ diff_odd _ _ (Nat.mul_pos pp nn)
  have he : e%2=1 := by simpa only [Int.mul_emod,hd,mul_one,Int.emod_emod] using hscaled
  have gt : (3:ℤ)^(o*n)<(2:ℤ)^(p*n) := by
    exact_mod_cast (calc (3:ℕ)^(o*n) ≤ cap*3^(o*n) := Nat.le_mul_of_pos_left _ cp
                       _ < _ := gain)
  apply of_margin (d:=e*d) (k:=e*k) hscaled (by omega) den gain _ _ apos step ray
  · convert Row314RationalLoopPowers.scale_repeat hd he lower n using 1
    ring
  · convert Row314RationalLoopPowers.scale_repeat hd he upper n using 1
    ring

/-- Every compatible pair of contracting rational returns on a physical
    height-one progression supplies an infinite fully paid binary progression. -/
theorem cylinder {a s j p o : ℕ} {d k : ℤ} (pos : 0<d) (slope : d=(2:ℤ)^p-3^o)
    (lower : Returns d (d*(a:ℤ)+(s:ℤ)*k) j p o)
    (upper : Returns d (9*(d*(a:ℤ)+(s:ℤ)*k)-d) j p o)
    (apos : 0<a) (step : 0<s) (ray : ∀ t, (a+s*t)%576=82) :
    ∃ n u : ℕ, 0<n ∧ ∀ z h : ℕ, parent h=a+s*(u+2^(j+p*n)*z) →
      ∀ extra : ℕ → Prop, Paid (cost extra) h := by
  have less : (3:ℕ)^o < 2^p := by exact_mod_cast (show (3:ℤ)^o < 2^p by omega)
  obtain ⟨n,hn,fit⟩ := amplification (by positivity : 0 < (3:ℕ)^o) less
  rw [← pow_mul,← pow_mul] at fit
  obtain ⟨u,all⟩ := at_power pos slope fit lower upper apos step ray
  exact ⟨n,u,hn,all⟩

/-- The two numerator orbits at denominator 101 enter distinct seven-clock
    cycles after 24 clocks. Repeating each 510 times pays the full fee cap. -/
theorem phase101 :
    ∃ u : ℕ, ∀ z : ℕ, ∀ extra : ℕ → Prop, Paid (cost extra) (2*(u+2^3594*z)) := by
  obtain ⟨u,pays⟩ := at_power (a:=82) (s:=576) (j:=24) (p:=7) (o:=3) (n:=510) (d:=101) (k:= -15)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (fun t => by omega)
  exact ⟨u,fun z => pays z _ (by unfold parent; ring)⟩

#print axioms at_power
#print axioms cylinder
#print axioms phase101
end CollatzConjecture.Row314BatchRationalAllCallers
