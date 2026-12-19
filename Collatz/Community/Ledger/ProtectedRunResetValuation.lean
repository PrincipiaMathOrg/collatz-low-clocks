import Collatz.Community.Ledger.ProtectedRunReturnAlgebra
import Mathlib.NumberTheory.Multiplicity

/-! Symbolic binary-reset / ternary-valuation transfer. Classical LTE is
reused from Mathlib, with its original authors credited. No trajectory
enumeration, finite cover table, or computational convergence base is a
proof input. GPT-6.1-Sol. -/
namespace CollatzConjecture.ProtectedRunResetValuation
open Function ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 100000

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- Below the source ternary precision, divisibility after a binary reset
is completely determined by the reset length. -/
theorem reset_pow_three_iff (h q s z k : ℕ)
    (hz : 2^s*z=image h q) (hk : k ≤ 2*h+1) :
    (3^k ∣ z+1 ↔ 3^k ∣ 2^(s+3)-1) := by
  have hc := reset_identity h q s z hz
  have hp : 0 < (2:ℕ)^(s+3) := by positivity
  have he : 8*2^s*(z+1) = 3^(2*h+1)*(8*q+3)+(2^(s+3)-1) := by omega
  have hd : (3:ℕ)^k ∣ 3^(2*h+1)*(8*q+3) :=
    dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) _
  have hcop : Nat.Coprime ((3:ℕ)^k) (8*2^s) :=
    ((by norm_num : Nat.Coprime 3 8).pow_left k).mul_right
      (((by norm_num : Nat.Coprime 3 2).pow_left k).pow_right s)
  rw [←hcop.dvd_mul_left,he]
  exact (Nat.dvd_add_iff_right hd).symm

theorem reset_valuation_transfer (h q s z : ℕ)
    (hz : 2^s*z=image h q)
    (hv : multiplicity 3 (2^(s+3)-1) < 2*h+1) :
    multiplicity 3 (z+1) = multiplicity 3 (2^(s+3)-1) := by
  have hp : 1 < (2:ℕ)^(s+3) := by
    exact one_lt_pow₀ (by omega) (by omega)
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact (reset_pow_three_iff h q s z _ hz (by omega)).mpr
      (pow_multiplicity_dvd 3 (2^(s+3)-1))
  · intro hd
    exact (pow_succ_multiplicity_not_dvd (by omega : 2^(s+3)-1 ≠ 0))
      ((reset_pow_three_iff h q s z _ hz (by omega)).mp hd)

/-- Classical LTE specializes the whole odd reset branch, with no list of
reset exponents. -/
theorem odd_reset_exponent_valuation (k : ℕ) :
    multiplicity 3 (2^((2*k+1)+3)-1) = 1+multiplicity 3 (k+2) := by
  have hp : (2:ℕ)^((2*k+1)+3) = 4^(k+2) := by
    calc
      _ = 2^(2*(k+2)) := by congr 1
      _ = (2^2)^(k+2) := by rw [pow_mul]
      _ = _ := by norm_num
  rw [hp]
  have hl := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by norm_num : Odd (3:ℕ)) (by omega) (by norm_num) (by norm_num)
    (by omega : k+2 ≠ 0)
  simpa using hl

theorem odd_reset_valuation (h q k z : ℕ)
    (hz : 2^(2*k+1)*z=image h q)
    (hv : 1+multiplicity 3 (k+2) < 2*h+1) :
    multiplicity 3 (z+1) = 1+multiplicity 3 (k+2) := by
  rw [←odd_reset_exponent_valuation k] at hv ⊢
  exact reset_valuation_transfer h q (2*k+1) z hz hv

theorem even_reset_valuation (h q s z : ℕ)
    (hs : Even s) (hz : 2^s*z=image h q) :
    multiplicity 3 (z+1) = 0 :=
  multiplicity_eq_zero_of_not_dvd (reset_even_no_odd_predecessor h q s z hs hz)

/-- A short odd reset allows at most three consecutive odd inverse steps.
This is an inequality proof through LTE, not enumeration of s. -/
theorem protected_short_reset_valuation (q s z : ℕ)
    (hs : s ≤ 23) (ho : Odd s) (hz : 2^s*z=image 23 q) :
    multiplicity 3 (z+1) ≤ 3 := by
  obtain ⟨k,hk⟩ := ho
  have he : s=2*k+1 := by omega
  have hbound : multiplicity 3 (k+2) ≤ 2 := by
    by_contra hn
    have hd : (3:ℕ)^3 ∣ k+2 :=
      (Nat.pow_dvd_iff_le_multiplicity (by omega : 3 ≠ 1)
        (by omega : k+2 ≠ 0)).mpr (by omega)
    have hlo := Nat.le_of_dvd (by omega : 0 < k+2) hd
    norm_num at hlo
    omega
  rw [he] at hz
  rw [odd_reset_valuation 23 q k z hz (by omega)]
  omega

theorem source_add_one (h q : ℕ) :
    source h q+1=2^(2*h)*(8*q+3) := by
  have hp : 0 < (2:ℕ)^(2*h)*(8*q+3) := by positivity
  exact Nat.sub_add_cancel hp

/-- Monotonicity of the odd-step expansion ratio, proved symbolically. -/
theorem ratio_budget (a b : ℕ) (ha : a ≤ b) :
    2^b*3^a ≤ 3^b*2^a := by
  let d := b-a
  have he : b=a+d := by dsimp [d]; omega
  have hp : (2:ℕ)^d ≤ 3^d := Nat.pow_le_pow_left (by omega) d
  calc
    _ = (2^a*3^a)*2^d := by rw [he,pow_add]; ring
    _ ≤ (2^a*3^a)*3^d := Nat.mul_le_mul_left _ hp
    _ = _ := by rw [he,pow_add]; ring

/-- The first high-reset congruence has no member in the protected F71
cofactor range. This is one modular identity and an interval inequality;
no list of q or trajectory checks is used. -/
theorem protected_no_large_reset (q : ℕ) (hq : q < 2^22) :
    ¬2^25 ∣ image 23 q := by
  intro hd
  have hm : (image 23 q)%33554432=0 := by
    simpa using Nat.mod_eq_zero_of_dvd hd
  have hb : geometricOffset 23=9970805384609063732920 := by
    have hg := geometric_identity 23
    generalize geometricOffset 23=b at hg ⊢
    norm_num at hg
    omega
  have he : (22187715*image 23 q)%33554432=(q+22392360)%33554432 := by
    calc
      _ = ((22187715*3^47)*q+22187715*9970805384609063732920)%33554432 := by
        unfold image
        rw [hb,show 2*23+1=47 by norm_num,mul_add,←mul_assoc]
      _ = _ := by
        rw [Nat.add_mod,Nat.mul_mod]
        norm_num
  have hz : (q+22392360)%33554432=0 := by
    rw [←he,Nat.mul_mod,hm]
  have hlt : q+22392360 < 33554432 := by norm_num at hq; omega
  rw [Nat.mod_eq_of_lt hlt] at hz
  exact (Nat.add_pos_right q (by norm_num : 0 < 22392360)).ne' hz

theorem protected_reset_length (q s z : ℕ) (hq : q < 2^22)
    (hz : 2^s*z=image 23 q) : s ≤ 24 := by
  by_contra hn
  have hd : (2:ℕ)^25 ∣ 2^s*z :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 25 ≤ s)) _
  exact protected_no_large_reset q hq (hz ▸ hd)

/-- Any consecutive odd inverse run at a reset quotient stays ABOVE the
original source throughout the bounded protected family. This rules out
that proposed closing mechanism, not arbitrary inverse words/mergers. -/
theorem protected_reset_inverse_above_source (q s z a m : ℕ)
    (hq : q < 2^22) (hz : 2^s*z=image 23 q)
    (hm : 3^a*(m+1)=2^a*(z+1)) : source 23 q < m := by
  have hs := protected_reset_length q s z hq hz
  have hzd : (3:ℕ)^a ∣ z+1 := by
    have hd : (3:ℕ)^a ∣ 2^a*(z+1) := by
      rw [←hm]
      exact dvd_mul_right _ _
    exact (((by norm_num : Nat.Coprime 3 2).pow_left a).pow_right a).dvd_mul_left.mp hd
  have hav : a ≤ multiplicity 3 (z+1) :=
    (Nat.pow_dvd_iff_le_multiplicity (by omega : 3 ≠ 1) (by omega)).mp hzd
  have hn := source_add_one 23 q
  have hi := image_identity 23 q
  by_contra hsmall
  have hmn : m ≤ source 23 q := by omega
  by_cases he : Even s
  · have hv := even_reset_valuation 23 q s z he hz
    have ha : a=0 := by omega
    simp only [ha,pow_zero,one_mul] at hm
    have hmz : m=z := by omega
    have hp : (2:ℕ)^s ≤ 2^24 := Nat.pow_le_pow_right (by omega) hs
    have hlow : image 23 q ≤ 2^24*(source 23 q+1) := by
      calc
        _ = 2^s*z := hz.symm
        _ ≤ 2^24*z := Nat.mul_le_mul_right z hp
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    norm_num at hn hi hlow
    omega
  · have ho : Odd s := by
      rw [Nat.even_iff] at he
      exact ⟨s/2,by omega⟩
    have hs' : s ≤ 23 := by
      obtain ⟨k,hk⟩ := ho
      omega
    have hv := protected_short_reset_valuation q s z hs' ho hz
    have ha : a ≤ 3 := by omega
    have hb := ratio_budget a 3 ha
    have hratio : 8*(z+1) ≤ 27*(m+1) := by
      have hscaled := Nat.mul_le_mul_right (m+1) hb
      have hp : 0 < (2:ℕ)^a := by positivity
      have heq : 2^a*(8*(z+1)) ≤ 2^a*(27*(m+1)) := by
        calc
          _ = 8*(2^a*(z+1)) := by ring
          _ = 8*(3^a*(m+1)) := by rw [hm]
          _ = (8*3^a)*(m+1) := by ring
          _ ≤ (27*2^a)*(m+1) := hscaled
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left heq hp
    have hp : (2:ℕ)^s ≤ 2^23 := Nat.pow_le_pow_right (by omega) hs'
    have hlow : 8*image 23 q ≤ (27*2^23)*(source 23 q+1) := by
      calc
        _ = 2^s*(8*z) := by rw [←hz]; ring
        _ ≤ 2^s*(27*(m+1)) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2^23*(27*(m+1)) := Nat.mul_le_mul_right _ hp
        _ ≤ 2^23*(27*(source 23 q+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    norm_num at hn hi hlow
    omega

/-- A single inverse odd block in a rational cylinder must match the
offset exactly whenever its ternary precision exceeds both offsets. -/
theorem single_block_offset_rigidity (D W u R a d m : ℕ)
    (hW : D*W+1=3^R*u)
    (hm : 3^a*(m+1)=2^a*(2^d*W+1))
    (hD : D < 3^(min a R)) (hp : 2^d < 3^(min a R)) :
    D=2^d := by
  have hd : (3:ℕ)^a ∣ 2^d*W+1 := by
    have hh : (3:ℕ)^a ∣ 2^a*(2^d*W+1) := by
      rw [←hm]
      exact dvd_mul_right _ _
    exact (((by norm_num : Nat.Coprime 3 2).pow_left a).pow_right a).dvd_mul_left.mp hh
  have hl : (3:ℕ)^(min a R) ∣ D*(2^d*W+1) :=
    dvd_mul_of_dvd_right ((pow_dvd_pow 3 (Nat.min_le_left a R)).trans hd) _
  have hr : (3:ℕ)^(min a R) ∣ 2^d*(D*W+1) := by
    rw [hW]
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow 3 (Nat.min_le_right a R)) _) _
  have hc : Nat.ModEq (3^(min a R))
      (D*2^d*W+D) (D*2^d*W+2^d) := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr hl).trans
      (Nat.modEq_zero_iff_dvd.mpr hr).symm
    convert hh using 1 <;> ring
  exact (Nat.ModEq.add_left_cancel' (D*2^d*W) hc).eq_of_lt_of_lt hD hp

theorem protected_source_size (q : ℕ) (hq : q < 2^22) :
    source 23 q+1 < 2^71 := by
  have hn := source_add_one 23 q
  generalize source 23 q=n at hn ⊢
  norm_num at hn hq ⊢
  omega

theorem protected_image_expansion (q : ℕ) :
    2^25*(source 23 q+1) < image 23 q := by
  have hn := source_add_one 23 q
  have hw := image_identity 23 q
  generalize source 23 q=n at hn ⊢
  generalize image 23 q=w at hw ⊢
  norm_num at hn hw ⊢
  omega

/-- The original-height budget bounds inverse exponents; no external
clock cutoff is assumed. -/
theorem single_block_height_budget (n W a d m : ℕ)
    (hlim : n+1 < 2^71) (hexpand : 2^25*(n+1) < W)
    (hm : 3^a*(m+1)=2^a*(2^d*W+1)) (hmn : m ≤ n) :
    a ≤ 70 ∧ a+d+25 < 2*a := by
  have hd2 : (2:ℕ)^a ∣ m+1 := by
    have hh : (2:ℕ)^a ∣ 3^a*(m+1) := by
      rw [hm]
      exact dvd_mul_right _ _
    exact (((by norm_num : Nat.Coprime 2 3).pow_left a).pow_right a).dvd_mul_left.mp hh
  have hpow2 : (2:ℕ)^a < 2^71 :=
    (Nat.le_of_dvd (by omega : 0 < m+1) hd2).trans_lt
      ((Nat.add_le_add_right hmn 1).trans_lt hlim)
  have ha : a ≤ 70 := by
    by_contra hbad
    have hh : (2:ℕ)^71 ≤ 2^a := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hbudget : (2:ℕ)^(a+d+25) < 3^a := by
    have hWm : (2:ℕ)^25*(m+1) < W :=
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmn 1)).trans_lt hexpand
    have hmul := Nat.mul_lt_mul_of_pos_left hWm (by positivity : 0 < (2:ℕ)^(a+d))
    have hlt : 2^(a+d+25)*(m+1) < 3^a*(m+1) := by
      calc
        _ = 2^(a+d)*(2^25*(m+1)) := by rw [pow_add]; ac_rfl
        _ < 2^(a+d)*W := hmul
        _ = 2^a*(2^d*W) := by rw [pow_add]; ac_rfl
        _ ≤ 2^a*(2^d*W+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := hm.symm
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hthree : (3:ℕ)^a ≤ 2^(2*a) := by
    calc
      _ ≤ 4^a := Nat.pow_le_pow_left (by omega) a
      _ = (2^2)^a := by norm_num
      _ = _ := by rw [pow_mul]
  have hab : a+d+25 < 2*a := by
    by_contra hbad
    have hh : (2:ℕ)^(2*a) ≤ 2^(a+d+25) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨ha,hab⟩

/-- The small original-height budget forces the binary offset to match
the image-cylinder denominator exactly. -/
theorem single_block_forces_three (W u a d m : ℕ)
    (hW : 8*W+1=3^47*u)
    (hm : 3^a*(m+1)=2^a*(2^d*W+1))
    (ha : a ≤ 70) (hab : a+d+25 < 2*a) : d=3 := by
  have hk : d < min a 47 := by clear hW hm; omega
  have hD : (8:ℕ) < 3^(min a 47) := by
    clear hW hm
    have hh : (3:ℕ)^3 ≤ 3^(min a 47) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hh
    omega
  have hp : (2:ℕ)^d < 3^(min a 47) := by
    clear hW hm
    have hh : (2:ℕ)^(d+1) ≤ 2^(min a 47) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < (2:ℕ)^d := by positivity
    rw [pow_succ] at hh
    exact (show (2:ℕ)^d < 2^(min a 47) by omega).trans_le
      (Nat.pow_le_pow_left (by norm_num) _)
  have hrigid := single_block_offset_rigidity 8 W u 47 a d m hW hm hD hp
  have hd : d=3 := by
    clear hW hm ha hab hk hD hp
    by_cases hlo : d ≤ 2
    · have hh : (2:ℕ)^d ≤ 2^2 := Nat.pow_le_pow_right (by norm_num) hlo
      norm_num at hh
      omega
    · by_cases hhi : 4 ≤ d
      · have hh : (2:ℕ)^4 ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hhi
        norm_num at hh
        omega
      · omega
  exact hd

/-- An odd inverse run cannot shrink the exact ternary shell below its
binary ancestor. The exponent is symbolic. -/
theorem unit_inverse_run_lower_bound (R u a m : ℕ)
    (hu : 0 < u) (hunit : ¬3∣u)
    (hm : 3^a*(m+1)=2^a*(3^R*u)) : 2^R*u ≤ m+1 := by
  have hd3 : (3:ℕ)^a ∣ 3^R*u := by
    have hh : (3:ℕ)^a ∣ 2^a*(3^R*u) := by
      rw [←hm]
      exact dvd_mul_right _ _
    exact (((by norm_num : Nat.Coprime 3 2).pow_left a).pow_right a).dvd_mul_left.mp hh
  have hc : Nat.Coprime 3 u :=
    (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hunit
  have hpowdvd : (3:ℕ)^a ∣ 3^R := (hc.pow_left a).dvd_mul_right.mp hd3
  have hpowle : (3:ℕ)^a ≤ 3^R := Nat.le_of_dvd (by positivity) hpowdvd
  have haR : a ≤ R := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp hpowle
  have hratio := Nat.mul_le_mul_right u (ratio_budget a R haR)
  have hh : 3^a*(2^R*u) ≤ 3^a*(m+1) := by
    calc
      _ = (2^R*3^a)*u := by ac_rfl
      _ ≤ (3^R*2^a)*u := hratio
      _ = 2^a*(3^R*u) := by ac_rfl
      _ = _ := hm.symm
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

/-- Uniform one-block obstruction, including unbounded candidate inverse
clocks. The short clock bounds are consequences of the original height.
Only the two source identities, their size budget, and a ternary unit
condition are needed. -/
theorem single_block_above_source (n W u a d m : ℕ)
    (hu : 0 < u) (hunit : ¬3∣u)
    (hn : n+1=2^46*u) (hW : 8*W+1=3^47*u)
    (hlim : n+1 < 2^71) (hexpand : 2^25*(n+1) < W)
    (hm : 3^a*(m+1)=2^a*(2^d*W+1)) : n < m := by
  by_contra hnot
  have hmn : m ≤ n := Nat.le_of_not_gt hnot
  obtain ⟨ha,hab⟩ := single_block_height_budget n W a d m hlim hexpand hm hmn
  have hd := single_block_forces_three W u a d m hW hm ha hab
  have he : (2:ℕ)^d=8 := by rw [hd]; norm_num
  have hblock : 3^a*(m+1)=2^a*(3^47*u) := by
    calc
      _ = 2^a*(2^d*W+1) := hm
      _ = _ := by rw [he,hW]
  have hlast := unit_inverse_run_lower_bound 47 u a m hu hunit hblock
  have hp : (2:ℕ)^46*u < 2^47*u :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) hu
  have hsmall : m+1 < 2^47*u := by
    calc
      _ ≤ n+1 := Nat.add_le_add_right hmn 1
      _ = 2^46*u := hn
      _ < _ := hp
  exact (not_lt_of_ge hlast) hsmall

/-- No one-odd-block donor can reach a dyadic multiple of the known image
from below the original protected start, even with unbounded clocks. -/
theorem protected_single_block_above_source (q a d m : ℕ)
    (hq : q < 2^22) (hqunit : ¬3∣q)
    (hm : 3^a*(m+1)=2^a*(2^d*image 23 q+1)) :
    source 23 q < m := by
  have hu : ¬3∣8*q+3 := by
    intro hh
    have hmod := Nat.mod_eq_zero_of_dvd hh
    have hqmod : q%3=0 := by clear hq hqunit hm; omega
    exact hqunit (Nat.dvd_of_mod_eq_zero hqmod)
  exact single_block_above_source (source 23 q) (image 23 q) (8*q+3) a d m
    (by positivity) hu (by simpa using source_add_one 23 q)
    (by simpa using image_identity 23 q) (protected_source_size q hq)
    (protected_image_expansion q) hm

/-- Every one-odd-block candidate, with arbitrary terminal halvings,
stays above the original source at every halving phase of its image.
The clocks are unbounded in the statement. -/
theorem protected_one_block_phase_above_source (q s z a b m : ℕ)
    (hq : q < 2^22) (hqunit : ¬3∣q)
    (hz : 2^s*z=image 23 q)
    (hm : 3^a*(m+1)=2^a*(2^b*z+1)) : source 23 q < m := by
  by_cases hb : b ≤ s
  · let x := 2^b*z
    have hx : 2^(s-b)*x=image 23 q := by
      dsimp [x]
      rw [←hz,←mul_assoc,←pow_add,Nat.sub_add_cancel hb]
    exact protected_reset_inverse_above_source q (s-b) x a m hq hx hm
  · have he : 2^b*z=2^(b-s)*image 23 q := by
      rw [←hz,←mul_assoc,←pow_add,Nat.sub_add_cancel (Nat.le_of_lt (lt_of_not_ge hb))]
    rw [he] at hm
    exact protected_single_block_above_source q a (b-s) m hq hqunit hm

#print axioms reset_pow_three_iff
#print axioms reset_valuation_transfer
#print axioms odd_reset_exponent_valuation
#print axioms odd_reset_valuation
#print axioms even_reset_valuation
#print axioms protected_short_reset_valuation
#print axioms ratio_budget
#print axioms protected_no_large_reset
#print axioms protected_reset_length
#print axioms protected_reset_inverse_above_source
#print axioms single_block_offset_rigidity
#print axioms single_block_above_source
#print axioms protected_single_block_above_source
#print axioms protected_one_block_phase_above_source
end CollatzConjecture.ProtectedRunResetValuation
