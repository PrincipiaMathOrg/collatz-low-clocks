import Collatz.Community.Ledger.DyadicBlockDenominators
import Collatz.Community.Ledger.BinaryAlphabetCycles

/-!
# An actual cycle exclusion with a missing full-order Fourier mode

For t>=2 put g=6*t, assign height3 at0,3*t, height6 at1,1+2*t,
1+4*t, and height0 elsewhere. Concatenate the actual positive blocks
u ++ [a + eps(j+1) - eps(j)], where u is positive and a>6.

The height profile is primitive but its full-order character vanishes.
The lower factor M=A^(2*t)+A^t*B^t+B^(2*t) instead leaves the exact
nonunit cancellation loss14, with A=2^(sum(u)+a), B=3^(length(u)+1).
M divides14*b*N_base, and N_base<A^2. Positivity already implies A>14,
so b>A^(2*t-3) and A^(6*t)<b^12. There is no additional size budget,
supplied nonvanishing, unit or analytic hypothesis. The actual closed-word
consumer derives A>B internally. All prior actual-word adapters are imported
unchanged. This proves a family case of the existing Cycle Arithmetic route;
unrestricted word coverage and the central Collatz obligations remain open.
-/

namespace CollatzConjecture.LowerActiveBlock

open Finset Polynomial BinaryAlphabet
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def profile (t j : ℕ) : ℕ :=
  if j=0 ∨ j=3*t then 3
  else if j=1 ∨ j=1+2*t ∨ j=1+4*t then 6
  else 0

def eps (t : ℕ) (j : ZMod (6*t)) : ℕ := profile t j.val

theorem profile_bound (t j : ℕ) : profile t j ≤ 6 := by
  unfold profile
  split_ifs <;> omega

theorem eps_bound (t : ℕ) (j : ZMod (6*t)) : eps t j ≤ 6 :=
  profile_bound _ _

theorem coefficient_identity {R : Type*} [CommRing R] {t : ℕ} (ht : 2≤t) (j : ℕ) :
    (2:R)^profile t j = 1+
      (if j=0 then 7 else 0)+(if j=3*t then 7 else 0)+
      (if j=1 then 63 else 0)+(if j=1+2*t then 63 else 0)+
      (if j=1+4*t then 63 else 0) := by
  unfold profile
  split_ifs <;> norm_num at * <;> omega

theorem character_formula {R : Type*} [CommRing R] {t : ℕ} (ht : 2≤t) (z : R) :
    (∑ j ∈ range (6*t), (2:R)^profile t j*z^j) =
      (∑ j ∈ range (6*t),z^j)+7*(1+z^(3*t))+
        63*z*(1+z^(2*t)+z^(4*t)) := by
  simp_rw [coefficient_identity ht,add_mul,ite_mul,zero_mul]
  simp only [sum_add_distrib,sum_ite_eq',mem_range]
  simp only [show 0<6*t by omega,show 3*t<6*t by omega,
    show 1<6*t by omega,show 1+2*t<6*t by omega,
    show 1+4*t<6*t by omega,ite_true,pow_zero,pow_add,pow_one]
  ring

private theorem geom_add {R : Type*} [CommRing R] (z : R) (m n : ℕ) :
    (∑ j ∈ range (m+n),z^j) =
      (∑ j ∈ range m,z^j)+z^m*(∑ j ∈ range n,z^j) := by
  rw [sum_range_add]
  simp_rw [pow_add]
  rw [mul_sum]

theorem geometric_three {R : Type*} [CommRing R] (z : R) (t : ℕ) :
    (∑ j ∈ range (3*t),z^j) =
      (∑ j ∈ range t,z^j)*(1+z^t+z^(2*t)) := by
  rw [show 3*t=t+(t+t) by omega,geom_add,geom_add]
  rw [show 2*t=t+t by omega,pow_add]
  ring

theorem character_eq_fourteen {R : Type*} [CommRing R] {t : ℕ}
    (ht : 2≤t) (z : R) (hz : z^(2*t)+z^t+1=0) :
    (∑ j ∈ range (6*t), (2:R)^profile t j*z^j)=14 := by
  have hz3 : z^(3*t)=1 := by
    have h : (z^t-1)*(z^(2*t)+z^t+1)=z^(3*t)-1 := by
      rw [show 2*t=t*2 by omega,show 3*t=t*3 by omega,pow_mul,pow_mul]
      ring
    rw [hz,mul_zero] at h
    exact sub_eq_zero.mp h.symm
  have hgeo : (∑ j ∈ range (3*t),z^j)=0 := by
    rw [geometric_three]
    have he : 1+z^t+z^(2*t)=0 := by linear_combination hz
    rw [he,mul_zero]
  have hgeo6 : (∑ j ∈ range (6*t),z^j)=0 := by
    rw [show 6*t=3*t+3*t by omega,geom_add,hgeo,mul_zero,add_zero]
  have hz4 : z^(4*t)=z^t := by
    rw [show 4*t=3*t+t by omega,pow_add,hz3,one_mul]
  rw [character_formula ht z,hgeo6,hz3,hz4]
  linear_combination 63*z*hz

theorem height_eq_profile {t j : ℕ} (ht : 2≤t) (hj : j<6*t) :
    PrimeBlock.height (eps t) j=profile t j := by
  let : NeZero (6*t) := ⟨by omega⟩
  simp only [PrimeBlock.height,eps,ZMod.val_natCast,Nat.mod_eq_of_lt hj]

theorem actual_character_eq_fourteen {R : Type*} [CommRing R] {t : ℕ}
    (ht : 2≤t) (z : R) (hz : z^(2*t)+z^t+1=0) :
    (∑ j ∈ range (6*t), (2:R)^PrimeBlock.height (eps t) j*z^j)=14 := by
  convert character_eq_fourteen ht z hz using 1
  apply sum_congr rfl
  intro j hj
  rw [height_eq_profile ht (mem_range.mp hj)]

def lowerFactor (A B t : ℕ) : ℕ := A^(2*t)+A^t*B^t+B^(2*t)

theorem lowerFactor_eq_geometric (A B t : ℕ) :
    lowerFactor A B t=BlockUnit.geometric (A^t) (B^t) 3 := by
  simp only [lowerFactor,show 2*t=t*2 by omega,pow_mul]
  norm_num [BlockUnit.geometric]
  ring

theorem lowerFactor_dvd_pow_sub {A B t : ℕ} (hBA : B≤A) :
    lowerFactor A B t ∣ A^(6*t)-B^(6*t) := by
  have h3 : lowerFactor A B t ∣ A^(3*t)-B^(3*t) := by
    rw [lowerFactor_eq_geometric]
    simpa only [←pow_mul,Nat.mul_comm t 3] using
      BlockUnit.geometric_dvd_pow_sub (Nat.pow_le_pow_left hBA t) 3
  have h6 := Nat.sub_dvd_pow_sub_pow (A^(3*t)) (B^(3*t)) 2
  apply h3.trans
  simpa only [←pow_mul,show 3*t*2=6*t by omega] using h6

/-- Exact cancellation at a lower active factor. The constant14 is retained,
so the proof works over composite moduli with zero divisors. -/
theorem lowerFactor_dvd_den_mul_base (A B W N b t : ℕ) (ht : 2≤t)
    (hB : Nat.Coprime (lowerFactor A B t) B)
    (hcancel : lowerFactor A B t ∣ b*N)
    (hnum : 2^eps t 0*N=W*BlockUnit.weightedSum A B
      (PrimeBlock.height (eps t)) (6*t)) :
    lowerFactor A B t ∣ b*W*14 := by
  let G := lowerFactor A B t
  let R := ZMod G
  have hBunit : IsUnit (B:R) := (ZMod.isUnit_iff_coprime B G).mpr hB.symm
  let β : Rˣ := ZMod.unitOfCoprime B hB.symm
  have hβ : (↑β:R)=(B:R) := ZMod.coe_unitOfCoprime B hB.symm
  let z : R := (A:R)*↑(β⁻¹)
  have hA : (A:R)=z*(B:R) := by
    dsimp [z]
    rw [←hβ]
    simp [mul_assoc]
  have hGzero : (G:R)=0 := (ZMod.natCast_eq_zero_iff G G).mpr (dvd_refl G)
  have hlift : (B:R)^(2*t)*(z^(2*t)+z^t+1)=(G:R) := by
    dsimp only [G,lowerFactor]
    push_cast
    rw [hA]
    simp only [show 2*t=t*2 by omega,pow_mul,mul_pow]
    ring
  have hz : z^(2*t)+z^t+1=0 := by
    apply (IsUnit.pow (2*t) hBunit).mul_left_cancel
    simpa only [mul_zero] using hlift.trans hGzero
  have hchar := actual_character_eq_fourteen ht z hz
  have hw := BlockUnit.weightedSum_cast_mul A B (PrimeBlock.height (eps t)) (6*t) z hA
  rw [hchar] at hw
  have hnr : (2:R)^eps t 0*(N:R)=(W:R)*
      (BlockUnit.weightedSum A B (PrimeBlock.height (eps t)) (6*t):R) := by
    have hc := congrArg (fun x : ℕ => (x:R)) hnum
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hc
  have hbN : (b:R)*(N:R)=0 := by
    have h := (ZMod.natCast_eq_zero_iff (b*N) G).mpr hcancel
    simpa only [Nat.cast_mul] using h
  have hzero : (B:R)^(6*t)*((b:R)*(W:R)*14)=0 := by
    calc
      _ = (b:R)*(W:R)*((B:R)^(6*t)*14) := by ring
      _ = (b:R)*(W:R)*((B:R)*
          (BlockUnit.weightedSum A B (PrimeBlock.height (eps t)) (6*t):R)) := by rw [hw]
      _ = (B:R)*((b:R)*((W:R)*
          (BlockUnit.weightedSum A B (PrimeBlock.height (eps t)) (6*t):R))) := by ring
      _ = (B:R)*((b:R)*((2:R)^eps t 0*(N:R))) := by rw [hnr]
      _ = (B:R)*(2:R)^eps t 0*((b:R)*(N:R)) := by ring
      _ = 0 := by rw [hbN,mul_zero]
  have hmain : (b:R)*(W:R)*14=0 :=
    (IsUnit.pow (6*t) hBunit).mul_right_eq_zero.mp hzero
  apply (ZMod.natCast_eq_zero_iff (b*W*14) G).mp
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hmain

/-- Actual words, reusing the published arbitrary-height adapters unchanged. -/
def word (t : ℕ) (u : List ℕ) (a : ℕ) : List ℕ := PrimeBlock.word u a (eps t)

theorem actual_lowerFactor_dvd {t a : ℕ} (u : List ℕ) (ht : 2≤t) (ha : 6<a)
    (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    lowerFactor (2^(u.sum+a)) (3^(u.length+1)) t ∣
      (cycleRoot (word t u a)).den*wordNumerator (BlockUnit.base u a)*14 := by
  let : NeZero (6*t) := ⟨by omega⟩
  let A := 2^(u.sum+a)
  let B := 3^(u.length+1)
  let w := word t u a
  let G := lowerFactor A B t
  have hd : 0<cycleDenominator w :=
    DyadicBlock.word_cycleDenominator_pos u (eps t) ha (eps_bound t) hgap
  have hGD : G ∣ cycleDenominatorNat w := by
    rw [show w=PrimeBlock.word u a (eps t) from rfl,
      DyadicBlock.word_cycleDenominatorNat u (eps t) ha (eps_bound t)]
    exact lowerFactor_dvd_pow_sub hgap.le
  have hG3 : Nat.Coprime G 3 :=
    ((cycleDenominatorNat_coprime_three w hd).of_dvd_right hGD).symm
  apply lowerFactor_dvd_den_mul_base A B (wordNumerator (BlockUnit.base u a))
    (wordNumerator w) (cycleRoot w).den t ht (hG3.pow_right (u.length+1))
    (hGD.trans (BlockUnit.cycle_denominator_dvd_den_mul_numerator w hd))
  exact DyadicBlock.word_numerator_identity u (eps t) ha (eps_bound t)

theorem denominator_lower_of_raw {A W b t : ℕ} (ht : 2≤t) (hA : 0<A)
    (hW : W<A^2) (h14 : 14≤A) (hraw : A^(2*t)<b*W*14) :
    A^(2*t-3)<b := by
  have hW14 : W*14<A^3 := by
    calc
      W*14 < A^2*14 := Nat.mul_lt_mul_of_pos_right hW (by decide)
      _ ≤ A^2*A := Nat.mul_le_mul_left _ h14
      _ = A^3 := by ring
  by_contra! hb
  have hu : b*W*14<A^(2*t) := by
    calc
      b*W*14 = b*(W*14) := by ring
      _ ≤ A^(2*t-3)*(W*14) := Nat.mul_le_mul_right _ hb
      _ < A^(2*t-3)*A^3 :=
        Nat.mul_lt_mul_of_pos_left hW14 (by positivity)
      _ = A^(2*t) := by rw [←pow_add]; congr 1; omega
  omega

theorem denominator_exp_lower {t a : ℕ} {u : List ℕ} (ht : 2≤t)
    (hu : ∀x∈u,0<x) (ha : 6<a) (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    (2^(u.sum+a))^(2*t-3)<(cycleRoot (word t u a)).den := by
  let A := 2^(u.sum+a)
  let B := 3^(u.length+1)
  let W := wordNumerator (BlockUnit.base u a)
  let b := (cycleRoot (word t u a)).den
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hb : 0<b := Rat.den_pos _
  have hWpos : 0<W := wordNumerator_pos (by simp [BlockUnit.base])
  have hW : W<A^2 := DyadicBlock.base_numerator_lt_square hu (by omega) hgap
  have h14 : 14≤A := by
    calc
      14 ≤ 2^7 := by decide
      _ ≤ A := Nat.pow_le_pow_right (by decide) (by omega)
  have hdiv := actual_lowerFactor_dvd u ht ha hgap
  have hlower : A^(2*t)<lowerFactor A B t := by
    dsimp only [lowerFactor]
    have hp : 0<B^(2*t) := by positivity
    omega
  have hraw : A^(2*t)<b*W*14 :=
    hlower.trans_le (Nat.le_of_dvd (by positivity) hdiv)
  exact denominator_lower_of_raw ht hA hW h14 hraw

/-- No additional base-size, norm-nonzero or unit assumption is required. -/
theorem denominator_twelfth_power_exp_bound {t a : ℕ} {u : List ℕ} (ht : 2≤t)
    (hu : ∀x∈u,0<x) (ha : 6<a) (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    2^((6*t)*(u.sum+a))<(cycleRoot (word t u a)).den^12 := by
  have h := denominator_exp_lower ht hu ha hgap
  have hp := Nat.pow_lt_pow_left h (by decide : 12≠0)
  have he : 6*t≤(2*t-3)*12 := by omega
  calc
    2^((6*t)*(u.sum+a)) ≤ 2^(((2*t-3)*12)*(u.sum+a)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he)
    _ = ((2^(u.sum+a))^(2*t-3))^12 := by simp only [←pow_mul]; congr 1; ring
    _ < _ := hp

theorem no_integral_root {t a : ℕ} {u : List ℕ} (ht : 2≤t)
    (hu : ∀x∈u,0<x) (ha : 6<a) (hgap : 3^(u.length+1)<2^(u.sum+a)) :
    (cycleRoot (word t u a)).den≠1 := by
  have h := denominator_exp_lower ht hu ha hgap
  have hp : 0<(2^(u.sum+a))^(2*t-3) := by positivity
  omega

theorem no_integral_rotated_root {t a : ℕ} {u : List ℕ} (ht : 2≤t)
    (hu : ∀x∈u,0<x) (ha : 6<a) (hgap : 3^(u.length+1)<2^(u.sum+a)) (j : ℕ) :
    (cycleRoot ((word t u a).rotate j)).den≠1 := by
  have hd : 0<cycleDenominator (word t u a) := by
    let : NeZero (6*t) := ⟨by omega⟩
    exact DyadicBlock.word_cycleDenominator_pos u (eps t) ha (eps_bound t) hgap
  rw [cycleRoot_den_list_rotate (word t u a) j hd]
  exact no_integral_root ht hu ha hgap

/-- A closed actual word itself supplies the multiplier inequality. -/
theorem no_affine_cycle {t a : ℕ} {u : List ℕ} (ht : 2≤t)
    (hu : ∀x∈u,0<x) (ha : 6<a) (x : ℕ) : ¬AffineWord (word t u a) x x := by
  intro hloop
  have hw : word t u a≠[] := by
    intro he
    have hl := PrimeBlock.word_length u a (eps t)
    change (word t u a).length=(6*t)*(u.length+1) at hl
    rw [he,List.length_nil] at hl
    have hp : 0<(6*t)*(u.length+1) := by positivity
    omega
  have hd := cycleDenominator_pos_of_affineWord hw hloop
  rw [show word t u a=PrimeBlock.word u a (eps t) from rfl,
    DyadicBlock.word_cycleDenominator u (eps t) ha (eps_bound t)] at hd
  have hpow : (3^(u.length+1):ℕ)^(6*t)<(2^(u.sum+a))^(6*t) := by
    exact_mod_cast sub_pos.mp hd
  have hgap : 3^(u.length+1)<2^(u.sum+a) := by
    by_contra! hh
    exact (not_le_of_gt hpow) (Nat.pow_le_pow_left hh (6*t))
  have hn := no_integral_root ht hu ha hgap
  have hr := cycleRoot_of_affineWord hw hloop
  apply hn
  rw [hr]
  simp

/-- The FULL-order Fourier component vanishes for this entire family. -/
theorem full_order_character_zero {t : ℕ} (ht : 2≤t) {z : ℂ}
    (hz : IsPrimitiveRoot z (6*t)) :
    (∑ j ∈ range (6*t), (2:ℂ)^profile t j*z^j)=0 := by
  have hhalf : z^(3*t)=-1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right
      (IsPrimitiveRoot.pow (by omega) hz (show 6*t=(3*t)*2 by omega))
  have hthird : IsPrimitiveRoot (z^(2*t)) 3 :=
    IsPrimitiveRoot.pow (by omega) hz (show 6*t=(2*t)*3 by omega)
  have hgeom := hz.geom_sum_eq_zero (by omega : 1<6*t)
  have hthree := hthird.geom_sum_eq_zero (by decide : 1<3)
  have he : 1+z^(2*t)+z^(4*t)=0 := by
    norm_num [Finset.sum_range_succ] at hthree
    convert hthree using 1
    rw [show 4*t=2*t*2 by omega,pow_mul]
    ring
  rw [character_formula ht z,hgeom,hhalf,he]
  ring

theorem profile_eq_three (t j : ℕ) : profile t j=3 ↔ j=0 ∨ j=3*t := by
  by_cases h : j=0 ∨ j=3*t
  · simp [profile,h]
  · by_cases h2 : j=1 ∨ j=1+2*t ∨ j=1+4*t <;> simp [profile,h,h2]

/-- No nonzero proper cyclic shift preserves the mask, despite full-order
vanishing. This is mathematical primitivity of the actual height profile. -/
theorem profile_no_period {t d : ℕ} (ht : 2≤t) (hd : 0<d) (hdg : d<6*t) :
    ∃j<6*t, profile t ((j+d)%(6*t))≠profile t j := by
  by_contra! hh
  have h0 := hh 0 (by omega)
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hdg] at h0
  have hp0 : profile t 0=3 := by simp [profile]
  rw [hp0] at h0
  have he : d=3*t := ((profile_eq_three t d).mp h0).resolve_left (by omega)
  have h1 := hh 1 (by omega)
  rw [he,Nat.mod_eq_of_lt (by omega : 1+3*t<6*t)] at h1
  have hp1 : profile t 1=6 := by
    simp [profile,show 1≠3*t by omega]
  have hpm : profile t (1+3*t)=0 := by
    simp [profile,show t≠0 by omega]
  rw [hp1,hpm] at h1
  omega

private def rotationsDecidable (w : List ℕ) : Decidable (PrimitiveRotations w) := by
  unfold PrimitiveRotations Function.Injective
  infer_instance

theorem control_word : word 3 [] 9 =
    [12,3,9,9,9,9,15,3,12,6,9,9,15,3,9,9,9,12] := by decide

theorem actual_primitive_control :
    let w := word 3 [] 9
    w.length=18 ∧ w.sum=162 ∧ (∀x∈w,0<x) ∧ PrimitiveRotations w := by
  rw [control_word]
  let := rotationsDecidable [12,3,9,9,9,9,15,3,12,6,9,9,15,3,9,9,9,12]
  decide

theorem signed_deviation_control : ∀d : Fin 17,
    (∃j : Fin 18, profile 3 j.val+3≤profile 3 ((j.val+(d.val+1))%18)) ∧
      (∃j : Fin 18, profile 3 ((j.val+(d.val+1))%18)+3≤profile 3 j.val) := by
  decide

/-- The lower active modulus can share a genuine factor7 with the loss14.
Dropping the loss would be false even for this actual twelve-step word. -/
theorem nonunit_loss_control :
    let b := (cycleRoot (word 2 [] 7)).den
    let M := lowerFactor (2^7) 3 2
    b=2059919326987925 ∧ M=268582993 ∧ Nat.gcd M 14=7 ∧
      ¬M∣b ∧ M∣b*14 := by
  dsimp only
  have hw : word 2 [] 7=[10,1,7,7,13,4,4,7,13,1,7,10] := by decide
  rw [hw,cycleRoot_den _ (by decide : 0<cycleDenominator [10,1,7,7,13,4,4,7,13,1,7,10])]
  decide

end CollatzConjecture.LowerActiveBlock
