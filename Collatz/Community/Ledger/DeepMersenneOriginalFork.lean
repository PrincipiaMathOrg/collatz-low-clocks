import Collatz.Community.Ledger.DeepMersenneMixedPurchase
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.SharpRow18717Residual4Deletion
import Collatz.Ledger.OddMergerObstruction
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A single budget for two ordinary paths at the original sparse price

Each endpoint receives one binary-length budget for the sum of forward steps
and steps from a paid positive label. The constructed Mersenne receipts pass
this test. On the upper arm one forward step already suffices, while the
exhibited donor misses the original endpoint throughout the direct search.
The fixed-height construction occupies a precisely counted class in the
normalized exponent.
-/

namespace CollatzConjecture.DeepMersenneExponentClasses

private theorem two_pow_modEq_iff (h i j : ℕ) :
    2^i ≡ 2^j [MOD 3^(h+1)] ↔ i ≡ j [MOD 2*3^h] := by
  let u : (ZMod (3^(h+1)))ˣ := ZMod.unitOfCoprime 2
    ((show Nat.Coprime 2 3 by decide).pow_right (h+1))
  have hu : (u : ZMod (3^(h+1))) = 2 := ZMod.coe_unitOfCoprime _ _
  have unitEq : (2 : ZMod (3^(h+1)))^i = 2^j ↔ u^i = u^j := by
    constructor
    · intro e
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, hu] using e
    · intro e
      simpa only [Units.val_pow_eq_pow_val, hu] using congrArg Units.val e
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [unitEq, pow_eq_pow_iff_modEq]
  rw [show orderOf u = 2*3^h from Monks.order_two_ternary h]

/-- The natural cofactor on the normalized exponent ray, including s = 0. -/
def cofactor (p s : ℕ) : ℕ := (2^(2*3^p*s)-1)/3^(p+1)

theorem cofactor_spec (p s : ℕ) : 3^(p+1)*cofactor p s+1 = 2^(2*3^p*s) := by
  have base : 2^(2*3^p*s) ≡ 1 [MOD 3^(p+1)] := by
    simpa only [pow_zero] using
      (two_pow_modEq_iff p (2*3^p*s) 0).2 (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _))
  have pos : 1≤2^(2*3^p*s) := Nat.one_le_pow _ _ (by decide)
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_exists_eq_add pos).mp base.symm
  unfold cofactor
  rw [hw, show 1+3^(p+1)*w-1 = 3^(p+1)*w by omega,
    Nat.mul_div_cancel_left _ (by positivity : 0<3^(p+1))]
  omega

theorem cofactor_unique (p s w : ℕ) :
    3^(p+1)*w+1=2^(2*3^p*s) ↔ w=cofactor p s := by
  rw [← cofactor_spec p s, Nat.add_right_cancel_iff]
  exact Nat.mul_right_inj (by positivity)

/-- At each depth the 3-adic distance between two cofactors equals that
between their normalized exponents. -/
theorem cofactor_modEq_iff (p H s t : ℕ) :
    cofactor p s ≡ cofactor p t [MOD 3^H] ↔ s ≡ t [MOD 3^H] := by
  let A := 3^(p+1)
  let P := 2*3^p
  have aPos : A≠0 := by dsimp [A]; positivity
  have pPos : P≠0 := by dsimp [P]; positivity
  have full : A*3^H = 3^(p+H+1) := by
    dsimp [A]; rw [← pow_add]; congr 1; omega
  have per : P*3^H = 2*3^(p+H) := by dsimp [P]; rw [pow_add]; ring
  calc
    _ ↔ A*cofactor p s+1 ≡ A*cofactor p t+1 [MOD A*3^H] :=
      ⟨fun h => (h.mul_left' A).add_right 1,
       fun h => Nat.ModEq.mul_left_cancel' aPos (Nat.ModEq.add_right_cancel' 1 h)⟩
    _ ↔ 2^(P*s) ≡ 2^(P*t) [MOD 3^(p+H+1)] := by
      rw [full, show A*cofactor p s+1=2^(P*s) from cofactor_spec p s,
        show A*cofactor p t+1=2^(P*t) from cofactor_spec p t]
    _ ↔ P*s ≡ P*t [MOD P*3^H] := by rw [per]; exact two_pow_modEq_iff (p+H) _ _
    _ ↔ _ := Nat.ModEq.mul_left_cancel_iff' pPos

/-- Reduction of the cofactor map is a permutation at each ternary precision. -/
noncomputable def cofactorPermutation (p H : ℕ) : Equiv.Perm (Fin (3^H)) := by
  let f (s : Fin (3^H)) : Fin (3^H) :=
    ⟨cofactor p s % 3^H, Nat.mod_lt _ (by positivity)⟩
  have inj : Function.Injective f := by
    intro s t h
    have hm : cofactor p s ≡ cofactor p t [MOD 3^H] := congrArg Fin.val h
    exact Fin.ext (((cofactor_modEq_iff p H _ _).mp hm).eq_of_lt_of_lt s.isLt t.isLt)
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

/-- The unique least nonnegative exponent representative for a target residue. -/
noncomputable def exponentResidue (p H b : ℕ) : Fin (3^H) :=
  (cofactorPermutation p H).symm ⟨b % 3^H, Nat.mod_lt _ (by positivity)⟩

theorem exponentResidue_spec (p H b : ℕ) :
    cofactor p (exponentResidue p H b) ≡ b [MOD 3^H] := by
  exact congrArg Fin.val ((cofactorPermutation p H).apply_symm_apply
    ⟨b % 3^H, Nat.mod_lt _ (by positivity)⟩)

theorem cofactor_class (p H b s : ℕ) :
    cofactor p s ≡ b [MOD 3^H] ↔ s ≡ exponentResidue p H b [MOD 3^H] := by
  have hit := exponentResidue_spec p H b
  exact ⟨fun h => (cofactor_modEq_iff p H _ _).mp (h.trans hit.symm),
    fun h => ((cofactor_modEq_iff p H _ _).mpr h).trans hit⟩

/-- A compatible cofactor puts the normalized exponent in the reduction
modulo 243 of the full-depth class, even for the smallest exponents. -/
theorem parent_class (L H b s : ℕ) (hH : 5≤H) (row : 2^L*b ≡ 17 [MOD 243]) :
    2^L*cofactor (L+1) s ≡ 17 [MOD 243] ↔ s ≡ exponentResidue (L+1) H b [MOD 243] := by
  let r := exponentResidue (L+1) H b
  have hit : cofactor (L+1) r ≡ b [MOD 243] :=
    (exponentResidue_spec (L+1) H b).of_dvd (pow_dvd_pow 3 hH)
  have base := (hit.mul_left (2^L)).trans row
  have cop : (243 : ℕ).Coprime (2^L) := (show Nat.Coprime 243 2 by decide).pow_right L
  exact ⟨fun h => (cofactor_modEq_iff (L+1) 5 s r).mp
    (Nat.ModEq.cancel_left_of_coprime cop (h.trans base.symm)),
    fun h => (((cofactor_modEq_iff (L+1) 5 s r).mpr h).mul_left (2^L)).trans base⟩

theorem actual_parent_iff (L s : ℕ) :
    (∃ k : ℕ, 243*k+17=2^L*cofactor (L+1) s) ↔ 2^L*cofactor (L+1) s ≡ 17 [MOD 243] := by
  let x := 2^L*cofactor (L+1) s
  change (∃ k : ℕ, 243*k+17=x) ↔ x ≡ 17 [MOD 243]
  constructor
  · rintro ⟨k,h⟩
    rw [← h]
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 243 k)).add_right 17
  · intro h
    have low : 17≤x := by
      have eq : x%243=17 := h
      simpa only [eq] using Nat.mod_le x 243
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add low).mp h.symm
    exact ⟨k, by omega⟩

/-- The exact count in every initial exponent interval, including a partial period. -/
theorem cofactor_count (p H b T : ℕ) :
    Nat.count (fun s => cofactor p s ≡ b [MOD 3^H]) T =
    T/3^H + if (exponentResidue p H b : ℕ) < T % 3^H then 1 else 0 := by
  have eq : (fun s => cofactor p s ≡ b [MOD 3^H]) =
      (fun s => s ≡ exponentResidue p H b [MOD 3^H]) :=
    funext fun s => propext (cofactor_class p H b s)
  classical
  simp_rw [eq]
  simpa only [Nat.mod_eq_of_lt (exponentResidue p H b).isLt] using
    Nat.count_modEq_card T (by positivity : 0<3^H) (exponentResidue p H b)

/-- Among every integral number of full cofactor periods there is exactly
one hit per period and 3^(H-5) actual compatible exponents per period. -/
theorem complete_period_counts (L H b j : ℕ) (hH : 5≤H) (row : 2^L*b ≡ 17 [MOD 243]) :
    Nat.count (fun s => cofactor (L+1) s ≡ b [MOD 3^H]) (3^H*j)=j ∧
    Nat.count (fun s => 2^L*cofactor (L+1) s ≡ 17 [MOD 243]) (3^H*j)=3^(H-5)*j := by
  constructor
  · rw [cofactor_count]
    simp [Nat.mul_div_cancel_left _ (by positivity : 0<3^H)]
  · have eq : (fun s => 2^L*cofactor (L+1) s ≡ 17 [MOD 243]) =
        (fun s => s ≡ exponentResidue (L+1) H b [MOD 243]) :=
      funext fun s => propext (parent_class L H b s hH row)
    classical
    simp_rw [eq]
    rw [Nat.count_modEq_card _ (by decide : 0<243)]
    have pow : 3^H = 243*3^(H-5) := by
      change 3^H=3^5*3^(H-5)
      rw [← pow_add]; congr 1; omega
    have len : 3^H*j=243*(3^(H-5)*j) := by rw [pow,Nat.mul_assoc]
    rw [len, Nat.mul_div_cancel_left _ (by decide)]
    simp

theorem cofactor_strictMono (p : ℕ) : StrictMono (cofactor p) := by
  intro s t st
  have e := Nat.mul_lt_mul_of_pos_left st (by positivity : 0<2*3^p)
  have h := Nat.pow_lt_pow_right (by decide : 1<2) e
  rw [← cofactor_spec, ← cofactor_spec] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ h)

theorem exponent_le_cofactor (p s : ℕ) : s≤cofactor p s := (cofactor_strictMono p).id_le s

open Filter
open scoped Topology

private theorem congruence_density (r Q : ℕ) (pos : 0<Q) :
    Tendsto (fun T : ℕ => (Nat.count (fun s => s ≡ r [MOD Q]) T : ℝ)/T)
      atTop (𝓝 (1/(Q:ℝ))) := by
  let cnt (T : ℕ) := Nat.count (fun s => s ≡ r [MOD Q]) T
  have bounds : ∀ᶠ T : ℕ in atTop,
      1/(Q:ℝ)-1/T ≤ (cnt T:ℝ)/T ∧ (cnt T:ℝ)/T ≤ 1/(Q:ℝ)+1/T := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
    have qT : (0:ℝ)<T := by exact_mod_cast hT
    have qQ : (0:ℝ)<Q := by exact_mod_cast pos
    have approx : T/Q ≤ cnt T ∧ cnt T ≤ T/Q+1 := by
      dsimp [cnt]
      rw [Nat.count_modEq_card T pos r]
      split <;> omega
    have rem := Nat.mod_lt T pos
    have dec := Nat.mod_add_div T Q
    have lowN : T ≤ Q*cnt T+Q := by
      have h := Nat.mul_le_mul_left Q approx.1
      omega
    have highN : Q*cnt T ≤ T+Q := by
      have h := Nat.mul_le_mul_left Q approx.2
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    have low : (T:ℝ) ≤ (Q:ℝ)*(cnt T:ℝ)+Q := by exact_mod_cast lowN
    have high : (Q:ℝ)*(cnt T:ℝ) ≤ T+Q := by exact_mod_cast highN
    constructor <;> field_simp [qQ,qT] <;> nlinarith only [low,high]
  have err : Tendsto (fun T : ℕ => 1/(T:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have cen := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := 1/(Q:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun T:ℕ => 1/(Q:ℝ)-1/T)
    (h:=fun T:ℕ => 1/(Q:ℝ)+1/T)
  · simpa only [sub_zero] using cen.sub err
  · simpa only [add_zero] using cen.add err
  · exact bounds.mono fun _ h => h.1
  · exact bounds.mono fun _ h => h.2

/-- Natural density in the normalized exponent s. -/
theorem normalized_density (p H b : ℕ) :
    Tendsto (fun T : ℕ => (Nat.count (fun s => cofactor p s ≡ b [MOD 3^H]) T : ℝ)/T)
      atTop (𝓝 (1/(3:ℝ)^H)) := by
  have eq : (fun s => cofactor p s ≡ b [MOD 3^H]) =
      (fun s => s ≡ exponentResidue p H b [MOD 3^H]) :=
    funext fun s => propext (cofactor_class p H b s)
  classical
  simp_rw [eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    congruence_density (exponentResidue p H b) (3^H) (by positivity)

/-- Relative density in the normalized exponent among those admitting the
actual parent equation 243*k+17=2^L*w. -/
theorem relative_parent_density (L H b : ℕ) (hH : 5≤H) (row : 2^L*b ≡ 17 [MOD 243]) :
    Tendsto (fun T : ℕ =>
      (Nat.count (fun s => cofactor (L+1) s ≡ b [MOD 3^H]) T : ℝ) /
      (Nat.count (fun s => 2^L*cofactor (L+1) s ≡ 17 [MOD 243]) T : ℝ))
      atTop (𝓝 (1/(3:ℝ)^(H-5))) := by
  have eq : (fun s => 2^L*cofactor (L+1) s ≡ 17 [MOD 243]) =
      (fun s => s ≡ exponentResidue (L+1) H b [MOD 243]) :=
    funext fun s => propext (parent_class L H b s hH row)
  classical
  simp_rw [eq]
  have den := congruence_density (exponentResidue (L+1) H b) 243 (by decide)
  have limit := (normalized_density (L+1) H b).div den (by norm_num)
  have val : (1/(3:ℝ)^H)/(1/(243:ℝ)) = 1/3^(H-5) := by
    have pow : (3:ℝ)^H=243*3^(H-5) := by
      rw [show (243:ℝ) = 3^5 by norm_num, ← pow_add]; congr 1; omega
    rw [pow]; field_simp
  push_cast at limit
  rw [val] at limit
  refine limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with T hT
  exact div_div_div_cancel_right₀ (by positivity : (T:ℝ)≠0) _ _


end CollatzConjecture.DeepMersenneExponentClasses

namespace CollatzConjecture.DeepMersenneNoDirect

open Function TriplingProfile214ThickOriginalS

abbrev crossing (k : ℕ) := 67+972*k
abbrev upper (k : ℕ) := 9*(10+144*k)-1

private theorem upper_step (k : ℕ) : shortcutStep (upper k)=2*crossing k := by
  change T (upper k)=2*crossing k
  rw [show upper k=2*(44+648*k)+1 by unfold upper;omega,odd_step]
  unfold crossing;omega

private theorem odd_value {m i v : ℕ} (hi : i ≤ m) (hv : 0<v) :
    shortcutStep^[i] (2^m*v-1)=3^i*2^(m-i)*v-1 := by
  have split : 2^m*v=2^i*(2^(m-i)*v) := by
    rw [←Nat.mul_assoc,←pow_add];congr 2;omega
  rw [split,odd_run_endpoint i _ (by positivity),Nat.mul_assoc]

private theorem halve {a j : ℕ} (v : ℕ) (hj : j ≤ a) :
    shortcutStep^[j] (2^a*v)=2^(a-j)*v := by
  have split : 2^a*v=2^j*(2^(a-j)*v) := by
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hj]
  rw [split,shortcutFork_halvings]

/-- Every point of a sufficiently long odd tower avoids the original upper. -/
theorem odd_tower_avoids {m v k i : ℕ} (hm : 4 ≤ m) (hv : 0<v) (hi : i ≤ m) :
    shortcutStep^[i] (2^m*v-1) ≠ upper k := by
  rw [odd_value hi hv]
  have pos : 0<3^i*2^(m-i)*v := by positivity
  unfold upper
  intro eqn
  by_cases threes : 3 ≤ i
  · have dvd : 27 ∣ 3^i*2^(m-i)*v :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 threes) _) _
    omega
  · have twos : (4:ℕ) ∣ 2^(m-i) := pow_dvd_pow 2 (show 2 ≤ m-i by omega)
    have dvd : 4 ∣ 3^i*2^(m-i)*v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right twos _) _
    omega

/-- Four ternary digits of the address already force three or more halvings. -/
theorem address_large {H a u k : ℕ} (long : 4 ≤ H) (address : 3^H*u=2^a*crossing k+1) :
    3 ≤ a := by
  have dvd : 81 ∣ 3^H*u := dvd_mul_of_dvd_left (pow_dvd_pow 3 long) _
  rw [address] at dvd
  by_contra! short
  interval_cases a <;> norm_num [crossing] at dvd <;> omega

/-- Exact clocks at the first upper iterate and at the crossing. Every preceding
clock on the exhibited label misses the unadvanced upper endpoint. -/
theorem address_prefix {H a u k : ℕ} (hu : 0<u) (ha : 2 ≤ a)
    (address : 3^H*u=2^a*crossing k+1) :
    shortcutStep^[H+(a-1)] (2^H*u-1)=shortcutStep (upper k) ∧
    shortcutStep^[H+a] (2^H*u-1)=crossing k ∧
    ∀ i < H+a, shortcutStep^[i] (2^H*u-1) ≠ upper k := by
  let y:=2^H*u-1
  have top : shortcutStep^[H] y=2^a*crossing k := by
    dsimp [y];rw [odd_run_endpoint H u hu,address];omega
  have leg (j : ℕ) (hj : j ≤ a) :
      shortcutStep^[H+j] y=2^(a-j)*crossing k := by
    rw [Nat.add_comm H j,iterate_add_apply,top,halve _ hj]
  constructor
  · change shortcutStep^[H+(a-1)] y=_
    rw [leg _ (by omega),show a-(a-1)=1 by omega,pow_one,upper_step]
  constructor
  · simpa only [Nat.sub_self,pow_zero,one_mul] using leg a le_rfl
  intro i hi
  change shortcutStep^[i] y≠upper k
  by_cases early : i<H
  · by_cases deep : 2 ≤ H-i
    · have vp : 0<3^i*2^(H-i)*u := by positivity
      have d : 4 ∣ 3^i*2^(H-i)*u :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 deep) _) _
      dsimp [y];rw [odd_value early.le hu];unfold upper;omega
    · intro hit
      have last : i+1=H := by omega
      have next : shortcutStep^[i+1] y=shortcutStep (upper k) := by rw [iterate_succ_apply',hit]
      rw [last,top,upper_step] at next
      have block : 4 ≤ 2^a := Nat.pow_le_pow_right (n:=2) (by decide) ha
      have scale:=Nat.mul_le_mul_right (crossing k) block
      have pos : 0<crossing k := by unfold crossing;omega
      omega
  · have eq : i=H+(i-H) := by omega
    have active : (2:ℕ) ∣ 2^(a-(i-H)) := dvd_pow_self 2 (by omega)
    have even:=dvd_mul_of_dvd_left active (crossing k)
    have node:=leg (i-H) (by omega)
    rw [←eq] at node
    rw [node]
    unfold upper;omega

/-- An avoidance certificate after the crossing extends to the entire forward
orbit segment, including the earlier one-step meeting. -/
theorem no_direct_of_tail {H a u k J : ℕ} (hu : 0<u) (ha : 2 ≤ a)
    (address : 3^H*u=2^a*crossing k+1)
    (tail : ∀ j ≤ J, shortcutStep^[j] (crossing k)≠upper k) :
    ∀ i ≤ H+a+J, shortcutStep^[i] (2^H*u-1)≠upper k := by
  obtain ⟨_,cross,early⟩:=address_prefix hu ha address
  intro i hi
  by_cases before : i<H+a
  · exact early i before
  · rw [show i=(i-(H+a))+(H+a) by omega,iterate_add_apply,cross]
    exact tail _ (by omega)

private theorem crossing_shape {d w k : ℕ} (row : 243*k+17=2^d*w) :
    crossing k=2^(d+2)*w-1 := by
  have f : 2^(d+2)*w=4*(2^d*w) := by rw [pow_add];ring
  unfold crossing;omega

/-- On cofactor one the whole first tower avoids the upper endpoint. -/
theorem pure_tail {d k : ℕ} (hd : 2 ≤ d) (row : 243*k+17=2^d) :
    ∀ j ≤ d+2, shortcutStep^[j] (crossing k)≠upper k := by
  rw [crossing_shape (w:=1) (by simpa using row)]
  exact fun _ hi => odd_tower_avoids (by omega) one_pos hi

/-- Both odd towers in the physical deep lift avoid the upper endpoint.
The intervening even step lands at the start of the second tower. -/
theorem mixed_tail {L e w k : ℕ} (hL : 2 ≤ L) (he : 5 ≤ e) (hw : 0<w)
    (mersenne : 3^(L+2)*w+1=2^e) (row : 243*k+17=2^L*w) :
    ∀ j ≤ L+2+e, shortcutStep^[j] (crossing k)≠upper k := by
  have shape:=crossing_shape row
  have crest : shortcutStep^[L+2] (crossing k)=3^(L+2)*w-1 := by
    rw [shape,odd_run_endpoint (L+2) w hw]
  have even : 3^(L+2)*w-1=2*(2^(e-1)-1) := by
    have pw : 2^e=2*2^(e-1) := by rw [←pow_succ'];congr 1;omega
    have pos : 0<(2:ℕ)^(e-1) := by positivity
    omega
  have start : shortcutStep^[L+2+1] (crossing k)=2^(e-1)*1-1 := by
    rw [iterate_succ_apply',crest,even,
      show shortcutStep (2*(2^(e-1)-1))=2^(e-1)-1 from even_step _,mul_one]
  intro j hj
  by_cases clock : j ≤ L+2
  · rw [shape];exact odd_tower_avoids (by omega) hw clock
  · rw [show j=(j-(L+2+1))+(L+2+1) by omega,iterate_add_apply,start]
    exact odd_tower_avoids (by omega) one_pos (by omega)

private theorem horizon_of_lt {k n : ℕ} (big : 10+144*k < 2^n) :
    (10+144*k).log2+1 ≤ n := by
  have top := (Nat.le_log2 (by omega : 10+144*k≠0)).mp (le_refl (10+144*k).log2)
  by_contra! early
  have p := Nat.pow_le_pow_right (n:=2) (by decide) (show n ≤ (10+144*k).log2 by omega)
  omega

/-- The first upper iterate is shared, while this label misses the upper
endpoint at every clock in the original direct-search range. -/
theorem pure_no_direct {H a u d k : ℕ} (hu : 0<u) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (address : 3^H*u=2^a*crossing k+1) (row : 243*k+17=2^d) :
    shortcutStep^[H+(a-1)] (2^H*u-1)=shortcutStep (upper k) ∧
    ∀ i ≤ (10+144*k).log2+1, shortcutStep^[i] (2^H*u-1)≠upper k := by
  refine ⟨(address_prefix hu ha address).1,?_⟩
  have horizon:=horizon_of_lt (k:=k) (n:=d) (by omega)
  have wall:=no_direct_of_tail hu ha address (pure_tail hd row)
  exact fun i hi => wall i (by omega)

/-- The same strict separation holds through the original direct-search
horizon on every deep mixed Mersenne lift with the given address. -/
theorem mixed_no_direct {H a u L e w k : ℕ} (hu : 0<u) (ha : 2 ≤ a) (hL : 2 ≤ L)
    (he : 5 ≤ e) (hw : 0<w) (address : 3^H*u=2^a*crossing k+1)
    (mersenne : 3^(L+2)*w+1=2^e) (row : 243*k+17=2^L*w) :
    shortcutStep^[H+(a-1)] (2^H*u-1)=shortcutStep (upper k) ∧
    ∀ i ≤ (10+144*k).log2+1, shortcutStep^[i] (2^H*u-1)≠upper k := by
  refine ⟨(address_prefix hu ha address).1,?_⟩
  have wp : w ≤ 3^(L+2)*w := Nat.le_mul_of_pos_left _ (by positivity)
  have lift : 2^L*w < 2^L*2^e := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hz:=horizon_of_lt (k:=k) (n:=L+e) (by rw [pow_add];omega)
  have wall:=no_direct_of_tail hu ha address (mixed_tail hL he hw mersenne row)
  exact fun i hi => wall i (by omega)

/-- The specified positive label pays the original price, meets the first
upper iterate within the total bit clock, and misses the unadvanced upper
at every permitted direct clock. -/
def PaidFirstStepWithoutDirectHit (B y clock : ℕ) : Prop :=
  0<y ∧ 196609*y ≤ B ∧ clock+1 ≤ B.log2+1 ∧
  shortcutStep^[clock] y=shortcutStep (9*B-1) ∧
  ∀ i ≤ B.log2+1, shortcutStep^[i] y≠9*B-1

/-- Every already constructed mixed purchase exhibits this separation. -/
theorem purchase_witness {L N : ℕ} (p : DeepMersenneMixedPurchase.Purchase L N) :
    PaidFirstStepWithoutDirectHit (10+144*p.k) (2^p.H*p.u-1) (p.H+(p.a-1)) := by
  have high:=p.height
  have long:=p.affordable
  have clock:=p.clock
  have ha:=address_large (by omega : 4 ≤ p.H) p.address
  have scale : 3 ≤ 3^(L+1)*p.s :=
    (Nat.pow_le_pow_right (n:=3) (by decide) (show 1 ≤ L+1 by omega)).trans
      (Nat.le_mul_of_pos_right _ p.s_pos)
  have ex : p.e=2*(3^(L+1)*p.s) := p.exponent.trans (by ring)
  obtain ⟨pos,fee,_⟩:=DeepMersenneMixedPurchase.receipt p.u_pos long p.address
  have miss:=mixed_no_direct p.u_pos (by omega) (by omega) (by omega) p.w_pos p.address p.mersenne p.row
  exact ⟨pos,fee,by omega,miss⟩

/-- Every index of the published pure exponent progression has its exhibited
funded label meeting at one upper step and missing all direct clocks. -/
theorem pure_progression_witnesses (N bound : ℕ) :
    ∃ a H d₀ : ℕ, N ≤ a ∧ 2*(a+21) ≤ H ∧ bound<d₀ ∧ 77 ≤ d₀ ∧
    ∀ t : ℕ, let d:=d₀+2*3^(H-1)*t
      ∃ k u : ℕ, 243*k+17=2^d ∧ 3^N ∣ k ∧ 0<u ∧ 3^H*u=2^a*crossing k+1 ∧
        PaidFirstStepWithoutDirectHit (10+144*k) (2^H*u-1) (H+(a-1)) := by
  obtain ⟨a,H,d₀,ac,long,_,below,deep,progression⟩ :=
    DeepMersenneMixedPurchase.pure_exponent_progression N bound
  refine ⟨a,H,d₀,ac,long,below,deep,?_⟩
  intro t
  obtain ⟨k,u,row,center,up,address,clock⟩:=progression t
  have ha:=address_large (by omega : 4 ≤ H) address
  have miss:=pure_no_direct up (by omega) (by omega) address row
  obtain ⟨pos,fee,_⟩:=DeepMersenneMixedPurchase.receipt up long address
  exact ⟨k,u,row,center,up,address,pos,fee,by omega,miss⟩

end CollatzConjecture.DeepMersenneNoDirect

namespace CollatzConjecture.MixedBudgetWitness

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingShortAncestorResidual
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def decoded (c : ℕ × ℕ × String) := readRows c.1 c.2.1 (unpack c.2.2)

private theorem from_chunk {r : RequestRay} (i : ℕ) (hi : i<chunks.length)
    (hr : r∈decoded (chunks[i])) : r∈paperRequests := by
  change r∈initialRequests ++ chunks.flatMap decoded
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨chunks[i],List.getElem_mem hi,hr⟩)

theorem test4_of_upper_misses {k B : ℕ} (row : 10+144*k=B)
    (clock : TriplingSymmetricResidual.clock B=B.log2+1)
    (fw : ResistantTwoBlockNative.forwardCheck B (9*B-1)=false)
    (bank : TriplingExactWordDecision.bank B (6*B-1)=false)
    (inv : search B (B.log2+1) (9*B-1)=false) :
    TriplingFullHorizonResidual.test4 k=false := by
  have short : shortAncestor B (9*B-1)=false := by rw [← reverse_search_eq]; exact inv
  delta TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
    TriplingSymmetricResidual.pairSearch TriplingFullHorizonResidual.fullPair
  dsimp only
  simp only [row,clock,fw,bank,inv,short,Bool.or_false,Bool.and_false]

/-- A paid ordinary donor meets the designated endpoint inside one shared sum of clocks. -/
def PaidMeeting (B x : ℕ) : Prop := ∃ i j y : ℕ,
  0<y ∧ 196609*y≤B ∧ i+j≤B.log2+1 ∧ shortcutStep^[i] x=shortcutStep^[j] y

def index : ℕ := 142500120
def B : ℕ := 10+144*index
def paperRay : RequestRay := ⟨1883167,995328,10+144*1412376,144*746496⟩

/-- Zero-based paper row 15341 is in chunk 239. At index 189 its source
survives every clock in the original paper test. -/
theorem source_certificate : paperRay∈paperRequests ∧
    parent paperRay 189=B ∧ source paperRay 189=190000159 ∧
    Nat.size (source paperRay 189)=28 ∧
    drops (source paperRay 189) (Nat.size (source paperRay 189)) (source paperRay 189)=false := by
  exact ⟨from_chunk 239 (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem witness_sparse : S B := by
  obtain ⟨mem,row,_,_,stays⟩ := source_certificate
  change sparse Nat.size paperRequests B=true
  rw [← row]
  exact sparse_of_request mem (by decide +kernel) (by decide +kernel) stays

/-- The lower-only visit and the genuinely mixed upper meeting both fit the
original parent horizon 35. The two paid donor values are distinct. -/
theorem receipt_values : B=20520017290 ∧ B.log2+1=35 ∧ B/196609=104369 ∧
    shortcutStep^[28] B=55727 ∧ 196609*55727≤B ∧
    shortcutStep^[33] (9*B-1)=141059 ∧ shortcutStep 94039=141059 ∧
    196609*94039≤B ∧
    (∀ i : Fin 36, (141059 : ℕ) ≤ (shortcutStep^[(i:ℕ)] (9*B-1) : ℕ)) := by
  decide +kernel

theorem both_paid_meetings : PaidMeeting B B ∧ PaidMeeting B (9*B-1) := by
  exact ⟨⟨28,0,55727,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,
    ⟨33,1,94039,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩⟩

/-- Even with two independent clocks running through the full horizon, the
two original endpoint windows do not intersect. -/
theorem endpoint_windows_disjoint : ∀ i j : Fin 36,
    shortcutStep^[(i:ℕ)] B ≠ shortcutStep^[(j:ℕ)] (9*B-1) := by
  decide +kernel

/-- The historical lower forward check accepts, while the upper forward
check, both word banks, and both pure inverse searches reject. -/
theorem historical_components :
    ResistantTwoBlockNative.forwardCheck B B=true ∧
    ResistantTwoBlockNative.forwardCheck B (9*B-1)=false ∧
    TriplingExactWordDecision.bank B B=false ∧
    TriplingExactWordDecision.bank B (6*B-1)=false ∧
    search B (B.log2+1) B=false ∧ search B (B.log2+1) (9*B-1)=false := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  all_goals rw [← TriplingResidual4Witness.prunedSearch_eq]; decide +kernel

theorem historical_miss : TriplingFullHorizonResidual.test4 index=false := by
  obtain ⟨_,up,_,bank,_,inv⟩ := historical_components
  exact test4_of_upper_misses rfl (by decide +kernel) up bank inv

theorem witness_residual4 : TriplingFullHorizonResidual.Residual4 B := by
  change TriplingFullHorizonResidual.test4 (B/144)=false
  rw [show B/144=index by decide +kernel]
  exact historical_miss

/-- Strict separation on an actual sparse parent, with disjoint endpoint
windows and a paid mixed receipt on each arm. -/
theorem strict_separation :
    S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    PaidMeeting B B ∧ PaidMeeting B (9*B-1) ∧
    ∀ i j : Fin 36, shortcutStep^[(i:ℕ)] B ≠ shortcutStep^[(j:ℕ)] (9*B-1) :=
  ⟨witness_sparse,witness_residual4,both_paid_meetings.1,both_paid_meetings.2,
    endpoint_windows_disjoint⟩

end CollatzConjecture.MixedBudgetWitness

namespace CollatzConjecture.SparseOneUpperForkWitness

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingShortAncestorResidual
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def k : ℕ := 12070354093200011643330631
def B : ℕ := 10+144*k
def donor : ℕ := 8374150491644681519103
def paperRay : RequestRay := ⟨546535,497664,1383418,1259712⟩
def sourceIndex : ℕ := 1379784418518519849488
private def decoded (c : ℕ × ℕ × String) := readRows c.1 c.2.1 (unpack c.2.2)

/-- Zero-based row 3197 lies in chunk 49. Its actual source survives its
entire original bit-length window. -/
theorem source_certificate : paperRay∈paperRequests ∧ parent paperRay sourceIndex=B ∧
    source paperRay sourceIndex=686669032857600662376142567 ∧
    Nat.size (source paperRay sourceIndex)=90 ∧
    drops (source paperRay sourceIndex) (Nat.size (source paperRay sourceIndex))
      (source paperRay sourceIndex)=false := by
  have hi : 49<chunks.length := by decide +kernel
  have hr : paperRay∈decoded (chunks[49]'(by decide +kernel)) := by decide +kernel
  have mem : paperRay∈paperRequests := by
    change paperRay∈initialRequests ++ chunks.flatMap decoded
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨chunks[49],List.getElem_mem hi,hr⟩)
  exact ⟨mem,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem sparse_parent : S B := by
  obtain ⟨mem,row,_,_,live⟩:=source_certificate
  change sparse Nat.size paperRequests B=true
  rw [←row]
  exact sparse_of_request mem (by decide +kernel) (by decide +kernel) live

/-- The selected representative, its odd tower and the thirteen-step suffix. -/
theorem arithmetic_address : k=25621188592262653963120+453*3^47 ∧
    65536*k+4517=3^47*29750959 ∧ donor=2^48*29750959-1 ∧
    shortcutStep^[48] donor=196608*k+13550 ∧
    shortcutStep^[13] (196608*k+13550)=shortcutStep (9*B-1) := by
  decide +kernel

theorem receipt : B=1738130989420801676639610874 ∧ B.log2+1=91 ∧
    0<donor ∧ 196609*donor≤B ∧ 1+61≤B.log2+1 ∧
    shortcutStep (9*B-1)=23464768357180822634634746798 ∧
    shortcutStep^[61] donor=shortcutStep (9*B-1) ∧
    shortcutOddCount 61 donor=52 ∧
    shortcutStep^[85] B=4916155026710119223282 ∧ 196609*4916155026710119223282≤B := by
  decide +kernel

theorem upper_historical_misses :
    ResistantTwoBlockNative.forwardCheck B (9*B-1)=false ∧
    TriplingExactWordDecision.bank B (6*B-1)=false ∧ search B (B.log2+1) (9*B-1)=false := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [←TriplingResidual4Witness.prunedSearch_eq]
  decide +kernel

/-- Every positive paid donor misses the unadvanced upper within the original
binary clock, including the exhibited donor that meets its first iterate. -/
theorem no_direct_upper {y j : ℕ} (yp : 0<y) (paid : 196609*y≤B) (clock : j≤B.log2+1) :
    shortcutStep^[j] y≠9*B-1 := by
  intro orbit
  have found := (search_iff B (B.log2+1) (9*B-1)).mpr ⟨y,j,yp,paid,clock,orbit⟩
  rw [upper_historical_misses.2.2] at found
  contradiction

theorem residual : TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨forward,bank,inv⟩:=upper_historical_misses
  have row : 10+144*k=B := rfl
  have miss := MixedBudgetWitness.test4_of_upper_misses row (by decide +kernel) forward bank inv
  change TriplingFullHorizonResidual.test4 (B/144)=false
  rw [show B/144=k by decide +kernel]
  exact miss

theorem endpoint_windows_disjoint : ∀ i j : Fin 92,
    shortcutStep^[(i:ℕ)] B ≠ shortcutStep^[(j:ℕ)] (9*B-1) := by
  decide +kernel

theorem one_step_witness : S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    0<donor ∧ 196609*donor≤B ∧ 1+61≤B.log2+1 ∧
    shortcutStep^[61] donor=shortcutStep (9*B-1) ∧
    ∀ y j : ℕ, 0<y → 196609*y≤B → j≤B.log2+1 → shortcutStep^[j] y≠9*B-1 := by
  obtain ⟨_,_,yp,paid,clock,_,meet,_,_⟩:=receipt
  exact ⟨sparse_parent,residual,yp,paid,clock,meet,fun _ _ => no_direct_upper⟩

end CollatzConjecture.SparseOneUpperForkWitness

namespace CollatzConjecture.DeepMersenneMixedPurchase
open DeepMersenneExponentClasses
open private addresses realize_address from Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-- At each fixed primary height the construction occupies a whole normalized
exponent class. Every sufficiently large exponent in that class has a genuine
Purchase with the same selected inverse block lengths. In each complete period
there is exactly one selected exponent per 3^(H-5) actual parent exponents. -/
theorem paid_exponent_class (L N : ℕ) (hL : 78 ≤ L) :
    ∃ a H b M : ℕ, 5 ≤ H ∧ 2^L*b ≡ 17 [MOD 243] ∧
      (∀ j : ℕ, Nat.count (fun s => cofactor (L+1) s ≡ b [MOD 3^H]) (3^H*j)=j ∧
        Nat.count (fun s => 2^L*cofactor (L+1) s ≡ 17 [MOD 243]) (3^H*j)=3^(H-5)*j) ∧
      ∀ s ≥ M, s ≡ exponentResidue (L+1) H b [MOD 3^H] →
        ∃ p : Purchase L N, p.s=s ∧ p.a=a ∧ p.H=H ∧ p.w=cofactor (L+1) s := by
  obtain ⟨a,H,b,ac,hH,enough,small,big⟩ := addresses L N
  have h5 : 5 ≤ H := by omega
  have comp : 2^L*b ≡ 17 [MOD 243] := small.of_dvd (pow_dvd_pow 3 (by omega : 5 ≤ N+5))
  let M := 243*(2^(2+a+H)+1)+17
  refine ⟨a,H,b,M,h5,comp,fun j => complete_period_counts L H b j h5 comp,?_⟩
  intro s large addr
  let w := cofactor (L+1) s
  have wphase := (cofactor_class (L+1) H b s).mpr addr
  have minw := exponent_le_cofactor (L+1) s
  have rowphase := ((wphase.of_dvd (pow_dvd_pow 3 h5)).mul_left (2^L)).trans comp
  obtain ⟨k,row⟩ := (actual_parent_iff L s).mpr rowphase
  have factor : w ≤ 2^L*w := Nat.le_mul_of_pos_left w (by positivity)
  dsimp [M] at large
  change s ≤ w at minw
  change 243*k+17=2^L*w at row
  have time := (Nat.le_log2 (by omega : 10+144*k ≠ 0)).mpr (by omega : 2^(2+a+H) ≤ 10+144*k)
  obtain ⟨center,u,up,term⟩ := realize_address hH small big wphase row
  let e:=2*3^(L+1)*s
  have height : 3^(L+2)*w+1=2^e := cofactor_spec (L+1) s
  exact ⟨⟨s,e,w,k,a,H,u,hL,by omega,by omega,up,rfl,height,row,center,ac,enough,term,by omega⟩,rfl,rfl,rfl,rfl⟩

/-- The post-tower halving count of a sufficiently deep receipt on this row
has a forced phase. In particular its first possible value is 37. -/
theorem halving_phase {a H u k : ℕ} (deep : 5 ≤ H) (address : 3^H*u=2^a*(67+972*k)+1) :
    a % 162 = 37 ∧ 37 ≤ a := by
  have m : 243∣3^H := pow_dvd_pow 3 deep
  have whole := (dvd_mul_of_dvd_left m u)
  rw [address] at whole
  have row : 67+972*k ≡ 67 [MOD 243] := by unfold Nat.ModEq; omega
  have reduced := ((row.mul_left (2^a)).add_right 1).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr whole)
  have per : 2^162 ≡ 1 [MOD 243] := by decide +kernel
  have same : 2^a ≡ 2^(a%162) [MOD 243] := by
    calc
      2^a = 2^(a%162)*((2^162)^(a/162)) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%162) [MOD 243] := by
        simpa only [one_pow,mul_one] using (per.pow (a/162)).mul_left (2^(a%162))
  have allowed := Nat.modEq_zero_iff_dvd.mp (((same.mul_right 67).add_right 1).symm.trans reduced)
  have onlyPhase : ∀ i : Fin 162, 243 ∣ 2^(i:ℕ)*67+1 → (i:ℕ)=37 := by decide +kernel
  have eq := onlyPhase ⟨a%162,Nat.mod_lt _ (by decide)⟩ allowed
  have small := Nat.mod_le a 162
  exact ⟨eq,by change a%162=37 at eq;omega⟩

end CollatzConjecture.DeepMersenneMixedPurchase

namespace CollatzConjecture.OriginalPaidJointClock
open Function
open private upper_two from Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-- Look for a common iterate of the endpoint and a paid positive label,
charging both legs against the same budget. -/
def joined (B n x : ℕ) : Bool :=
  (List.range (n+1)).any fun j =>
    TriplingResidual4Witness.prunedSearch B (n-j) (shortcutStep^[j] x)

theorem joined_iff (B n x : ℕ) : joined B n x=true ↔
    ∃ y i j : ℕ, 0<y ∧ 196609*y ≤ B ∧ i+j ≤ n ∧ shortcutStep^[i] y=shortcutStep^[j] x := by
  simp only [joined,List.any_eq_true,List.mem_range,TriplingResidual4Witness.prunedSearch_eq,
    TriplingShortAncestorResidual.search_iff]
  constructor
  · rintro ⟨j,jh,y,i,yp,cheap,ih,meeting⟩
    exact ⟨y,i,j,yp,cheap,by omega,meeting⟩
  · rintro ⟨y,i,j,yp,cheap,ij,meeting⟩
    exact ⟨j,by omega,y,i,yp,cheap,by omega,meeting⟩

private theorem joined_of_forward {B n x j : ℕ} (clock : j ≤ n)
    (pos : 0 < shortcutStep^[j] x) (fee : 196609*shortcutStep^[j] x ≤ B) :
    joined B n x=true := (joined_iff B n x).mpr
      ⟨shortcutStep^[j] x,0,j,pos,fee,by simpa only [Nat.zero_add] using clock,rfl⟩

def pair (B : ℕ) : Bool := joined B (B.log2+1) B && joined B (B.log2+1) (9*B-1)

def Remaining (B : ℕ) : Prop := TriplingFullHorizonResidual.Residual4 B ∧ pair B=false

theorem step_of_pair : OneFamilyResidual.StepOn (fun B => pair B=true) := by
  intro P hp B _ hit paired below
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp paired
  have lift (x : ℕ) (ok : joined B (B.log2+1) x=true) : P x ↔ P 1 := by
    obtain ⟨y,i,j,yp,cash,_,mt⟩ := (joined_iff ..).mp ok
    have yr := TrivialCycleLadder.label_iterate hp i y
    have xr := TrivialCycleLadder.label_iterate hp j x
    rw [mt] at yr
    exact xr.trans (yr.symm.trans (OneFamilyStepBridge.labels_of_sparse_below hp hit below yp cash))
  exact (lift _ lo).trans (lift _ hi).symm

theorem outside_remaining : OneFamilyResidual.StepOn (fun B => ¬Remaining B) := by
  intro P hp B pos hit outside below
  by_cases old : TriplingFullHorizonResidual.Residual4 B
  · cases fresh : pair B with
    | true => exact step_of_pair P hp B pos hit fresh below
    | false => exact False.elim (outside ⟨old,fresh⟩)
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pos hit old below

theorem collatz_iff_remaining : (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Remaining :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_remaining

open DeepMersenneMixedPurchase
set_option maxRecDepth 8000 in
/-- Both endpoints on the constructed towers pass the joint executable test,
including the lower clock 81 and the upper mixed meeting. -/
theorem pair_of_receipt {L w k a H u : ℕ} (hd : 77 ≤ L) (wp : 0<w)
    (row : 243*k+17=2^L*w) (up : 0<u) (price : 2*(a+21) ≤ H)
    (address : 3^H*u=2^a*(67+972*k)+1) (clock : 2+a+H ≤ (10+144*k).log2+1) :
    pair (10+144*k)=true := by
  have amin := (halving_phase (by omega) address).2
  have time81 : 81 ≤ (10+144*k).log2+1 := by omega
  have timesum : (a+H)+2 ≤ (10+144*k).log2+1 := by omega
  have lower := TriplingFixedHeightMersenneLifts.lower_cheap k L w hd wp row
  obtain ⟨yp,pay,mt⟩ := receipt up price address
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact joined_of_forward time81 lower.1 lower.2
  · exact (joined_iff (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1)).mpr
      ⟨_,a+H,2,yp,pay,timesum,mt.trans (upper_two k).symm⟩

end CollatzConjecture.OriginalPaidJointClock

namespace CollatzConjecture.OriginalPaidJointClock
open SharpRow18717Residual4Deletion

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- On the published sharp-row parent the best possible sum of clocks on the
upper arm is exactly 70. This checks every smaller ordinary two-sided route
with a genuine paid donor, including the direct clock zero on either side. -/
theorem sharp_upper_minimum :
    (∀ y i j : ℕ, 0<y → 196609*y ≤ sharpParent →
       shortcutStep^[i] y=shortcutStep^[j] sharpUpper → 70 ≤ i+j) ∧
    (∃ y i j : ℕ, 0<y ∧ 196609*y ≤ sharpParent ∧
       shortcutStep^[i] y=shortcutStep^[j] sharpUpper ∧ i+j=70) := by
  have miss : joined sharpParent 69 sharpUpper = false := by decide +kernel
  constructor
  · intro y i j yp fee eq
    by_contra! tooSmall
    have hit := (joined_iff sharpParent 69 sharpUpper).mpr ⟨y,i,j,yp,fee,by omega,eq⟩
    simp [miss] at hit
  · exact ⟨2411435173889162,0,70,by decide,upper_first_visit.2.2,upper_first_visit.2.1.symm,rfl⟩

/-- Allowing each leg a separate binary horizon accepts this same upper arm.
A single shared horizon fails: 69 is strictly below its exact optimum. -/
theorem sharp_separate_budgets :
    (∃ y i j : ℕ, 0<y ∧ 196609*y ≤ sharpParent ∧ i ≤ sharpParent.log2+1 ∧
      j ≤ sharpParent.log2+1 ∧ shortcutStep^[i] y=shortcutStep^[j] sharpUpper) ∧
    joined sharpParent (sharpParent.log2+1) sharpUpper=false := by
  constructor
  · refine ⟨sharpDonor,46,35,by decide +kernel,donor_fee,by decide +kernel,by decide +kernel,?_⟩
    rw [show (46:ℕ)=19+27 by decide,Function.iterate_add_apply,donor_source,source_meet,upper_meet]
  · cases b : joined sharpParent (sharpParent.log2+1) sharpUpper with
    | false => rfl
    | true =>
      obtain ⟨y,i,j,p,fee,t,eq⟩ := (joined_iff ..).mp b
      have low := sharp_upper_minimum.1 y i j p fee eq
      have size : sharpParent.log2+1=69 := by decide +kernel
      omega

end CollatzConjecture.OriginalPaidJointClock

namespace CollatzConjecture.OriginalPaidJointClock

/-- A physical parent passes the summed-clock rule even though the two original
endpoint windows are disjoint and the historical full test rejects. -/
theorem strict_original :
    ∃ B : ℕ, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      pair B=true ∧ ¬Remaining B ∧
      (∀ i j : ℕ, i ≤ B.log2+1 → j ≤ B.log2+1 →
        shortcutStep^[i] B ≠ shortcutStep^[j] (9*B-1)) := by
  let B:=MixedBudgetWitness.B
  obtain ⟨hit,old,lo,hi,sep⟩ := MixedBudgetWitness.strict_separation
  have admit (x : ℕ) (visit : MixedBudgetWitness.PaidMeeting B x) : joined B (B.log2+1) x=true := by
    obtain ⟨j,i,y,yp,fee,clock,eq⟩ := visit
    exact (joined_iff ..).mpr ⟨y,i,j,yp,fee,by omega,eq.symm⟩
  have paired : pair B=true := Bool.and_eq_true_iff.mpr ⟨admit _ lo,admit _ hi⟩
  refine ⟨B,hit,old,paired,fun bad => Bool.noConfusion (paired.symm.trans bad.2),?_⟩
  intro i j hI hJ
  have clock : B.log2+1=35 := MixedBudgetWitness.receipt_values.2.1
  exact sep ⟨i,by omega⟩ ⟨j,by omega⟩

set_option maxRecDepth 8000 in
/-- At the disjoint-window witness donor/upper meeting (1,33) is optimal
for the total upper time: every paid meeting consumes at least 34 steps. -/
theorem disjoint_upper_minimum :
    ∀ y i j : ℕ, 0<y → 196609*y ≤ MixedBudgetWitness.B →
      shortcutStep^[i] y=shortcutStep^[j] (9*MixedBudgetWitness.B-1) → 34 ≤ i+j := by
  intro y i j yp fee mt
  by_contra! small
  have miss : joined MixedBudgetWitness.B 33 (9*MixedBudgetWitness.B-1)=false := by decide +kernel
  have hit := (joined_iff MixedBudgetWitness.B 33 (9*MixedBudgetWitness.B-1)).mpr ⟨y,i,j,yp,fee,by omega,mt⟩
  simp [miss] at hit

end CollatzConjecture.OriginalPaidJointClock

namespace CollatzConjecture.OriginalPaidJointClock
open SparseOneUpperForkWitness in
/-- Even the subtest allowing one upper forward step strictly extends the
historical rule on an actual sparse parent. No donor reaches the initial
upper point at any allowed clock, and the funded pair's original endpoint
windows are disjoint. -/
theorem strict_after_one :
    TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    pair B=true ∧ ¬Remaining B ∧ DeepMersenneNoDirect.PaidFirstStepWithoutDirectHit B donor 61 ∧
    (∀ y i : ℕ, 0<y → 196609*y ≤ B → i ≤ B.log2+1 → shortcutStep^[i] y≠9*B-1) ∧
    ∀ i j : Fin 92, shortcutStep^[(i:ℕ)] B ≠ shortcutStep^[(j:ℕ)] (9*B-1) := by
  obtain ⟨_,h,yp,fee,clk,_,mt,_,lower,lpay⟩ := receipt
  have lowerJoin : joined B (B.log2+1) B=true :=
    (joined_iff B (B.log2+1) B).mpr
      ⟨4916155026710119223282,0,85,by decide,lpay,by omega,lower.symm⟩
  have upperJoin : joined B (B.log2+1) (9*B-1)=true :=
    (joined_iff B (B.log2+1) (9*B-1)).mpr ⟨donor,61,1,yp,fee,by omega,mt⟩
  have paired : pair B=true := Bool.and_eq_true_iff.mpr ⟨lowerJoin,upperJoin⟩
  exact ⟨sparse_parent,residual,paired,fun bad => Bool.noConfusion (paired.symm.trans bad.2),
    ⟨yp,fee,by omega,mt,fun _ hi => no_direct_upper yp fee hi⟩,
    fun _ _ => no_direct_upper,endpoint_windows_disjoint⟩
end CollatzConjecture.OriginalPaidJointClock
