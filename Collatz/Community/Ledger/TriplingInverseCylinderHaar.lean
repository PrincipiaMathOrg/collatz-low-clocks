import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace CollatzConjecture.TriplingInverseCylinder

def divisions : List Bool → ℕ
  | [] => 0
  | false::w => divisions w
  | true::w => divisions w+1

def offset : List Bool → ℤ
  | [] => 0
  | false::w => offset w
  | true::w => 2^w.length+3*offset w

/-- True is the inverse odd step, false is doubling, in order from the upper start. -/
def path : List Bool → ℤ → ℤ → Prop
  | [], x, y => x=y
  | false::w, x, y => path w (2*x) y
  | true::w, x, y => ∃ z : ℤ, 3*z+1=2*x ∧ path w z y

theorem path_iff (w : List Bool) (x y : ℤ) :
    path w x y ↔ 3^(divisions w)*y+offset w=2^w.length*x := by
  induction w generalizing x y with
  | nil => simp [path,divisions,offset,eq_comm]
  | cons b w ih =>
    cases b
    · simp only [path,divisions,offset,List.length_cons,pow_succ,ih]
      ring_nf
    · simp only [path,divisions,offset,List.length_cons,pow_succ]
      constructor
      · rintro ⟨z,hz,h⟩
        rw [ih] at h
        linear_combination 3*h + (2:ℤ)^w.length*hz
      · intro equ
        have key : 3*(3^(divisions w)*y+offset w) = 2^w.length*(2*x-1) := by
          linear_combination equ
        have mod3 : ((2:ZMod 3)^w.length)*((2:ZMod 3)*(x:ZMod 3)-1)=0 := by
          have h := congrArg (fun z : ℤ => (z:ZMod 3)) key
          push_cast at h
          simpa only [show (3:ZMod 3)=0 by decide,zero_mul] using h.symm
        have inv : (2:ZMod 3)^w.length≠0 := pow_ne_zero _ (by decide)
        have zm := (mul_eq_zero.mp mod3).resolve_left inv
        have dvd : (3:ℤ) ∣ 2*x-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact zm)
        obtain ⟨z,hz⟩ := dvd
        refine ⟨z,by omega,(ih z y).mpr ?_⟩
        rw [hz] at key
        linarith only [show 3*(3^(divisions w)*y+offset w) = 3*(2^w.length*z) by simpa only [mul_left_comm] using key]

theorem path_positive (w : List Bool) (x y : ℤ) (hx : 0 < x) (h : path w x y) : 0 < y := by
  induction w generalizing x y with
  | nil => change x=y at h; omega
  | cons b w ih =>
    cases b
    · exact ih (2*x) y (by omega) h
    · obtain ⟨z,hz,h⟩ := h
      exact ih z y (by omega) h

theorem validity (w : List Bool) (x : ℤ) :
    (∃ y, path w x y) ↔ (3:ℤ)^(divisions w) ∣ 2^w.length*x-offset w := by
  simp only [path_iff,dvd_def]
  constructor <;> rintro ⟨y,h⟩ <;> exact ⟨y,by linarith⟩

theorem unique_class (w : List Bool) :
    ∃! c : ZMod (3^(divisions w)), ∀ x : ℤ,
      (∃ y, path w x y) ↔ (x:ZMod (3^(divisions w)))=c := by
  let M := 3^(divisions w)
  let a := 2^w.length
  have cop : a.Coprime M := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let u := ZMod.unitOfCoprime a cop
  let c : ZMod M := (↑u⁻¹:ZMod M)*(offset w:ZMod M)
  have hc (x : ℤ) : (∃ y,path w x y) ↔ (x:ZMod M)=c := by
    rw [validity]
    change (M:ℤ) ∣ (a:ℤ)*x-offset w ↔ _
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero]
    change (↑u:ZMod M)*(x:ZMod M)=(offset w:ZMod M) ↔ _
    constructor
    · intro h
      dsimp only [c]; rw [←h]; simp
    · intro h
      rw [h]; dsimp [c]; simp
  refine ⟨c,hc,?_⟩
  intro b hb
  have nz : 0 < M := by dsimp [M]; positivity
  letI : NeZero M := ⟨nz.ne'⟩
  have val : ((c.val:ℤ):ZMod M)=c := by simp
  exact ((hb c.val).mp ((hc c.val).mpr val)).symm.trans val

end CollatzConjecture.TriplingInverseCylinder

namespace CollatzConjecture.TriplingTernaryHaar
open MeasureTheory Set
open scoped ENNReal
local instance measurableTernaryHaarFast : MeasurableSpace ℤ_[3] := borel _
local instance borelTernaryHaarFast : BorelSpace ℤ_[3] := ⟨rfl⟩

def fibre (e : ℕ) (r : ZMod (3^e)) : Set ℤ_[3] :=
  {x | PadicInt.toZModPow e x = r}

theorem measurable_fibre (e : ℕ) (r : ZMod (3^e)) : MeasurableSet (fibre e r) := by
  have eq : fibre e r = Metric.closedBall (r.val : ℤ_[3]) ((3:ℝ)^(-(e:ℤ))) := by
    ext x
    have le := PadicInt.norm_le_pow_iff_mem_span_pow (p:=3) (x-(r.val:ℤ_[3])) e
    rw [←PadicInt.ker_toZModPow (p:=3) e] at le
    norm_num only [Nat.cast_ofNat] at le
    rw [Metric.mem_closedBall,dist_eq_norm,le,
      RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
    rfl
  rw [eq]; exact Metric.isClosed_closedBall.measurableSet

theorem fibre_mass (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (e : ℕ) (r : ZMod (3^e)) : μ (fibre e r) = ((3:ℝ≥0∞)^e)⁻¹ := by
  have trans (s : ZMod (3^e)) : μ (fibre e s)=μ (fibre e r) := by
    let a : ℤ_[3] := (r-s).val
    have eq : fibre e s = (fun x : ℤ_[3] => a+x) ⁻¹' fibre e r := by
      ext x
      simp only [fibre,Set.mem_setOf_eq,Set.mem_preimage,map_add]
      dsimp [a]; rw [map_natCast,ZMod.natCast_zmod_val]
      constructor <;> intro h <;> linear_combination h
    rw [eq,measure_preimage_add]
  have dis : Pairwise (fun i j : ZMod (3^e) => Disjoint (fibre e i) (fibre e j)) := by
    intro i j h; apply Set.disjoint_left.mpr
    intro x h1 h2; exact h (h1.symm.trans h2)
  have cover : (⋃ s : ZMod (3^e), fibre e s)=univ := by
    ext x; simp [fibre]
  have eq := measure_iUnion dis (measurable_fibre e) (μ:=μ)
  rw [cover,measure_univ,tsum_fintype] at eq
  simp_rw [trans] at eq
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at eq
  have hn : (3:ℝ≥0∞)^e ≠ 0 := by positivity
  have ht : (3:ℝ≥0∞)^e ≠ ⊤ := by finiteness
  calc
    _ = ((3:ℝ≥0∞)^e)⁻¹ * ((3:ℝ≥0∞)^e*μ (fibre e r)) := by rw [←mul_assoc,ENNReal.inv_mul_cancel hn ht,one_mul]
    _ = _ := by rw [←eq,mul_one]

end CollatzConjecture.TriplingTernaryHaar

namespace CollatzConjecture.TriplingTernaryHaar
open MeasureTheory Set
open scoped ENNReal
local instance measurableConditionalHaarFast : MeasurableSpace ℤ_[3] := borel _
local instance borelConditionalHaarFast : BorelSpace ℤ_[3] := ⟨rfl⟩

private theorem eq_iff_dvd (e : ℕ) (x y : ℤ_[3]) :
    PadicInt.toZModPow e x=PadicInt.toZModPow e y ↔
      (3:ℤ_[3])^e ∣ x-y := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  rfl

theorem affine_fibre_le (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (e s u : ℕ) (hu : u.Coprime 3) (a : ℤ_[3]) (r : ZMod (3^e)) :
    μ ((fun x : ℤ_[3] => a+(u:ℤ_[3])*3^s*x) ⁻¹' fibre e r) ≤ ENNReal.ofReal ((3:ℝ)^s/3^e) := by
  by_cases es : e ≤ s
  · have cmp : (3:ℝ)^e ≤ 3^s := pow_le_pow_right₀ (by norm_num) es
    calc
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by positivity)]; simpa using cmp)
  let A := (fun x : ℤ_[3] => a+(u:ℤ_[3])*3^s*x) ⁻¹' fibre e r
  by_cases empty : A.Nonempty
  · obtain ⟨b,hb⟩ := empty
    have sub : A ⊆ fibre (e-s) (PadicInt.toZModPow (e-s) b) := by
      intro x hx
      change PadicInt.toZModPow e (a+(u:ℤ_[3])*3^s*x)=r at hx
      change PadicInt.toZModPow e (a+(u:ℤ_[3])*3^s*b)=r at hb
      have hh := hx.trans hb.symm
      simp only [map_add,map_mul,map_natCast,add_right_inj] at hh
      have he : (u:ZMod (3^e))*(PadicInt.toZModPow e (3^s*x)) =
                (u:ZMod (3^e))*(PadicInt.toZModPow e (3^s*b)) := by simpa only [map_mul,mul_assoc] using hh
      have unit := (ZMod.unitOfCoprime u (hu.pow_right e)).isUnit
      change IsUnit (u:ZMod (3^e)) at unit
      have hd := (eq_iff_dvd e _ _).mp (unit.mul_left_cancel he)
      rw [←mul_sub] at hd
      obtain ⟨v,hv⟩ := hd
      have eform : e=s+(e-s) := by omega
      conv_rhs at hv => rw [eform,pow_add,mul_assoc]
      exact (eq_iff_dvd (e-s) x b).mpr ⟨v,mul_left_cancel₀ (by norm_num : (3:ℤ_[3])^s≠0) hv⟩
    change μ A ≤ _
    apply (measure_mono sub).trans
    have fe : ENNReal.ofReal (((3:ℝ)^(e-s))⁻¹)=((3:ℝ≥0∞)^(e-s))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [fibre_mass,←fe]
    apply ENNReal.ofReal_le_ofReal
    have eq : (3:ℝ)^e=3^s*3^(e-s) := by rw [←pow_add]; congr 1; omega
    rw [eq]; exact le_of_eq (by field_simp)
  · change μ A ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp empty,measure_empty]; exact zero_le

end CollatzConjecture.TriplingTernaryHaar

namespace CollatzConjecture.TriplingInverseCylinder
open MeasureTheory Set
open scoped ENNReal

theorem divisions_append (w v : List Bool) :
    divisions (w++v)=divisions w+divisions v := by
  induction w with
  | nil => simp [divisions]
  | cons b w ih => cases b <;> simp [divisions,ih] <;> omega

def weight (w : List Bool) : ℝ := 3^(divisions w)/4^w.length

private theorem children (w : List Bool) :
    weight (w++[false])+weight (w++[true])=weight w := by
  simp only [weight,divisions_append,List.length_append,List.length_cons,List.length_nil,
    divisions, Nat.zero_add,Nat.add_zero,Nat.reduceAdd,pow_succ]
  ring

def cross (rate : ℝ) (w : List Bool) : Prop := rate*2^w.length < 3^(divisions w)

private theorem at_cross (rate : ℝ) (hl : 0 < rate) (w : List Bool) (hc : cross rate w) :
    (1:ℝ)/3^(divisions w) ≤ weight w/rate^2 := by
  change rate*2^w.length < 3^(divisions w) at hc
  have sq := mul_self_le_mul_self (show 0 ≤ rate*2^w.length by positivity) hc.le
  have four : (4:ℝ)^w.length=(2^w.length)^2 := by rw [←pow_mul,show w.length*2=2*w.length by omega,pow_mul]; norm_num
  rw [weight,div_div,div_le_div_iff₀ (by positivity) (by positivity),four]
  nlinarith only [sq]

local instance (rate : ℝ) (w : List Bool) : Decidable (cross rate w) := Classical.propDecidable _

def truncation {α : Type*} (cls : List Bool → Set α)
    (rate : ℝ) : ℕ → List Bool → Set α
  | 0,w => if cross rate w then cls w else ∅
  | n+1,w => if cross rate w then cls w else
      truncation cls rate n (w++[false]) ∪ truncation cls rate n (w++[true])


private theorem truncation_succ {α : Type*} (cls : List Bool → Set α) (rate : ℝ)
    (n : ℕ) (w : List Bool) : truncation cls rate (n+1) w =
    if cross rate w then cls w else truncation cls rate n (w++[false]) ∪ truncation cls rate n (w++[true]) := rfl

theorem first_passage_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (cls : List Bool → Set α) (rate C : ℝ) (hl : 0 < rate) (hC : 0 ≤ C)
    (cost : ∀ w, μ (cls w) ≤ ENNReal.ofReal (C/3^(divisions w))) :
    μ (⋃ n : ℕ, truncation cls rate n []) ≤ ENNReal.ofReal (C/rate^2) := by
  classical
  have crossBound (w : List Bool) (hc : cross rate w) :
      μ (cls w) ≤ ENNReal.ofReal (C*(weight w/rate^2)) := by
    refine (cost w).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [one_div, div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (at_cross rate hl w hc) hC
  have fin (n : ℕ) (w : List Bool) :
      μ (truncation cls rate n w) ≤ ENNReal.ofReal (C*(weight w/rate^2)) := by
    induction n generalizing w with
    | zero =>
      rw [truncation]; split_ifs with h
      · exact crossBound w h
      · simp
    | succ n ih =>
      rw [truncation]; split_ifs with h
      · exact crossBound w h
      · apply (measure_union_le _ _).trans
        apply (add_le_add (ih (w++[false])) (ih (w++[true]))).trans
        have nonneg (v : List Bool) : 0 ≤ C*(weight v/rate^2) := by dsimp [weight]; positivity
        rw [←ENNReal.ofReal_add (nonneg _) (nonneg _),←mul_add,←add_div,children]
  have sub (n : ℕ) (w : List Bool) : truncation cls rate n w ⊆ truncation cls rate (n+1) w := by
    induction n generalizing w with
    | zero => simp only [truncation]; split_ifs <;> simp
    | succ n ih =>
      rw [truncation_succ cls rate n w,truncation_succ cls rate (n+1) w]
      split_ifs <;> first | exact Subset.rfl | exact Set.union_subset_union (ih _) (ih _)
  rw [(monotone_nat_of_le_succ (fun n => sub n [])).measure_iUnion]
  apply iSup_le
  intro n
  simpa [weight,divisions,div_eq_mul_inv] using fin n []

end CollatzConjecture.TriplingInverseCylinder

namespace CollatzConjecture.TriplingInverseCylinder
open MeasureTheory Set TriplingTernaryHaar
open scoped ENNReal
local instance measurableFirstPassageMainFast : MeasurableSpace ℤ_[3] := borel _
local instance borelFirstPassageMainFast : BorelSpace ℤ_[3] := ⟨rfl⟩

def residueClass (w : List Bool) : ZMod (3^(divisions w)) := (unique_class w).choose

private theorem residueClass_spec (w : List Bool) (x : ℤ) :
    (∃ y, path w x y) ↔ (x:ZMod (3^(divisions w)))=residueClass w :=
  (unique_class w).choose_spec.1 x

private theorem take_prefix (w v : List Bool) (x y : ℤ) (h : path (w++v) x y) :
    ∃ z, path w x z := by
  induction w generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons b w ih =>
    cases b
    · exact ih (2*x) h
    · obtain ⟨z,hz,h⟩ := h
      obtain ⟨u,hu⟩ := ih z h
      exact ⟨u,z,hz,hu⟩

def cylinder (w : List Bool) := fibre (divisions w) (residueClass w)

private theorem nest (w v : List Bool) : cylinder (w++v) ⊆ cylinder w := by
  intro x hx
  let e := divisions (w++v)
  let d := divisions w
  have hd : d ≤ e := by dsimp [d,e]; rw [divisions_append]; omega
  let n := (PadicInt.toZModPow e x).val
  have liftEq : PadicInt.toZModPow e (n:ℤ_[3])=PadicInt.toZModPow e x := by dsimp [n]; simp
  have small : PadicInt.toZModPow d (n:ℤ_[3])=PadicInt.toZModPow d x := by
    rw [←PadicInt.cast_toZModPow d e hd (n:ℤ_[3]),←PadicInt.cast_toZModPow d e hd x,liftEq]
  change PadicInt.toZModPow e x=residueClass (w++v) at hx
  have same := liftEq.trans hx
  rw [map_natCast] at same
  obtain ⟨y,hp⟩ := (residueClass_spec (w++v) (n:ℤ)).mpr (by simpa using same)
  have lower := (residueClass_spec w (n:ℤ)).mp (take_prefix w v n y hp)
  change PadicInt.toZModPow d x=residueClass w
  rw [←small,map_natCast]; simpa using lower

private theorem hit_event {α : Type*} (cls : List Bool → Set α)
    (nested : ∀ w v, cls (w++v) ⊆ cls w) (rate : ℝ) (w v : List Bool)
    (h : cross rate (w++v)) : cls (w++v) ⊆ truncation cls rate v.length w := by
  classical
  induction v generalizing w with
  | nil => simp only [List.append_nil,List.length_nil] at h ⊢; simp [truncation,h]
  | cons b v ih =>
    rw [List.length_cons,truncation]
    by_cases hw : cross rate w
    · simpa only [hw,if_true] using nested w (b::v)
    · rw [if_neg hw]
      have eq : w++b::v=(w++[b])++v := by simp
      rw [eq] at h ⊢
      have sub := ih (w++[b]) h
      cases b
      · exact sub.trans Set.subset_union_left
      · exact sub.trans Set.subset_union_right

def admissible (rate : ℝ) : Set ℤ_[3] := ⋃ w : List Bool, ⋃ (_ : cross rate w), cylinder w

theorem affine_bound (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (rate : ℝ) (hr : 0 < rate) (s u : ℕ) (hu : u.Coprime 3) (a : ℤ_[3]) :
    μ ((fun x : ℤ_[3] => a+(u:ℤ_[3])*3^s*x) ⁻¹' admissible rate) ≤ 
      ENNReal.ofReal ((3:ℝ)^s/rate^2) := by
  let f := fun x : ℤ_[3] => a+(u:ℤ_[3])*3^s*x
  let cls := fun w => f ⁻¹' cylinder w
  have sub (w v) : cls (w++v) ⊆ cls w := Set.preimage_mono (nest w v)
  apply (measure_mono (t:=⋃ n : ℕ, truncation cls rate n []) ?_).trans
  · exact first_passage_bound μ cls rate (3^s) hr (by positivity)
      (fun w => affine_fibre_le μ (divisions w) s u hu a (residueClass w))
  · intro x hx
    change f x ∈ admissible rate at hx
    obtain ⟨w,h,m⟩ : ∃ w, cross rate w ∧ f x ∈ cylinder w := by simpa [admissible] using hx
    apply Set.mem_iUnion.mpr
    exact ⟨w.length,hit_event cls sub rate [] w (by simpa using h) (by exact m)⟩

theorem ambient_bound (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (rate : ℝ) (hr : 0 < rate) : μ (admissible rate) ≤ ENNReal.ofReal (1/rate^2) := by
  simpa using affine_bound μ rate hr 0 1 (by decide) 0

theorem upper_after_three (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (H : ℕ) : μ ((fun x : ℤ_[3] => 101+2*3^(H+6)*x) ⁻¹' admissible (81*196609/8)) ≤ 
      ENNReal.ofReal ((3:ℝ)^(H+6)*(8/(81*196609))^2) := by
  convert affine_bound μ (81*196609/8) (by norm_num) (H+6) 2 (by decide) 101 using 2 <;> ring

theorem original_upper (μ : Measure ℤ_[3]) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ ((fun x : ℤ_[3] => 89+1296*x) ⁻¹' admissible (9*196609)) ≤ 
      ENNReal.ofReal ((81:ℝ)/(9*196609)^2) := by
  convert affine_bound μ (9*196609) (by norm_num) 4 16 (by decide) 89 using 2 <;> norm_num

end CollatzConjecture.TriplingInverseCylinder
