import Collatz.Community.Ledger.SimultaneousPassageClock
import Collatz.Community.Ledger.CommonOrbitPower
import Collatz.Community.Ledger.RayAccounting
import Collatz.Community.Ledger.PositiveStopLaw
import Collatz.Community.Ledger.UniformFirstWeight

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# A common time slice for the entire ordered-pair obstruction

For each x in [1,2^L] move to the shortcut state at date
 floor+ ((L log 2 - 1024 sqrt(L log L))/lambda), lambda=log(4/3)/2.
Record just the ordinary iterates from there through a further
 40000 ceil(sqrt(L log L)) ordinary steps.
The shift still requires computing a state on each orbit.
No pre-shift history is used in the pair tests.

* beam_failure. Outside o(4^L) ordered pairs, shifting preserves
  the ENTIRE ordinary common set, and the short observation sees
  all bounded paths and at least one meeting on every shared ray.
  The clock alone cannot guarantee preservation. The uniformity in
  the community CommonLaw lets us trap a generator of every nonempty
  intersection using a single fixed finite sample.
* beam_uniform. Simultaneous convergence for all tests that are
  correct on Fit. Even the choice of event may depend on L.
* beam_magnet and beam_home. The finite count of shared open rays
  plus twice the count with a common fork away from the home basin
  tends after normalization to the full obstruction of CommonOrbitPower.
  The pair count at the distinguished entrance tends to b_8^2.
* beam_diagonal. Subtract the ordinary parent excess at ANY
  cofinal list of target cutoffs to get a difference tending to zero.
  This does not prove that the common limit is zero.

Uses FirstExitClockCapture, LocalVisitTests, RayAccounting and
SimultaneousPassageClock, following the first-passage approach of
Ryan Sandford and the community common-orbit law.
-/

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def total (N : ℕ) (P : ℕ → Prop) : ℝ := ∑ x ∈ Icc 1 N, flag (P x)

lemma total_all (N : ℕ) : (∑ _x ∈ Icc 1 N, (1:ℝ)) = N := by simp

lemma total_card (N : ℕ) (P : ℕ → Prop) :
    total N P = ((Icc 1 N).filter P).card := by simp only [total,flag,sum_boole]

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma abandoned_total (N : ℕ) (P : ℕ → Prop) :
    (∑ p ∈ square N, 6 * (flag (P p.1) + flag (P p.2))) = 12 * total N P * N := by
  let f := fun x => flag (P x)
  have a := square_product f (fun _ => 1) N
  have b := square_product (fun _ => 1) f N
  simp only [total_all,mul_one,one_mul] at a b
  rw [← mul_sum,sum_add_distrib,← a,← b,total]
  unfold f
  ring

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A finite allowance after entry into a fixed low interval

On bounded orbits it suffices to cover all vertices. On unbounded
orbits we only need one witness to a common tail. All witnesses
concern finitely many low starts, so the extra time is constant.
-/

noncomputable abbrev prefixSet (t x : ℕ) := shortList collatzStep t x

def FullySeen (t x : ℕ) := ∀ z, reachesTarget z x → z ∈ prefixSet t x

lemma seen_reach (s : z ∈ prefixSet t x) : reachesTarget z x := by
  obtain ⟨i,_,e⟩ := trace_mem.mp s
  exact ⟨i,e⟩

lemma seen_more (s : z ∈ prefixSet t x) (q : t ≤ n) : z ∈ prefixSet n x := by
  obtain ⟨i,a,e⟩ := trace_mem.mp s
  exact trace_mem.mpr ⟨i,a.trans_le q,e⟩

lemma low_witnesses (Y Z : ℕ) :
    ∃ B, ∀ x ≤ Y, ∀ z ≤ Z, reachesTarget z x → z ∈ prefixSet B x := by
  have g (a b : ℕ) : ∃ t, reachesTarget b a → b ∈ prefixSet t a := by
    by_cases h : reachesTarget b a
    · obtain ⟨i,e⟩ := h
      exact ⟨i+1,fun _ => trace_mem.mpr ⟨i,by omega,e⟩⟩
    exact ⟨0,fun r => (h r).elim⟩
  choose t p using g
  let f := fun u : ℕ × ℕ => t u.1 u.2
  let S := range (Y+1) ×ˢ range (Z+1)
  exact ⟨S.sup f,fun x l z r h => seen_more (p x z h)
    (le_sup (s:=S) (f:=f) (b:=(x,z))
      (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩))⟩

lemma low_cover (Y : ℕ) :
    ∃ B, ∀ x ≤ Y, Bounded x → FullySeen B x := by
  have g (a : ℕ) : ∃ H, Bounded a → Stays H a := by
    by_cases h : Bounded a
    · obtain ⟨H,t⟩ := h
      exact ⟨H,fun _ => t⟩
    exact ⟨0,fun r => (h r).elim⟩
  choose H p using g
  obtain ⟨B,h⟩ := low_witnesses Y ((range (Y+1)).sup H)
  refine ⟨B,fun x l b z r => h x l z ?_ r⟩
  obtain ⟨i,rfl⟩ := r
  exact (p x b i).trans (le_sup (f:=H) (mem_range.mpr (by omega)))

lemma prefix_lift {B : ℕ} (u : i+B ≤ t)
    (p : reachesTarget z (collatzStep^[i] x) → z ∈ prefixSet B (collatzStep^[i] x))
    (r : reachesTarget z x) : z ∈ prefixSet t x := by
  obtain ⟨j,rfl⟩ := r
  by_cases a : j < i
  · exact trace_mem.mpr ⟨j,by omega,rfl⟩
  obtain ⟨n,l,e⟩ := trace_mem.mp (p ⟨j-i,by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]⟩)
  exact trace_mem.mpr ⟨n+i,by omega,by rw [Function.iterate_add_apply,e]⟩

def Fit (t x y : ℕ) :=
  (Bounded x → FullySeen t x) ∧ (Bounded y → FullySeen t y) ∧
  (Same x y → (prefixSet t x ∩ prefixSet t y).Nonempty)

theorem fit_after (Y : ℕ) : ∃ B, ∀ m t, m+B ≤ t → ∀ x y, Timely Y m x →
    Timely Y m y → Fit t x y := by
  obtain ⟨A,p⟩ := low_cover Y
  obtain ⟨B,g⟩ := finite_links Y
  refine ⟨A+B+1,fun m t q x y a b => ?_⟩
  obtain ⟨i,r,h⟩ := a
  obtain ⟨j,s,l⟩ := b
  have u : reachesTarget (collatzStep^[i] x) x := ⟨i,rfl⟩
  have v : reachesTarget (collatzStep^[j] y) y := ⟨j,rfl⟩
  refine ⟨fun f z => prefix_lift (by omega : i+A ≤ t)
    (p _ h ((ancestor_bounded u).mp f) z),fun f z => prefix_lift (by omega : j+A ≤ t)
    (p _ l ((ancestor_bounded v).mp f) z),fun w => ?_⟩
  have e := (same_ancestor u).symm.trans (w.trans (same_ancestor v))
  obtain ⟨a,c,b,d,_,_,f⟩ := g _ h _ l e
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at f
  exact ⟨_,mem_inter.mpr ⟨trace_mem.mpr ⟨a+i,by omega,f⟩,trace_mem.mpr ⟨b+j,by omega,rfl⟩⟩⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

noncomputable def prefixCore (t x y : ℕ) := prefixSet t x ∩ prefixSet t y

lemma core_in_true (f : z ∈ prefixCore t x y) : z ∈ Common x y :=
  ⟨seen_reach (mem_inter.mp f).1,seen_reach (mem_inter.mp f).2⟩

lemma core_grows (f : z ∈ prefixCore t x y) (l : t ≤ n) : z ∈ prefixCore n x y :=
  mem_inter.mpr ⟨seen_more (mem_inter.mp f).1 l,seen_more (mem_inter.mp f).2 l⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def AliveAt (s x : ℕ) := collatzStep^[s] x ∉ prefixSet s x

def PairSeen (t x y : ℕ) := (prefixCore (t+1) x y).Nonempty

lemma AliveAt.earlier (p : AliveAt s x) (h : t ≤ s) : AliveAt t x := by
  intro g
  obtain ⟨i,l,e⟩ := trace_mem.mp g
  refine p (trace_mem.mpr ⟨s-t+i,by omega,?_⟩)
  rw [Function.iterate_add_apply,e,← Function.iterate_add_apply,Nat.sub_add_cancel h]

lemma alive_escape (h : ¬Bounded x) (s : ℕ) : AliveAt s x := by
  intro p
  obtain ⟨i,a,e⟩ := trace_mem.mp p
  exact clock_strict ordinary_clock h a e

lemma PairSeen.more (h : PairSeen t x y) (a : t ≤ s) : PairSeen s x y := by
  obtain ⟨z,d⟩ := h
  exact ⟨z,core_grows d (Nat.succ_le_succ a)⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def RayOpen (t s x y : ℕ) := PairSeen t x y ∧ AliveAt s x ∧ AliveAt s y

structure AdmissibleRay (n : ℕ) (P : ℕ → ℕ → Prop) : Prop where
  include_ray : ∀ x y, PairSeen n x y → (Common x y).Infinite → P x y
  sound : ∀ x y, P x y → Same x y ∧ (AliveAt n x ∨ AliveAt n y)

noncomputable def pairCount (N : ℕ) (P : ℕ → ℕ → Prop) :=
  ∑ p ∈ square N, flag (P p.1 p.2)

noncomputable def rayCount (N t s : ℕ) := pairCount N (RayOpen t s)

lemma PairSeen.same (g : PairSeen t x y) : Same x y := by
  obtain ⟨z,l⟩ := g
  exact common_nonempty.mp ⟨z,core_in_true l⟩

lemma ray_admissible (a : n ≤ t) (b : n ≤ s) : AdmissibleRay n (RayOpen t s) where
  include_ray _ _ p f :=
    ⟨p.more a,alive_escape (both_escape f).1 _,alive_escape (both_escape f).2 _⟩
  sound _ _ p := ⟨p.1.same,Or.inl (p.2.1.earlier b)⟩

lemma alive_not_full (p : AliveAt n x) : ¬FullySeen n x :=
  fun h => p (h _ ⟨n,rfl⟩)

lemma AdmissibleRay.exact {P : ℕ → ℕ → Prop} (d : AdmissibleRay n P) (h : Fit n x y) :
    P x y ↔ (Common x y).Infinite := by
  constructor
  · intro l
    obtain ⟨m,v⟩ := d.sound x y l
    refine common_infinite.mpr ⟨m,fun b => ?_⟩
    exact v.elim (fun a => alive_not_full a (h.1 b))
      (fun a => alive_not_full a (h.2.1 ((matched_bounded m).mp b)))
  intro u
  obtain ⟨z,l⟩ := h.2.2 (common_infinite.mp u).1
  exact d.include_ray x y ⟨z,core_grows l (Nat.le_succ n)⟩ u

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

def Accurate (n : ℕ) (P : ℕ → ℕ → Prop) (Q : Set ℕ → Prop) :=
  ∀ x y, Fit n x y → (P x y ↔ Q (Common x y))

def MainSeen (s x y : ℕ) := 8 ∈ prefixCore s x y

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma beam_upper (p : 3 ≤ k) (v : k ≤ L) (u : L ≤ k+3) :
    driftUnit L ≤ 2*driftUnit k := by
  have g : (3:ℝ) ≤ k := by exact_mod_cast p
  have b : (L:ℝ) ≤ (k:ℝ)+3 := by exact_mod_cast u
  have s : 0 < (L:ℝ) := by exact_mod_cast show 0 < L by omega
  have q : Real.log L ≤ 2*Real.log k := by
    have d := Real.log_le_log s (by nlinarith only [b,g] : (L:ℝ) ≤ (k:ℝ)^2)
    rwa [Real.log_pow,Nat.cast_ofNat] at d
  have h : Real.log (L:ℝ) ≥ 0 := Real.log_nonneg (by exact_mod_cast show 1 ≤ L by omega)
  have f : (driftUnit L)^2 ≤ (2*driftUnit k)^2 := by
    rw [drift_sq (by omega),mul_pow,drift_sq (by omega)]
    have t := mul_le_mul (by linarith only [g,b] : (L:ℝ) ≤ 2*k) q h (by positivity)
    linarith only [t]
  nlinarith only [drift_unit_nn k,drift_unit_nn L,f]

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- A common clock for all pairs. The shift counts shortcut steps.
The length of the subsequent observation counts ordinary steps. -/
noncomputable def beamShift (L : ℕ) :=
  ⌊((L:ℝ)*Real.log 2 - 1024*driftUnit L)/scale⌋₊

noncomputable def beamWidth (L : ℕ) := ⌈driftUnit L⌉₊

noncomputable def beamPoint (L x : ℕ) := T^[beamShift L] x

def BeamTime (L t : ℕ) :=
  beamShift L < t ∧ t ≤ beamShift L + 16000*beamWidth L

lemma beam_large (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, C ≤ driftUnit L := by
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C^2))] with L p h
  have v : (3:ℝ) ≤ L := by exact_mod_cast p
  have a : 1 ≤ Real.log L := le_trans (by linarith only [Real.log_three_gt_d9])
    (Real.log_le_log (by norm_num) v)
  have f : C^2 ≤ (L:ℝ) := h
  apply le_of_sq_le_sq _ (drift_unit_nn _)
  rw [drift_sq (by omega)]
  exact f.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) a)

lemma beam_bound (p : 3 ≤ L) (u : 1 ≤ i) (q : i ≤ L+1) :
    driftBudget 1 i ≤ 960*driftUnit L := by
  have f : driftUnit i ≤ driftUnit (L+1) := by
    have h : (0:ℝ) < i := by exact_mod_cast show 0 < i by omega
    have l : (i:ℝ) ≤ (↑(L+1:ℕ):ℝ) := by exact_mod_cast q
    exact Real.sqrt_le_sqrt (mul_le_mul l (Real.log_le_log h l)
      (Real.log_nonneg (by exact_mod_cast u)) (Nat.cast_nonneg _))
  have g : driftUnit (L+1) ≤ 2*driftUnit L :=
    beam_upper p (by omega) (by omega)
  rw [driftBudget,Nat.cast_one]
  linarith only [f,g]

lemma beam_date (p : 3 ≤ L) (h : 1024*driftUnit L < Real.log 2*L)
    (e : |scale*t-(L:ℝ)*Real.log 2| ≤ 1000*driftUnit L) :
    BeamTime L t := by
  let z := ((L:ℝ)*Real.log 2 - 1024*driftUnit L)/scale
  have g := scale_pos
  have l : 0 ≤ z := div_nonneg (by linarith only [h]) g.le
  have u : (beamShift L:ℝ) ≤ z := Nat.floor_le l
  have v : z < (beamShift L:ℝ)+1 := Nat.lt_floor_add_one _
  have f := (le_div_iff₀ g).mp u
  have b := (div_lt_iff₀ g).mp v
  have a : scale ≤ 1 := by
    rw [drift_scale]
    linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9]
  have w : driftUnit L ≤ (beamWidth L:ℝ) := Nat.le_ceil _
  have r := drift_unit_large p
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  constructor
  · have j : (beamShift L:ℝ)*scale < (t:ℝ)*scale := by linarith only [f,r,e₁]
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ g).mp j)
  have o : (t:ℝ)*scale ≤ (beamShift L+16000*(beamWidth L:ℝ))*scale := by
    linarith only [b,a,e₂,w,r,mul_le_mul_of_nonneg_right drift_lower
      (Nat.cast_nonneg (α:=ℝ) (beamWidth L))]
  exact_mod_cast (mul_le_mul_iff_left₀ g).mp o

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

def BeamLoss (k L x : ℕ) := x < 2^(L-k) ∨ DriftOutside 1 k x

lemma beam_center (p : 3 ≤ L) (u : L ≤ j+k) (q : j ≤ L)
    (b : ((k:ℝ)+H+1) ≤ driftUnit L)
    (e : |scale*t-(((j:ℝ)+1)-H)*Real.log 2| ≤ driftBudget 1 (j+1)) :
    |scale*t-(L:ℝ)*Real.log 2| ≤ 1000*driftUnit L := by
  have v : (L:ℝ) ≤ (j:ℝ)+k := by exact_mod_cast u
  have w : (j:ℝ) ≤ L := by exact_mod_cast q
  have f := beam_bound (i:=j+1) p (by omega) (by omega)
  have z := Real.log_pos (by norm_num : (1:ℝ)<2)
  have a : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have r := mul_le_mul_of_nonneg_right
    (by linarith only [v] : (L:ℝ)-((j:ℝ)+1-H) ≤ (k:ℝ)+H+1) z.le
  have s := mul_le_mul_of_nonneg_right
    (by linarith only [w,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) H] :
      (j:ℝ)+1-H-L ≤ (k:ℝ)+H+1) z.le
  have d := mul_le_of_le_one_right (by positivity : 0 ≤ (k:ℝ)+H+1) a
  obtain ⟨l,g⟩ := abs_le.mp e
  rw [abs_le]
  constructor <;> linarith only [l,g,b,f,r,s,d,drift_unit_nn L]

/-- Every fixed threshold high enough is crossed in the same window,
with the same exceptional set of original starts. -/
theorem beam_window (q : k ≤ H) :
    ∀ᶠ L : ℕ in atTop, ∀ x ≤ 2^L, ¬BeamLoss k L x →
      ∃ t y : ℕ, DropsBelow (2^H) t x y ∧ BeamTime L t ∧
        |scale*t-(L:ℝ)*Real.log 2| ≤ 1000*driftUnit L := by
  filter_upwards [eventually_ge_atTop (k+H+3),beam_large ((k:ℝ)+H+1),
    drift_growth 1024 (Real.log_pos (by norm_num : (1:ℝ)<2))] with L l v h
  intro x p u
  obtain ⟨r,s⟩ := not_or.mp u
  have g : 0 < x := lt_of_lt_of_le (by positivity) (le_of_not_gt r)
  let j := Nat.log 2 x
  have w : 2^j ≤ x := Nat.pow_log_le_self _ g.ne'
  have b : x < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have f : L-k ≤ j := Nat.le_log_of_pow_le (by decide) (le_of_not_gt r)
  have z : j ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (w.trans p)
  have a : DriftWindow 1 H j x := by
    by_contra n
    exact s ⟨H,q,j,by omega,w,b,n⟩
  obtain ⟨t,y,m,d⟩ := a
  have o := beam_center (by omega) (by omega) z v d
  exact ⟨t,y,m,beam_date (by omega) h o,o⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma beam_small (p : k ≤ L) :
    (↑(2^(L-k):ℕ):ℝ)*k ≤ (↑(2^L:ℕ):ℝ) := by
  have v := Nat.lt_two_pow_self (n:=k)
  have f := Nat.mul_le_mul_left (2^(L-k)) v.le
  rw [← pow_add,Nat.sub_add_cancel p] at f
  exact_mod_cast f

lemma beam_union (k L : ℕ) :
    total (2^L) (BeamLoss k L) ≤
      (↑(2^(L-k):ℕ):ℝ) + (population (DriftOutside 1 k) (2^L)).card := by
  have q : (Icc 1 (2^L)).filter (BeamLoss k L) ⊆
      Icc 1 (2^(L-k)) ∪ population (DriftOutside 1 k) (2^L) := by
    intro x h
    obtain ⟨m,u|v⟩ := mem_filter.mp h
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp m).1,u.le⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,v⟩)
  have p := (card_le_card q).trans (card_union_le ..)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at p
  rw [total_card]
  exact_mod_cast p

theorem beam_cost (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ L ≥ k,
      total (2^L) (BeamLoss k L) ≤ ε*(↑(2^L:ℕ):ℝ) := by
  obtain ⟨C,h,d⟩ := drift_simultaneous 1
  filter_upwards [d,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((1+C)/ε))] with k a j b
  intro L l
  have f := a (2^L)
  rw [pow_one] at f
  have r : 1+C ≤ (k:ℝ)*ε := (div_le_iff₀ e).mp b
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast j : (0:ℝ)<k)).mp
  refine (mul_le_mul_of_nonneg_right (beam_union k L) (Nat.cast_nonneg k)).trans ?_
  rw [add_mul]
  refine (add_le_add (beam_small l) f).trans ?_
  linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (2^L))]

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

lemma beam_travel (x i : ℕ) :
    ∃ n ≤ 2*i, collatzStep^[n] x = T^[i] x := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨n,f,h⟩ := ih
    obtain ⟨b,l,g⟩ := shortcut_ordinary (T^[i] x)
    exact ⟨b+n,by omega,by rw [Function.iterate_add_apply,h,g,Function.iterate_succ_apply']⟩

lemma beam_late (d : DropsBelow K t x y) (l : s ≤ t) (b : z < K) :
    reachesTarget z (T^[s] x) ↔ reachesTarget z x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',delta_skip (b.trans_le (d.2.2 s l)),ih (by omega)]

lemma beam_early (d : DropsBelow K t x y) (p : BeamTime L t) :
    Timely K (32000*beamWidth L) (beamPoint L x) := by
  obtain ⟨u,v⟩ := p
  obtain ⟨n,h,q⟩ := beam_travel (beamPoint L x) (t-beamShift L)
  refine ⟨n,by omega,?_⟩
  rw [q,beamPoint,← Function.iterate_add_apply,Nat.sub_add_cancel u.le,d.1]
  exact d.2.1.le

noncomputable def beamLength (L : ℕ) := 40000*beamWidth L

def BeamSafe (H k L x : ℕ) :=
  Timely (2^k) (32000*beamWidth L) (beamPoint L x) ∧
  ∀ z < 2^H, reachesTarget z x → reachesTarget z (beamPoint L x)

lemma beam_safe (q : k ≤ H) :
    ∀ᶠ L : ℕ in atTop, ∀ x ≤ 2^L, ¬BeamLoss k L x → BeamSafe H k L x := by
  filter_upwards [beam_window (le_refl k),beam_window q] with L u v
  intro x r w
  obtain ⟨_,_,a,b,_⟩ := u x r w
  obtain ⟨_,_,c,d,_⟩ := v x r w
  exact ⟨beam_early a b,fun _ e => (beam_late c d.1.le e).mpr⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The entire common orbit can be generated by one common state
strictly below the cutoff. The empty intersection is allowed. -/
def BeamAnchor (H : ℕ) (s : Set ℕ) :=
  s.Nonempty → ∃ z ∈ s, z < 2^H ∧ ∀ u ∈ s, reachesTarget u z

lemma beam_anchored (x y : ℕ) :
    ∀ᶠ H : ℕ in atTop, BeamAnchor H (Common x y) := by
  by_cases h : (Common x y).Nonempty
  · obtain ⟨z,f,d⟩ := first_common h
    filter_upwards [eventually_ge_atTop z] with H l
    exact fun _ => ⟨z,f,l.trans_lt Nat.lt_two_pow_self,d⟩
  exact Eventually.of_forall (fun _ q => (h q).elim)

lemma beam_same (g : BeamAnchor H (Common x y)) (u : BeamSafe H k L x)
    (v : BeamSafe H k L y) :
    Common (beamPoint L x) (beamPoint L y) = Common x y := by
  apply Set.Subset.antisymm
  · intro z h
    exact ⟨follows (clock_reach shortcut_clock x _) h.1,
      follows (clock_reach shortcut_clock y _) h.2⟩
  intro z h
  obtain ⟨w,q,b,d⟩ := g ⟨z,h⟩
  exact common_forward ⟨u.2 _ b q.1,v.2 _ b q.2⟩ (d z h)

/-- No rate or countable-additivity assumption on the limiting law
is required. Fix a single finite sample and cover its first meetings. -/
theorem beam_anchor {μ : (Set ℕ → Prop) → ℝ} (h : CommonLaw μ) (e : 0 < ε) :
    ∃ M, ∀ᶠ H : ℕ in atTop, ∀ N ≥ M,
      mean N (fun s => flag (¬ BeamAnchor H s)) ≤ ε := by
  obtain ⟨M,p⟩ := h (ε/2) (half_pos e)
  have f : ∀ᶠ H : ℕ in atTop, ∀ a ∈ square M, BeamAnchor H (Common a.1 a.2) :=
    (eventually_all_finset _).mpr (fun a _ => beam_anchored a.1 a.2)
  refine ⟨M,?_⟩
  filter_upwards [f] with H l
  let Q := fun s => ¬ BeamAnchor H s
  have v : observation M Q = 0 := by
    rw [← mean_event,mean,sum_eq_zero,zero_div]
    exact fun a r => flag_no (not_not.mpr (l a r))
  intro N n
  rw [mean_event]
  have b := p M le_rfl Q
  rw [v] at b
  change observation N Q ≤ ε
  linarith only [(abs_le.mp b).1,(abs_le.mp (p N n Q)).2]

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

def BeamPair (L x y : ℕ) :=
  Common (beamPoint L x) (beamPoint L y) = Common x y ∧
  Fit (beamLength L) (beamPoint L x) (beamPoint L y)

lemma beam_pair (q : k ≤ H) :
    ∀ᶠ L : ℕ in atTop, ∀ x ≤ 2^L, ∀ y ≤ 2^L,
      ¬BeamLoss k L x → ¬BeamLoss k L y → BeamAnchor H (Common x y) → BeamPair L x y := by
  obtain ⟨B,h⟩ := fit_after (2^k)
  filter_upwards [beam_safe q,beam_large B] with L u d
  intro x a y b c e g
  have v := u x a c
  have w := u y b e
  have l : B ≤ beamWidth L := Nat.cast_le.mp (d.trans (Nat.le_ceil _))
  exact ⟨beam_same g v w,h _ _ (by unfold beamLength; omega) _ _ v.1 w.1⟩

lemma beam_union_pair {N : ℕ} {Q : Set ℕ → Prop} {V : ℕ → ℕ → Prop}
    (a : ∀ x ≤ N, ∀ y ≤ N, ¬P x → ¬P y → ¬Q (Common x y) → ¬V x y) :
    pairCount N V ≤ 12 * total N P * N + ∑ p ∈ square N, flag (Q (Common p.1 p.2)) := by
  rw [← abandoned_total,← sum_add_distrib,pairCount]
  refine sum_le_sum fun p m => ?_
  have h := (mem_Icc.mp (mem_product.mp m).1).2
  have g := (mem_Icc.mp (mem_product.mp m).2).2
  have r := (flag_bounds (P p.1)).1
  have s := (flag_bounds (P p.2)).1
  have t := (flag_bounds (Q (Common p.1 p.2))).1
  have v := (flag_bounds (V p.1 p.2)).2
  by_cases u : P p.1
  · rw [flag_yes u]
    linarith only [v,s,t]
  by_cases w : P p.2
  · rw [flag_yes w]
    linarith only [v,r,t]
  by_cases b : Q (Common p.1 p.2)
  · rw [flag_yes b]
    linarith only [v,r,s]
  rw [flag_no (a _ h _ g u w b)]
  linarith only [r,s,t]

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- The probability of losing even one common state, or failing the
finite-prefix test on the shifted pair, goes to zero. -/
theorem beam_failure :
    Tendsto (fun L => pairCount (2^L) (fun x y => ¬ BeamPair L x y) /
      (↑(2^L:ℕ):ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨μ,h⟩ := common_law
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨k,d⟩ := (beam_cost (by positivity : 0 < ε/48)).exists
  obtain ⟨M,a⟩ := beam_anchor h (by positivity : 0 < ε/4)
  obtain ⟨H,f,v⟩ := (a.and (eventually_ge_atTop k)).exists
  filter_upwards [beam_pair v,eventually_ge_atTop k,eventually_ge_atTop M] with L u l p
  let N := 2^L
  let Q := fun s => ¬ BeamAnchor H s
  let V := fun x y => ¬ BeamPair L x y
  have g : 0 < (N:ℝ) := by unfold N;positivity
  have r : 0 ≤ pairCount N V := sum_nonneg (fun _ _ => (flag_bounds _).1)
  have w := beam_union_pair (N:=N) (P:=BeamLoss k L) (Q:=Q) (V:=V)
    (fun x h y b c m n => not_not.mpr (u x h y b c m (not_not.mp n)))
  have j : mean N (fun s => flag (Q s)) ≤ ε/4 :=
    f _ (p.trans Nat.lt_two_pow_self.le)
  rw [mean,div_le_iff₀ (by positivity)] at j
  have o : total N (BeamLoss k L) ≤ ε/48*N := d L l
  have t := mul_le_mul_of_nonneg_right o g.le
  change dist (pairCount N V / (N:ℝ)^2) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  exact w.trans_lt (by linarith only [t,j,mul_pos e (sq_pos_of_pos g)])

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def beamCount (L : ℕ) (P : ℕ → ℕ → Prop) :=
  pairCount (2^L) (fun x y => P (beamPoint L x) (beamPoint L y))

variable {A : ℕ → ℕ → Prop} {Q : Set ℕ → Prop} {μ : (Set ℕ → Prop) → ℝ}

lemma beam_compare (a : Accurate (beamLength L) A Q) :
    |beamCount L A / (↑(2^L:ℕ):ℝ)^2 - observation (2^L) Q| ≤
      pairCount (2^L) (fun x y => ¬ BeamPair L x y) / (↑(2^L:ℕ):ℝ)^2 := by
  rw [← mean_event,mean,beamCount,pairCount,pairCount,← sub_div,← sum_sub_distrib,
    abs_div,abs_of_nonneg (sq_nonneg (↑(2^L:ℕ):ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro p _
  by_cases h : BeamPair L p.1 p.2
  · rw [a _ _ h.2,h.1,sub_self,abs_zero]
    exact (flag_bounds _).1
  rw [flag_yes h,abs_le]
  obtain ⟨r,s⟩ := flag_bounds (A (beamPoint L p.1) (beamPoint L p.2))
  obtain ⟨u,v⟩ := flag_bounds (Q (Common p.1 p.2))
  constructor <;> linarith only [r,s,u,v]

/-- Uniform in the choice of finite test, including tests chosen after
the sample is seen. The common time shift does not change the law. -/
theorem beam_uniform (h : CommonLaw μ) (e : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ A Q, Accurate (beamLength L) A Q →
      |beamCount L A / (↑(2^L:ℕ):ℝ)^2 - μ Q| ≤ ε := by
  obtain ⟨M,p⟩ := h (ε/2) (half_pos e)
  filter_upwards [eventually_ge_atTop M,beam_failure.eventually
    (gt_mem_nhds (half_pos e))] with L l v
  intro A Q a
  exact (abs_sub_le _ (observation (2^L) Q) _).trans
    ((add_le_add ((beam_compare a).trans (le_of_lt v))
      (p _ (l.trans Nat.lt_two_pow_self.le) Q)).trans_eq (add_halves ε))

theorem beam_limit (h : CommonLaw μ) {D : ℕ → ℕ → ℕ → Prop}
    (a : ∀ L, Accurate (beamLength L) (D L) Q) :
    Tendsto (fun L => beamCount L (D L) / (↑(2^L:ℕ):ℝ)^2) atTop (𝓝 (μ Q)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [beam_uniform h (half_pos e)] with L v
  rw [Real.dist_eq]
  exact (v _ _ (a L)).trans_lt (half_lt_self e)

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Compute the foreign-cycle test directly on the common prefix.
On a finite common set Fit returns it in full. An infinite common set
has no fork, hence neither does any subset of it. -/
def BeamFork (t x y : ℕ) := OtherFork (↑(prefixCore t x y) : Set ℕ)

lemma beam_finite (g : Fit t x y) (p : (Common x y).Finite) :
    (↑(prefixCore t x y) : Set ℕ) = Common x y := by
  apply Set.Subset.antisymm
  · exact fun _ h => core_in_true h
  intro z h
  have v := common_nonempty.mp (show (Common x y).Nonempty from ⟨z,h⟩)
  have f : Bounded x := by
    by_contra q
    exact (common_infinite.mpr ⟨v,q⟩) p
  exact mem_inter.mpr ⟨g.1 f z h.1,g.2.1 ((matched_bounded v).mp f) z h.2⟩

lemma beam_fork (t : ℕ) : Accurate t (BeamFork t) OtherFork := by
  intro x y g
  rcases (Common x y).finite_or_infinite with p|p
  · rw [BeamFork,beam_finite g p]
  have n := infinite_injective p
  have r : NoFork (↑(prefixCore t x y) : Set ℕ) :=
    Set.InjOn.mono (fun _ z => core_in_true z) n
  exact iff_of_false (fun h => h.1 r) (fun h => h.1 n)

lemma beam_main (t : ℕ) : Accurate t (MainSeen t) (fun s => 8 ∈ s) := by
  intro x y g
  rcases (Common x y).finite_or_infinite with p|p
  · change 8 ∈ (↑(prefixCore t x y) : Set ℕ) ↔ _
    rw [beam_finite g p]
  exact ⟨core_in_true,fun u => (eight_forces_fork u (infinite_injective p)).elim⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit

namespace CollatzConjecture.Ceiling.CentralCommonOrbit
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Frontier Fork CommonOrbitPower UniformPassagePower ComponentContrast PassageCount SimultaneousPassageClock
open FourthLevelFlux (scale scale_pos)
open RayAccounting (shortList trace_mem clock_reach clock_strict shortcut_clock ordinary_clock matched_bounded both_escape)
open UniformFirstWeight (Timely)
open PositiveStopLaw (delta_skip)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

noncomputable def beamScore (L : ℕ) :=
  (beamCount L (RayOpen (beamLength L) (beamLength L)) +
    2 * beamCount L (BeamFork (beamLength L))) / (↑(2^L:ℕ):ℝ)^2

variable {μ : (Set ℕ → Prop) → ℝ} {w : ℕ → ℝ}

theorem beam_magnet (h : CommonLaw μ) :
    Tendsto beamScore atTop (𝓝 (obstruction μ)) := by
  have a := beam_limit h (D:=fun L => RayOpen (beamLength L) (beamLength L))
    (Q:=Set.Infinite) (fun _ _ _ l => (ray_admissible le_rfl le_rfl).exact l)
  have b := beam_limit h (D:=fun L => BeamFork (beamLength L))
    (Q:=OtherFork) (fun _ => beam_fork _)
  refine (a.add (b.const_mul 2)).congr fun L => ?_
  rw [beamScore,add_div,mul_div_assoc]

/-- At the same narrow window the pair count through the distinguished
entrance has limit b_8^2. The ordinary edge is 8 -> 4. -/
theorem beam_home (p : DensityList w) :
    Tendsto (fun L => beamCount L (MainSeen (beamLength L)) / (↑(2^L:ℕ):ℝ)^2)
      atTop (𝓝 (w 8^2)) := by
  obtain ⟨μ,h⟩ := common_law
  have t := event_limit h (fun U => 8 ∈ U)
  simp only [mean_visit] at t
  have e := tendsto_nhds_unique t ((p 8).pow 2)
  rw [← e]
  exact beam_limit h (D:=fun L => MainSeen (beamLength L)) (fun _ => beam_main _)

/-- Every cofinal target list, however slowly or quickly it grows,
has this same value up to an additive error tending to zero. -/
theorem beam_diagonal (p : DensityList w) {D : ℕ → ℕ} (d : Tendsto D atTop atTop) :
    Tendsto (fun L => beamScore L - targetExcess (D L) w) atTop (𝓝 0) := by
  obtain ⟨μ,h⟩ := common_law
  simpa only [sub_self,Function.comp_def] using
    (beam_magnet h).sub ((excess_limit p h).comp d)

theorem beam_zero :
    Tendsto beamScore atTop (𝓝 0) ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨μ,h⟩ := common_law
  rw [← obstruction_zero_iff h]
  exact ⟨fun v => tendsto_nhds_unique (beam_magnet h) v,fun u => u ▸ beam_magnet h⟩

end CollatzConjecture.Ceiling.CentralCommonOrbit
