import Collatz.Community.Ledger.FirstExitRestartLoss
import Collatz.Community.Ledger.RecordSquarePrices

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
# Polynomial restart and the remaining price at first exit

The elementary bounds of n-7ec9de729d, retaining the original
launch weights. A path with no exit is always kept.
This covers finite samples without a distribution hypothesis.
The upper bound on the kept sum is open.
-/

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

/-- Earliest minimizing date, with comparison against the full path up to t. -/
structure RatineMin (w : ℕ → ℝ) (t x q : ℕ) : Prop where
  le : q ≤ t
  left : ∀ i < q, w q * T^[q] x < w i * T^[i] x
  all : ∀ i ≤ t, w q * T^[q] x ≤ w i * T^[i] x

theorem ratine_min (w : ℕ → ℝ) (t x : ℕ) : ∃ q, RatineMin w t x q := by
  let v (s : ℕ) := w s * T^[s] x
  obtain ⟨u,e,g⟩ := exists_min_image (range (t+1)) v
    ⟨0,mem_range.mpr (by omega)⟩
  have p : ∃ s, s ≤ t ∧ v s = v u := ⟨u,Nat.le_of_lt_succ (mem_range.mp e),rfl⟩
  let q := Nat.find p
  have a : q ≤ t ∧ v q = v u := Nat.find_spec p
  have h := a.1
  refine ⟨q,h,?_,fun i hi => a.2.le.trans (g i (mem_range.mpr (by omega)))⟩
  intro i l
  refine lt_of_le_of_ne (a.2.le.trans (g i (mem_range.mpr (by omega)))) ?_
  intro r
  exact Nat.find_min p l ⟨by omega,r.symm.trans a.2⟩

lemma RatineMin.unique (g : RatineMin w t x q) (e : RatineMin w t x s) : q = s := by
  rcases lt_trichotomy q s with h|h|h
  · exact False.elim ((e.left q h).not_ge (g.all s e.le))
  · exact h
  exact False.elim ((g.left s h).not_ge (e.all q g.le))

lemma RatineMin.step (p : BuckskinWeight w) (g : RatineMin w t x q) :
    BuckskinStep w q (T^[q] x) x := by
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i l
    have d := (g.left i l).trans_le (mul_le_mul_of_nonneg_right
      (p.strict.monotone l.le) (Nat.cast_nonneg _))
    exact_mod_cast lt_of_mul_lt_mul_left d (p.positive _).le
  simpa only [p.zero,one_mul,Function.iterate_zero_apply] using g.all 0 (Nat.zero_le _)

end CollatzConjecture.Ceiling.PolynomialRestartLoss

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma RatineMin.terminal (p : BuckskinWeight w) (g : RatineMin w t x q) :
    RatineMin w (t-q) (T^[q] x) 0 := by
  refine ⟨Nat.zero_le _,fun i h => by omega,?_⟩
  intro i h
  rw [p.zero,one_mul,Function.iterate_zero_apply,← Function.iterate_add_apply]
  have z := g.le
  apply le_of_mul_le_mul_left _ (p.positive q)
  rw [← mul_assoc,mul_comm (w q) (w i)]
  exact (g.all (i+q) (by omega)).trans
    (mul_le_mul_of_nonneg_right (p.submul i q) (Nat.cast_nonneg _))

lemma RatineMin.before (p : BuckskinWeight w) (g : RatineMin w t x q)
    (v : ChinoExit H t x) (m : 2*x ≤ H) : q < t := by
  have l := (g.step p).1.start
  have e := g.le
  by_contra! h
  rw [show q=t by omega] at l
  have := v.high
  omega

lemma RatineMin.odd (p : BuckskinWeight w) (a : w 1 < 2)
    (g : RatineMin w t x q) (v : ChinoExit H t x)
    (l : 0 < x) (m : 2*x ≤ H) : T^[q] x % 2 = 1 := by
  have o := g.before p v m
  have z := (g.terminal p).all 1 (by omega)
  rw [p.zero,one_mul,Function.iterate_zero_apply,Function.iterate_one] at z
  let y := T^[q] x
  have b : 0 < y := shortcutIterate_pos l _
  change (y:ℝ) ≤ w 1 * shortcutStep y at z
  change y % 2 = 1
  by_contra! h
  have e : y%2=0 := by omega
  rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr e)] at z
  have r : 2*(↑(y/2) : ℝ) = y := by exact_mod_cast (show 2*(y/2)=y by omega)
  have f : 0 < (↑(y/2):ℝ) := by exact_mod_cast (show 0 < y/2 by omega)
  exact (mul_lt_mul_of_pos_right a f).not_ge (r.trans_le z)

end CollatzConjecture.Ceiling.PolynomialRestartLoss

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

/-- The restarted clock is tested on the launch, so its original
weight is kept. A path with no exit is always kept. -/
def RatineKept (w : ℕ → ℝ) (H b x : ℕ) :=
  ∀ t, ChinoExit H t x → ∃ q, RatineMin w t x q ∧
    b < shortcutOddCount (t-q) (T^[q] x)

theorem ratine_kept (v : ChinoExit H t x) (g : RatineMin w t x q) :
    RatineKept w H b x ↔ b < chinoClock H (T^[q] x) := by
  rw [(v.shift g.le).clock]
  constructor
  · intro r
    obtain ⟨s,a,h⟩ := r t v
    rwa [g.unique a]
  intro h i u
  rw [v.unique u |>.symm]
  exact ⟨q,g,h⟩

lemma ratine_late (a : RatineKept w H b x) : ChinoLate H b x := by
  intro t v
  obtain ⟨q,g,r⟩ := a _ v
  have d := shortcutOddCount_add q (t-q) x
  rw [Nat.add_sub_of_le g.le] at d
  change shortcutOddCount t x = shortcutOddCount q x + shortcutOddCount (t-q) (T^[q] x) at d
  omega

lemma ratine_row (p : BuckskinWeight w) (h : 2 ≤ H)
    (l : 0 < x) (m : 2*x ≤ H) (r : ChinoLate H b x) (u : ¬ RatineKept w H b x) :
    ∃ q, BuckskinRow w (chinoClock H) (chinoTargets H) b q x := by
  have e : ∃ t, ChinoExit H t x := by
    by_contra! e
    exact u (fun t a => False.elim (e t a))
  obtain ⟨t,v⟩ := e
  obtain ⟨q,g⟩ := ratine_min w t x
  have z := g.step p
  have f := z.1.start
  have a : T^[q] x ∈ chinoTargets H := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨shortcutIterate_pos l _,by omega⟩,_,v.shift g.le,?_⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel g.le]
    exact v.top h m
  refine ⟨q,_,a,le_of_not_gt (fun k => u ((ratine_kept v g).2 k)),?_,z⟩
  rw [(v.shift g.le).clock]
  exact (r _ v).le.trans (chino_split g.le x)

end CollatzConjecture.Ceiling.PolynomialRestartLoss

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def ratineLoss (w : ℕ → ℝ) (H b : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :=
  chinoBill H S f (ChinoLate H b) - chinoBill H S f (RatineKept w H b)

theorem ratine_loss (p : BuckskinWeight w) (h : 2 ≤ H) (a : 0 ≤ W)
    (r : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ W) (u : ∀ x ∈ S, 0 < x ∧ 2*x ≤ H)
    (d : ∀ i ≤ b, H * baftMass ((chinoTargets H).filter fun y => chinoClock H y = i) ≤ Z) :
    ∃ n : ℕ, ratineLoss w H b S f ∈
      Set.Icc 0 (W*Z*(∑ t ∈ range n, buckskinCost w b t)) := by
  let L := S.filter (ChinoLate H b)
  let K := RatineKept w H b
  have e : L.filter K = S.filter K := by
    ext x
    simp only [L,mem_filter]
    exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,ratine_late z.2⟩,z.2⟩⟩
  have g : ∀ x ∈ L.filter (fun x => ¬ K x),
      ∃ q, BuckskinRow w (chinoClock H) (chinoTargets H) b q x := by
    intro x z
    obtain ⟨v,l⟩ := mem_filter.mp z
    obtain ⟨t,q⟩ := mem_filter.mp v
    exact ratine_row p h (u x t).1 (u x t).2 q l
  obtain ⟨n,k⟩ := buckskin_weighted p.positive (chinoClock H) (by omega) a
    (fun _ z => (mem_Icc.mp (mem_filter.mp z).1).1) d
    (fun x z => (r x (mem_filter.mp (mem_filter.mp z).1).1).2) g
  refine ⟨n,?_⟩
  change H * (∑ x ∈ L, f x / (x:ℝ)^2) - H * (∑ x ∈ S.filter K, f x / (x:ℝ)^2) ∈ _
  rw [← e,← sum_filter_add_sum_filter_not L K,mul_add,add_sub_cancel_left]
  refine Set.mem_Icc.mpr ⟨?_,k⟩
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x z
  exact div_nonneg (r x (mem_filter.mp (mem_filter.mp z).1).1).1 (sq_nonneg _)

end CollatzConjecture.Ceiling.PolynomialRestartLoss

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

lemma ratine_cut : Tendsto chinoCut atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*3^b)] with H h
  have a := Nat.le_log_of_pow_le (by decide : 1 < 3) (show 3^b ≤ H/2 by omega)
  exact a.trans (Nat.le_succ _)

theorem polynomial_restart_small (a : 1 ≤ α) (r : 2 < ρ) (e : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ),
      0 ≤ W → (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ W) → (∀ x ∈ S, 0 < x ∧ 2*x ≤ H) →
      ratineLoss (buckskinPoly α ρ) H (chinoCut H) S f ∈
        Set.Icc 0 (W*ε*((chinoCut H:ℝ)+1)) := by
  have p := buckskin_power (by linarith : 0 < α) (by linarith : 0 < ρ)
  have t := ratine_cut.eventually (buckskin_little p.positive (buckskin_summable a r)
    (show 0 < ε/64 by positivity))
  filter_upwards [t,eventually_ge_atTop 12] with H o h
  intro S f W v s u
  obtain ⟨n,k⟩ := ratine_loss p (by omega) v s u (fun _ z => chino_targets h (chino_cut h).2 z)
  exact ⟨k.1,k.2.trans ((mul_le_mul_of_nonneg_left (o n) (by positivity)).trans_eq (by ring))⟩

theorem polynomial_restart_bounded (a : 1 ≤ α) (r : 3 < ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (H : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ),
      12 ≤ H → 0 ≤ W → (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ W) → (∀ x ∈ S, 0 < x ∧ 2*x ≤ H) →
      ratineLoss (buckskinPoly α ρ) H (chinoCut H) S f ∈ Set.Icc 0 (D*W) := by
  have p := buckskin_power (by linarith : 0 < α) (by linarith : 0 < ρ)
  obtain ⟨K,g,o⟩ := buckskin_bounded p.positive (buckskin_moment a r)
  refine ⟨64*K,by positivity,?_⟩
  intro H S f W h v s u
  obtain ⟨n,k⟩ := ratine_loss p (by omega) v s u (fun _ z => chino_targets h (chino_cut h).2 z)
  exact ⟨k.1,k.2.trans ((mul_le_mul_of_nonneg_left (o _ n) (by positivity)).trans_eq (by ring))⟩

end CollatzConjecture.Ceiling.PolynomialRestartLoss

namespace CollatzConjecture.Ceiling.PolynomialRestartLoss
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux NeighbourSlopeWalk IntegerTritTrace IntegerEntryTrace PassageCount GeometricRecordClock TiltedRecordUpper LocalDescentCones DescentSquareTail FirstExitRestartLoss RecordSquarePrices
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

noncomputable def ratineCap (α ρ : ℝ) (x : ℕ) :=
  ⌈α*((x:ℝ)^ρ⁻¹-1)⌉₊

lemma ratine_cap (a : 0 < α) (r : 0 < ρ) (x : ℕ) :
    (x:ℝ) ≤ buckskinPoly α ρ (ratineCap α ρ x) := by
  unfold buckskinPoly
  rw [← Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) r,
    le_div_iff₀ a]
  unfold ratineCap
  linarith only [Nat.le_ceil (α*((x:ℝ)^ρ⁻¹-1))]

lemma RatineMin.extend (p : BuckskinWeight w) (g : RatineMin w t x q)
    (l : 0 < x) (h : (x:ℝ) ≤ w t) (v : t ≤ s) : RatineMin w s x q := by
  refine ⟨g.le.trans v,g.left,?_⟩
  intro i e
  rcases le_total i t with d|d
  · exact g.all i d
  refine (g.step p).2.trans (h.trans ((p.strict.monotone d).trans ?_))
  exact le_mul_of_one_le_right (p.positive _).le
    (by exact_mod_cast (show 1 ≤ T^[i] x from shortcutIterate_pos l i))

theorem ratine_finite_probe (a : 0 < α) (r : 0 < ρ) (l : 0 < x) :
    RatineMin (buckskinPoly α ρ) t x q ↔
      RatineMin (buckskinPoly α ρ) (min t (ratineCap α ρ x)) x q := by
  rcases le_total t (ratineCap α ρ x) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have z := buckskin_power a r
  constructor
  · intro g
    obtain ⟨k,d⟩ := ratine_min (buckskinPoly α ρ) (ratineCap α ρ x) x
    rwa [g.unique (d.extend z l (ratine_cap a r x) h)]
  exact fun g => g.extend z l (ratine_cap a r x) h

theorem ratine_infinite_probe (a : 0 < α) (r : 0 < ρ) (l : 0 < x) :
    ∃ q ≤ ratineCap α ρ x, ∀ t ≥ q, RatineMin (buckskinPoly α ρ) t x q := by
  obtain ⟨q,g⟩ := ratine_min (buckskinPoly α ρ) (ratineCap α ρ x) x
  refine ⟨q,g.le,fun t h => ?_⟩
  rcases le_total t (ratineCap α ρ x) with d|d
  · exact ⟨h,g.left,fun i e => g.all i (e.trans d)⟩
  exact g.extend (buckskin_power a r) l (ratine_cap a r x) d

end CollatzConjecture.Ceiling.PolynomialRestartLoss
