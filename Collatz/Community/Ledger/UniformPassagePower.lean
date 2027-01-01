import Collatz.Community.Ledger.HighComponentPower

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
# A first-entrance power bound with a logarithmic deadline for EVERY sample

Compare Anton Shakov n-11bdcbd5b3 on minima and Eric Hou
n-470c81cb72 on the sharper exponent and target dependence.
Uses Hou's elementary crossing idea, together with the project's
trit and landing laws. No marked mixing assumption here.

Let H=2^h and N < 2^L. Sample x uniformly in [1,N]. Look for
the first shortcut value STRICTLY below H, allowing time zero.

* simultaneous_restart controls all dyadic first arrivals
  together with the same power. restart_discard applies to
  the two orders of Anton n-a9bd8a5d1a: excluded restarts cost
  O(2^k/k^(10/7)), counting original n. This part uses no
  density model of the candidates or upper bound on the time
  of the first arrival below H. Compare mali n-6afe26e238.
* late_power: misses by date 150*L have probability at most
  B 2^(-5*floor(h/350)), hence O(H^(-1/70)).
* first_entrance_power also allows marking any set of at most
  H 2^(-14*floor(h/350)) endpoints. The same order bounds the
  probability that x>=H/2 and either the first entrance has not
  occurred by the deadline, or it occurs in the marked set.
  All starts >=H are included among the tested starts. The
  denominator is always N. No first-entry independence is used.

The key is to pay the price of slow sites at their own thresholds.
maximal_above transfers the limiting density to finite counts for
a predicate respecting steps only above a threshold. The correction
for crossing the lower half-octave is retained. slow_crossing shows
that a late path has a slow site at a FIRST crossing, so the resulting
bounds can be added over all heights.

All constants are independent of the two heights and of N. This
estimate alone does not force any given orbit to reach 1.
-/

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-!
## A maximal estimate with a finite stopping boundary

The label need only respect the step at x >= H. Prior to an odd
first landing at a >= H the entire ordinary prefix stays above
the stopping boundary. Include the possible boundary hit in the
recursion for even starts separately.
-/

theorem AboveRule.limit (p : AboveRule H P) :
    ∃ d : ℝ, Tendsto (positiveStartsFraction P) atTop (𝓝 d) := by
  obtain ⟨Q,g,e⟩ := repair_doubling (R:=H) (P:=P) (fun x v => p x v.le)
  have f : ∀ x > 2*H, Q (T x) ↔ Q x := by
    intro x h
    have r := step_floor x
    rw [← g _ (by omega : H < T x),← g _ (by omega : H < x),p x (by omega)]
  obtain ⟨d,u,_⟩ := odd_limit e _ f
  exact ⟨d,same_density_outside (R:=H) (fun x v => (g x v).symm) u⟩

lemma AboveRule.ordinary (p : AboveRule H P) (u : H ≤ x) : P (collatzStep x) ↔ P x := by
  rcases Nat.even_or_odd x with e|o
  · simpa only [shortcutStep,collatzStep,T,e,ite_true] using p x u
  have t : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  rw [t,← p (2*T x) (u.trans (step_floor _)),T_even,p _ u]

lemma AboveRule.lifted (p : AboveRule H P) (v : firstOddLanding R x = some a)
    (u : H ≤ a) (l : P a) : H ≤ x ∧ P x := by
  obtain ⟨t,r,w,o,b⟩ := cell_iff.mp v
  clear v
  induction t generalizing x with
  | zero => rw [show x=a from r];exact ⟨u,l⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply] at r
    obtain ⟨d,s⟩ := ih r (fun i h => by rw [← Function.iterate_succ_apply];exact b _ (by omega))
    have z : H ≤ x := by
      by_contra! e
      have f : ¬ Odd x := fun q => b 0 (by omega) ⟨e.le.trans (u.trans w),q⟩
      rw [collatzStep,ite_eq_left (Nat.not_odd_iff_even.mp f)] at d
      omega
    exact ⟨z,(AboveRule.ordinary p z).mp s⟩

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

def AbovePart (H : ℕ) (P : ℕ → Prop) (n : ℕ) := H ≤ n ∧ P n

lemma above_union (p : AboveRule H P) (R N : ℕ) :
    (∑ a ∈ eligibleMembers (AbovePart H P) R,
      positiveStartsFraction (fun x => firstOddLanding R x = some a) N) ≤
        positiveStartsFraction P N := by
  simp_rw [← population_rate,population,← sum_boole]
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases e : ∃ a ∈ eligibleMembers (AbovePart H P) R, firstOddLanding R x = some a
  · obtain ⟨a,t,q⟩ := e
    rw [sum_eq_single_of_mem a t,ite_eq_left q,
      ite_eq_left ((AboveRule.lifted p q (mem_filter.mp t).2.1.1 (mem_filter.mp t).2.1.2).2)]
    intro b _ v
    exact ite_eq_right (fun g => v (Option.some.inj (g.symm.trans q)))
  refine le_trans (b:=(0:ℝ)) (le_of_eq (sum_eq_zero fun a l => ?_)) (ite_nonneg zero_le_one le_rfl)
  exact ite_eq_right fun q => e ⟨a,l,q⟩

theorem above_members_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ H P, AboveRule H P → ∀ D : ℝ,
      Tendsto (positiveStartsFraction P) atTop (𝓝 D) → ∀ R,
        ((eligibleMembers (AbovePart H P) R).card:ℝ) ≤ A*R*D := by
  obtain ⟨A,w,h,t⟩ := uniform_cells
  refine ⟨A,h,fun H P p D d R => ?_⟩
  have b : ∑ a ∈ eligibleMembers (AbovePart H P) R, w R a ≤ D :=
    le_of_tendsto_of_tendsto' (tendsto_finsetSum
      (f:=fun a => positiveStartsFraction (fun x => firstOddLanding R x = some a))
      _ (fun a _ => (t R a).1)) d (above_union p R)
  have f (a : ℕ) (u : a ∈ eligibleMembers (AbovePart H P) R) : 1 ≤ A*R*w R a := by
    obtain ⟨l,_,o,z⟩ := mem_filter.mp u
    exact (t R a).2.2 o z (mem_Icc.mp l).2
  have j := sum_le_sum f
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at j
  exact j.trans (mul_le_mul_of_nonneg_left b (by positivity))

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

lemma AboveRule.odd_up (p : AboveRule H P) (o : Odd n) (v : AbovePart H P n) :
    AbovePart H P (4*n+1) := by
  obtain ⟨u,l⟩ := v
  have t : T (4*n+1) = 2*(2*T n) := by
    have := T_odd (show Odd (4*n+1) by rw [Nat.odd_iff];omega)
    have := T_odd o
    omega
  have z := step_floor n
  refine ⟨by omega,?_⟩
  rw [← p (4*n+1) (by omega),t,← p (2*(2*T n)) (by omega),T_even,
    ← p (2*T n) (by omega),T_even,p n u]
  exact l

lemma above_step (p : AboveRule H P) (N : ℕ) :
    (population (AbovePart H P) N).card ≤ (population (AbovePart H P) (N/2)).card +
      (lowerMarks H P).card + (eligibleMembers (AbovePart H P) N).card +
      (eligibleMembers (AbovePart H P) (4*N+1)).card := by
  let Q := AbovePart H P
  let E := (population Q N).filter Even
  let O := (population Q N).filter fun n => Odd n ∧ 3 ∣ n
  have s : population Q N ⊆ E ∪ eligibleMembers Q N ∪ O := by
    intro n h
    obtain ⟨l,g⟩ := mem_filter.mp h
    rcases Nat.even_or_odd n with e|o
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,e⟩))
    by_cases q : 3 ∣ n
    · exact mem_union_right _ (mem_filter.mpr ⟨h,o,q⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨l,g,o,q⟩))
  have a : E.card ≤ (population Q (N/2)).card + (lowerMarks H P).card := by
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn (fun n => n/2) ?_ ?_
    · intro n h
      change n/2 ∈ population Q (N/2) ∪ lowerMarks H P
      obtain ⟨t,e⟩ := mem_filter.mp h
      obtain ⟨l,b,g⟩ := mem_filter.mp t
      obtain ⟨u,v⟩ := mem_Icc.mp l
      have q : P (n/2) := by simpa only [T,ite_eq_left e] using (p n b).mpr g
      rw [Nat.even_iff] at e
      rcases le_or_gt H (n/2) with r|r
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,r,q⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr r,by omega,q⟩)
    intro n h m w l
    have := Nat.even_iff.mp (mem_filter.mp h).2
    have := Nat.even_iff.mp (mem_filter.mp w).2
    dsimp at l
    omega
  have b : O.card ≤ (eligibleMembers Q (4*N+1)).card := by
    refine card_le_card_of_injOn (fun n => 4*n+1) ?_ ?_
    · intro n h
      change 4*n+1 ∈ eligibleMembers Q (4*N+1)
      obtain ⟨t,o,q⟩ := mem_filter.mp h
      obtain ⟨l,g⟩ := mem_filter.mp t
      have := (mem_Icc.mp l).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
        AboveRule.odd_up p o g,Nat.odd_iff.mpr (by omega),by omega⟩
    intro n _ m _ l
    dsimp at l
    omega
  exact (card_le_card s).trans ((card_union_le ..).trans
    (add_le_add ((card_union_le ..).trans (add_le_add_left a _)) b))

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-- The extra term is the price of an even step landing in the
marked bottom half-octave. It is necessary for arbitrary labels. -/
theorem maximal_above :
    ∃ B : ℝ, 0 < B ∧ ∀ H, 0 < H → ∀ P, AboveRule H P → ∀ D : ℝ,
      Tendsto (positiveStartsFraction P) atTop (𝓝 D) → ∀ N,
        ((population (AbovePart H P) N).card:ℝ) ≤
          (B*D + 2*((lowerMarks H P).card:ℝ)/H)*N := by
  obtain ⟨A,h,f⟩ := above_members_bound
  refine ⟨12*A,by positivity,fun H l P p D d => ?_⟩
  have e : 0 ≤ D := ge_of_tendsto' d fun n => by rw [← population_rate];positivity
  let z : ℝ := ((lowerMarks H P).card:ℝ)/H
  have zp : 0 ≤ z := by unfold z; positivity
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases v : N < H
    · have a : population (AbovePart H P) N = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x q => ?_
        exact v.not_ge ((mem_filter.mp q).2.1.trans (mem_Icc.mp (mem_filter.mp q).1).2)
      rw [a,card_empty,Nat.cast_zero];positivity
    have r := Nat.cast_le (α:=ℝ) |>.mpr (above_step p N)
    push_cast at r
    have b := add_le_add (add_le_add (add_le_add (ih (N/2) (by omega))
      (show ((lowerMarks H P).card:ℝ) ≤ z*N by
        unfold z
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (not_lt.mp v)) (by positivity)))
      (f H P p D d N)) (f H P p D d (4*N+1))
    push_cast at b
    refine (r.trans b).trans ?_
    have w : (2:ℝ)*(N/2:ℕ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
    have t : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rw [mul_div_assoc] at b ⊢
    change (12*A*D+2*z)*_+_+_+_ ≤ (12*A*D+2*z)*_
    linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ A*D by positivity),
      mul_le_mul_of_nonneg_right w zp, mul_le_mul_of_nonneg_right t (show 0 ≤ A*D by positivity)]

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-!
## A label on a single threshold, uniformly over the starting sample

Include marked starts in the bottom half-octave. They can occur
only if the sample reaches at least half the threshold.
-/

def HalfAbove (H : ℕ) (P : ℕ → Prop) (x : ℕ) := H ≤ 2*x ∧ P x

lemma half_inclusion (H : ℕ) (P : ℕ → Prop) (N : ℕ) :
    population (HalfAbove H P) N ⊆ population (AbovePart H P) N ∪ lowerMarks H P := by
  intro x r
  obtain ⟨l,g,p⟩ := mem_filter.mp r
  rcases le_or_gt H x with a|a
  · exact mem_union_left _ (mem_filter.mpr ⟨l,a,p⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr a,g,p⟩)

theorem half_maximal :
    ∃ B : ℝ, 0 < B ∧ ∀ H, 0 < H → ∀ P, AboveRule H P → ∀ D : ℝ,
      Tendsto (positiveStartsFraction P) atTop (𝓝 D) → ∀ N,
        ((population (HalfAbove H P) N).card:ℝ) ≤
          (B*D + 4*((lowerMarks H P).card:ℝ)/H)*N := by
  obtain ⟨A,t,g⟩ := maximal_above
  refine ⟨A,t,fun H l P p D d N => ?_⟩
  have e : 0 ≤ D := ge_of_tendsto' d fun n => by rw [← population_rate];positivity
  rcases lt_or_ge (2*N) H with r|r
  · have a : population (HalfAbove H P) N = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x q => ?_
      obtain ⟨u,i,_⟩ := mem_filter.mp q
      have := (mem_Icc.mp u).2
      omega
    rw [a,card_empty,Nat.cast_zero];positivity
  have v := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (half_inclusion H P N)).trans
    (card_union_le _ _))
  rw [Nat.cast_add] at v
  have b : ((lowerMarks H P).card:ℝ) ≤ 2*(lowerMarks H P).card/H*N := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have q : (H:ℝ) ≤ 2*N := by exact_mod_cast r
    linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (lowerMarks H P).card)]
  refine (v.trans (add_le_add (g _ l _ p _ d N) b)).trans_eq ?_
  ring

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

lemma FewMarks.fraction (v : FewMarks h n P) :
    (4*((lowerMarks (2^h) P).card:ℝ)/(2:ℝ)^h)*2^(5*n) ≤ 4 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ v) (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

theorem half_power :
    ∃ B : ℝ, 0 < B ∧ ∀ h n : ℕ, 150 ≤ h → 350*n ≤ h → h ≤ longDepth n →
      ∀ P, AboveRule (2^h) P → FewMarks h n P → ∀ N,
        ((population (HalfAbove (2^h) P) N).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨C,c⟩ := some_bound
  obtain ⟨A,t,g⟩ := half_maximal
  have r := passagePrice_pos c
  have p := scale_pos
  refine ⟨A*(passagePrice C/scale)+4,by positivity,fun h n q e f P a b N => ?_⟩
  obtain ⟨D,u⟩ := AboveRule.limit a
  have l := passage_power q e f a u c b
  have v := g _ (by positivity) P a D u N
  push_cast at v
  refine (mul_le_mul_of_nonneg_right v (by positivity)).trans ?_
  have w : D * 2^(5*n) ≤ passagePrice C / scale :=
    (le_div_iff₀ p).mpr (by linarith only [l])
  rw [mul_right_comm,add_mul,mul_assoc A]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left w t.le) (FewMarks.fraction b)) (by positivity)

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-- The first endpoint belongs to the selected set or there is
no first endpoint. The latter possibility is charged as well. -/
def SelectedBelow (H : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∀ t y, DropsBelow H t x y → y ∈ S

lemma selected_immediate (u : x < H) : SelectedBelow H S x ↔ x ∈ S := by
  refine ⟨fun p => p 0 x ⟨rfl,u,fun _ h => by omega⟩,fun p t y v => ?_⟩
  have l : t=0 := by
    by_contra! h
    exact u.not_ge (v.2.2 0 (by omega))
  have g := v.1
  rw [l,Function.iterate_zero_apply] at g
  rwa [← g]

lemma selected_rule (H : ℕ) (S : Finset ℕ) : AboveRule H (SelectedBelow H S) := by
  intro x e
  constructor
  · intro p t y v
    cases t with
    | zero => exact (v.2.1.not_ge ((show x=y from v.1) ▸ e)).elim
    | succ t =>
      refine p t y ⟨by rw [← Function.iterate_succ_apply];exact v.1,v.2.1,fun i l => ?_⟩
      rw [← Function.iterate_succ_apply]
      exact v.2.2 _ (by omega)
  intro p t y v
  refine p (t+1) y ⟨by rw [Function.iterate_succ_apply];exact v.1,v.2.1,fun i l => ?_⟩
  cases i with
  | zero => exact e
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact v.2.2 _ (by omega)

lemma selected_few (u : (S.card:ℝ)*2^(14*n) ≤ 2^h) :
    FewMarks h n (SelectedBelow (2^h) S) := by
  have l : lowerMarks (2^h) (SelectedBelow (2^h) S) ⊆ S := by
    intro x g
    obtain ⟨e,_,v⟩ := mem_filter.mp g
    exact (selected_immediate (mem_range.mp e)).mp v
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card l)) (by positivity)).trans u

lemma DropsBelow.carries (w : DropsBelow K t x y) (l : H ≤ K)
    (a : AboveRule H P) : P y ↔ P x :=
  w.label (AboveRule.stronger a l)

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

def SlowAt (j : ℕ) := HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (slowSites j))

lemma SlowAt.start (u : x ∈ slowSites j) : SlowAt j x := by
  obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp u).1
  exact ⟨by rw [pow_succ];omega,(selected_immediate r).mpr u⟩

lemma SlowAt.pull (p : DropsBelow (2^R) t x y) (l : j < R) (u : SlowAt j y) :
    SlowAt j x := by
  have v := p.record.start
  exact ⟨u.1.trans (Nat.mul_le_mul_left _ v),
    (DropsBelow.carries p (Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt l))
      (selected_rule _ _)).mp u.2⟩

theorem slow_crossing (u : 150 ≤ h) (e : 2^h ≤ x) (q : x < 2^L)
    (late : ∀ t ≤ 150*L, 2^h ≤ T^[t] x) :
    ∃ j ∈ Ico h L, SlowAt j x := by
  induction L using Nat.strong_induction_on generalizing x with
  | ind L ih =>
    have v := Nat.lt_of_not_ge (fun a : L ≤ h => q.not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans e))
    let j := L-1
    have d : j+1=L := by unfold j;omega
    by_cases c : x < 2^j
    · obtain ⟨i,r,b⟩ := ih j (by omega) e c (fun t l => late t (by omega))
      obtain ⟨s,t⟩ := mem_Ico.mp r
      exact ⟨i,mem_Ico.mpr ⟨s,by omega⟩,b⟩
    let m := j/150
    have a : 1 ≤ m := by unfold m;omega
    have b : m ≤ j := by unfold m;omega
    rcases lt_or_ge (93*m) (shortcutOddCount (150*m) x) with f|f
    · exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,
        SlowAt.start (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp c,by rwa [d]⟩,f⟩)⟩
    let R := max h (L-m)
    have r : R ≤ j := by unfold R;omega
    obtain ⟨i,g,z,w,_⟩ := drops_first ((Nat.pow_le_pow_right (by decide) r).trans (not_lt.mp c))
      (good_crossing q (by unfold R;omega : L ≤ R+m) (by unfold R;omega) f)
    have k : 2^h ≤ z := w.1 ▸ late i (by omega)
    have l : R = L-m := by
      have : h < R := Nat.lt_of_not_ge (fun a : R ≤ h =>
        w.2.1.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) a).trans k))
      unfold R at *;omega
    have y : ∀ t ≤ 150*R, 2^h ≤ T^[t] z := by
      intro t o
      rw [← w.1,← Function.iterate_add_apply]
      exact late _ (by omega)
    obtain ⟨t,p,A⟩ := ih R (by omega) k w.2.1 y
    obtain ⟨s,t'⟩ := mem_Ico.mp p
    exact ⟨t,mem_Ico.mpr ⟨s,by omega⟩,SlowAt.pull w t' A⟩

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

lemma depth_twice (l : 2 ≤ n) : n+2 ≤ (2:ℕ)^n := by
  induction n,l using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

lemma slow_few (j : ℕ) :
    FewMarks (j+1) (j/350-1) (SelectedBelow (2^(j+1)) (slowSites j)) := by
  apply selected_few
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (show 14*(j/350-1) ≤ 6*(j/150) by omega)) (by positivity)) (slow_card _)

def SlowUniform (B : ℝ) :=
  ∀ j : ℕ, 1050 ≤ j → ∀ N, ((population (SlowAt j) N).card:ℝ) * 2^(5*(j/350)) ≤ B*N

theorem slow_uniform : ∃ B, 0 < B ∧ SlowUniform B := by
  obtain ⟨A,t,g⟩ := half_power
  refine ⟨32*A,by positivity,fun j l N => ?_⟩
  let n := j/350-1
  have e : j+1 ≤ longDepth n := by
    have r := depth_twice (by unfold n;omega : 2 ≤ n)
    unfold longDepth
    omega
  have v := g (j+1) n (by omega) (by unfold n;omega) e _ (selected_rule _ _) (slow_few j) N
  change ((population (SlowAt j) N).card:ℝ) * 2^(5*n) ≤ A*N at v
  rw [show 5*(j/350)=5*n+5 by unfold n;omega,pow_add]
  linarith only [v]

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

noncomputable def slowRate (j : ℕ) :=
  (370-(↑(j%350):ℝ))/(2:ℝ)^(5*(j/350))

lemma slowRate_nn (j : ℕ) : 0 ≤ slowRate j := by
  have e : (↑(j%350):ℝ) ≤ 349 := by exact_mod_cast (show j%350 ≤ 349 by omega)
  exact div_nonneg (by linarith) (by positivity)

lemma slowRate_step (j : ℕ) :
    1/(2:ℝ)^(5*(j/350)) + slowRate (j+1) ≤ slowRate j := by
  unfold slowRate
  by_cases a : j%350 = 349
  · rw [show (j+1)%350=0 by omega,show (j+1)/350=j/350+1 by omega,
      show 5*(j/350+1)=5*(j/350)+5 by omega,pow_add,a]
    push_cast
    field_simp
    norm_num
  rw [show (j+1)%350=j%350+1 by omega,show (j+1)/350=j/350 by omega,
    ← add_div,Nat.cast_succ]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem slow_sum (b : 0 < B) (p : SlowUniform B)
    (u : 1050 ≤ h) (e : h ≤ L) (N : ℕ) :
    (∑ j ∈ Ico h L, ((population (SlowAt j) N).card:ℝ)) ≤
      B*N * (370/2^(5*(h/350))) := by
  have v : ∑ j ∈ Ico h L, ((population (SlowAt j) N).card:ℝ) ≤
      B*N * ∑ j ∈ Ico h L, (slowRate j - slowRate (j+1)) := by
    rw [mul_sum]
    refine sum_le_sum fun j r => ?_
    have f := (le_div_iff₀ (by positivity)).mpr (p j (u.trans (mem_Ico.mp r).1) N)
    rw [div_eq_mul_one_div] at f
    exact f.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (slowRate_step _)) (by positivity))
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ e,neg_sub] at v
  exact v.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (slowRate_nn _)).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))) (by positivity))

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

def LateThrough (h L x : ℕ) := ∀ t ≤ 150*L, 2^h ≤ T^[t] x

theorem late_union (u : 150 ≤ h) (g : N < 2^L) :
    population (LateThrough h L) N ⊆
      (Ico h L).biUnion fun j => population (SlowAt j) N := by
  intro x r
  obtain ⟨l,p⟩ := mem_filter.mp r
  obtain ⟨j,f,b⟩ := slow_crossing u (p 0 (Nat.zero_le _)) ((mem_Icc.mp l).2.trans_lt g) p
  exact mem_biUnion.mpr ⟨j,f,mem_filter.mpr ⟨l,b⟩⟩

theorem late_power :
    ∃ B : ℝ, 0 < B ∧ ∀ h L N : ℕ, N < 2^L →
      ((population (LateThrough h L) N).card:ℝ)*2^(5*(h/350)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := slow_uniform
  refine ⟨370*A+1024,by positivity,fun h L N v => ?_⟩
  rcases lt_or_ge h 1050 with f|f
  · have c : (population (LateThrough h L) N).card ≤ N := by
      exact (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Icc];omega)
    have b : (2:ℝ)^(5*(h/350)) ≤ 1024 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 5*(h/350) ≤ 10 by omega)).trans_eq (by norm_num)
    rw [mul_comm _ ((2:ℝ)^_)]
    exact mul_le_mul (b.trans (le_add_of_nonneg_left (by positivity)))
      (Nat.cast_le.mpr c) (by positivity) (by positivity)
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (late_union (by omega : 150 ≤ h) v)).trans card_biUnion_le)
  rw [Nat.cast_sum] at w
  rcases le_total h L with e|e
  · have p := w.trans (slow_sum t g f e N)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at p
    linarith only [p,Nat.cast_nonneg (α:=ℝ) N]
  rw [Ico_eq_empty_of_le e,sum_empty] at w
  exact (mul_nonpos_of_nonpos_of_nonneg w (by positivity)).trans (by positivity)

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

/-- Late, missing or selected first endpoint, at the common deadline. -/
def SelectedBy (h L : ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∀ t ≤ 150*L, ∀ y, DropsBelow (2^h) t x y → y ∈ S

lemma missed_or_marked (p : SelectedBy h L S x) :
    LateThrough h L x ∨ SelectedBelow (2^h) S x := by
  by_cases a : LateThrough h L x
  · exact Or.inl a
  unfold LateThrough at a
  push Not at a
  obtain ⟨i,u,e⟩ := a
  refine Or.inr fun t y r => p t ?_ y r
  exact (le_of_not_gt fun q => e.not_ge (r.2.2 i q)).trans u

lemma passage_subset (h L N : ℕ) (S : Finset ℕ) :
    population (HalfAbove (2^h) (SelectedBy h L S)) N ⊆
      population (LateThrough h L) N ∪ population (HalfAbove (2^h) (SelectedBelow (2^h) S)) N := by
  intro x r
  obtain ⟨v,u,e⟩ := mem_filter.mp r
  rcases missed_or_marked e with l|l
  · exact mem_union_left _ (mem_filter.mpr ⟨v,l⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨v,u,l⟩)

theorem first_entrance_power :
    ∃ B : ℝ, 0 < B ∧ ∀ h L N : ℕ, N < 2^L → ∀ S : Finset ℕ,
      (S.card:ℝ)*2^(14*(h/350)) ≤ 2^h →
      ((population (HalfAbove (2^h) (SelectedBy h L S)) N).card:ℝ) * 2^(5*(h/350)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := late_power
  obtain ⟨B,r,f⟩ := half_power
  refine ⟨A+B+1,by positivity,fun h L N v S s => ?_⟩
  rcases le_or_gt 150 h with q|q
  · have u := f h (h/350) q (by omega) ((show h ≤ 350*(h/350+1) by omega).trans
      (long_ge _)) _ (selected_rule _ _) (selected_few s) N
    have e := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_le_card (passage_subset h L N S)).trans (card_union_le _ _))
    rw [Nat.cast_add] at e
    have b := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (2:ℝ)^(5*(h/350)))
    linarith only [b,g h L N v,u,Nat.cast_nonneg (α:=ℝ) N]
  have z : (population (HalfAbove (2^h) (SelectedBy h L S)) N).card ≤ N :=
    (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Icc];omega)
  rw [show h/350=0 by omega,mul_zero,pow_zero,mul_one]
  exact (Nat.cast_le.mpr z).trans (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_left (by positivity)))

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

/-!
## Restart at any dyadic record, counting the original inputs

For all upper cutoffs at once, with no bound on the first arrival time.
This version keeps the order of the shortcut clocks in n-a9bd8a5d1a.
-/

def SlowRestart (h x : ℕ) :=
  ∃ L t y, DropsBelow (2^L) t x y ∧ LateThrough h L y

lemma restart_slow (u : 150 ≤ h) (e : SlowRestart h x) :
    ∃ j ≥ h, SlowAt j x ∧ 2^j ≤ x := by
  obtain ⟨L,t,y,p,b⟩ := e
  obtain ⟨j,r,w⟩ := slow_crossing u (b 0 (Nat.zero_le _)) p.2.1 b
  obtain ⟨l,g⟩ := mem_Ico.mp r
  have v := SlowAt.pull p g w
  refine ⟨j,l,v,?_⟩
  have z := v.1
  rw [pow_succ] at z
  omega

lemma restart_union (u : 150 ≤ h) (N : ℕ) :
    population (SlowRestart h) N ⊆
      (Ico h (N+h)).biUnion fun j => population (SlowAt j) N := by
  intro x r
  obtain ⟨l,p⟩ := mem_filter.mp r
  obtain ⟨j,b,v,w⟩ := restart_slow u p
  have z : j < N := (Nat.lt_two_pow_self.trans_le w).trans_le (mem_Icc.mp l).2
  exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨b,by omega⟩,mem_filter.mpr ⟨l,v⟩⟩

theorem simultaneous_restart :
    ∃ B : ℝ, 0 < B ∧ ∀ h N : ℕ,
      ((population (SlowRestart h) N).card:ℝ)*2^(5*(h/350)) ≤ B*N := by
  obtain ⟨A,t,g⟩ := slow_uniform
  refine ⟨370*A+1024,by positivity,fun h N => ?_⟩
  rcases lt_or_ge h 1050 with f|f
  · have c : (population (SlowRestart h) N).card ≤ N := by
      exact (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Icc];omega)
    have b : (2:ℝ)^(5*(h/350)) ≤ 1024 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 5*(h/350) ≤ 10 by omega)).trans_eq (by norm_num)
    rw [mul_comm _ ((2:ℝ)^_)]
    exact mul_le_mul (b.trans (le_add_of_nonneg_left (by positivity)))
      (Nat.cast_le.mpr c) (by positivity) (by positivity)
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (restart_union (by omega : 150 ≤ h) N)).trans card_biUnion_le)
  rw [Nat.cast_sum] at w
  have p := w.trans (slow_sum t g f (by omega) N)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at p
  linarith only [p,Nat.cast_nonneg (α:=ℝ) N]

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

/-- The restarted clock checks dates 0 through floor(M/2).
The lower test is arrival at or below k^100. -/
def Delayed (k U M x : ℕ) :=
  ∃ t v, DropsBelow (2^U) t x v ∧ ∀ i ≤ M/2, k^100 < T^[i] v

lemma late_enough (l : 300^12 ≤ k) (p : U^4 ≤ k) (q : k < (M+1)^3) :
    150*U ≤ M/2 := by
  have v : (300*U)^12 < (M+1)^12 := by
    calc
      _ = 300^12 * (U^4)^3 := by rw [mul_pow,← pow_mul]
      _ ≤ k * k^3 := Nat.mul_le_mul l (Nat.pow_le_pow_left p _)
      _ = k^4 := (pow_succ' k 3).symm
      _ < ((M+1)^3)^4 := Nat.pow_lt_pow_left q (by decide)
      _ = _ := by rw [← pow_mul]
  have z : 300*U < M+1 := lt_of_not_ge (fun e => v.not_ge (Nat.pow_le_pow_left e _))
  omega

lemma scale_700 (u : 0 < k) : 2^(700*(Nat.log 2 k/7)) ≤ k^100 := by
  rw [show 700*(Nat.log 2 k/7)=7*(Nat.log 2 k/7)*100 by omega,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide)
    (show 7*(Nat.log 2 k/7) ≤ Nat.log 2 k by omega)).trans (Nat.pow_log_le_self _ u.ne')) _

lemma scale_gap (k : ℕ) :
    (k:ℝ)*2^(3*(Nat.log 2 k/7)) ≤ 128*2^(5*((700*(Nat.log 2 k/7))/350)) := by
  let m := Nat.log 2 k/7
  have f : (k:ℝ) ≤ 2^(7+7*m) := by
    exact_mod_cast ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold m;omega)))
  refine (mul_le_mul_of_nonneg_right f (by positivity)).trans_eq ?_
  rw [← pow_add,show 7+7*m+3*(Nat.log 2 k/7)=7+5*(700*(Nat.log 2 k/7)/350)
    by unfold m;omega,pow_add]; norm_num

lemma Delayed.slow (d : Delayed k U M x) (t : 0 < k) (v : 150*U ≤ M/2) :
    SlowRestart (700*(Nat.log 2 k/7)) x := by
  obtain ⟨i,y,p,b⟩ := d
  exact ⟨U,i,y,p,fun j r => (scale_700 t).trans (b j (r.trans v)).le⟩

end CollatzConjecture.Ceiling.UniformPassagePower

namespace CollatzConjecture.Ceiling.UniformPassagePower
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower
open UniformLandingFloor (uniform_cells)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

/-- Any subset of the original octave, in either landing order.
The test always restarts along B = 3n+2 and charges each n, with
no distinctness requirement on the values v where the restarts occur. -/
theorem restart_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 300^12 ≤ k → U^4 ≤ k → k < (M+1)^3 →
      ∀ S : Finset ℕ, S ⊆ Ico (2^k) (2^(k+1)) →
      (∀ n ∈ S, Delayed k U M (3*n+2)) →
      (S.card:ℝ)*k*2^(3*(Nat.log 2 k/7)) ≤ B*2^k := by
  obtain ⟨A,t,g⟩ := simultaneous_restart
  refine ⟨768*A,by positivity,fun k U M l p q S u d => ?_⟩
  let h := 700*(Nat.log 2 k/7)
  have v : S.card ≤ (population (SlowRestart h) (6*2^k)).card := by
    refine card_le_card_of_injOn (fun n => 3*n+2) ?_ ?_
    · intro n r
      have b := (mem_Ico.mp (u r)).2
      rw [pow_succ] at b
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only;omega,by dsimp only;omega⟩,
        (d n r).slow (by omega) (late_enough l p q)⟩
    intro x _ y _ e
    dsimp at e
    omega
  have a := g h (6*2^k)
  push_cast at a
  rw [mul_assoc]
  refine (mul_le_mul (Nat.cast_le.mpr v) (scale_gap k) (by positivity) (by positivity)).trans ?_
  unfold h at a ⊢
  linarith only [a]

def BackBy (k U M n : ℕ) :=
  ∃ t v, DropsBelow (2^U) t (3*n+2) v ∧ ∃ i ≤ M/2, T^[i] v ≤ k^100

def CandidatesBelow (k U : ℕ) (S : Finset ℕ) :=
  S ⊆ Ico (2^k) (2^(k+1)) ∧ ∀ n ∈ S, ∃ t v, DropsBelow (2^U) t (3*n+2) v

theorem restart_discard :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 300^12 ≤ k → U^4 ≤ k → k < (M+1)^3 →
      ∀ S : Finset ℕ, CandidatesBelow k U S →
      (((S \ S.filter (BackBy k U M)).card:ℝ)*k)*2^(3*(Nat.log 2 k/7)) ≤ B*2^k := by
  obtain ⟨B,t,g⟩ := restart_rows
  refine ⟨B,t,fun k U M l p q S c => g k U M l p q _ (sdiff_subset.trans c.1) ?_⟩
  intro n r
  obtain ⟨u,v⟩ := mem_sdiff.mp r
  obtain ⟨i,y,h⟩ := c.2 _ u
  exact ⟨i,y,h,fun j w => lt_of_not_ge fun f =>
    v (mem_filter.mpr ⟨u,i,y,h,j,w,f⟩)⟩

end CollatzConjecture.Ceiling.UniformPassagePower
