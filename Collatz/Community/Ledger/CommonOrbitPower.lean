import Collatz.Community.Ledger.UniformPassagePower
import Collatz.Community.Ledger.LocalVisitTests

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
# A power estimate on the common set, and the sparse two-parent balance

Builds on n-49a6fd3c12, the community first-landing work, Eric
Hou's n-470c81cb72 and the ordinary graph in LocalVisitTests.

* orbit_sparse_power counts distinct points of ANY one ordinary
  path below 2^(400n). along_cover loses just one state per step
  even if the path returns to a cycle.
* common_power: N >= H = 2^(400n), n >= 64. Outside a common
  exceptional set of O(N^2 H^(-1/80)) ordered pairs, both first
  odd landings occur strictly before EVERY common visit for all
  thresholds >= H-1. Thus finite_matrix_power and matrix_power
  bound the error of every query on the full common set.
* commonRows_size: m input paths generate at most 2m distinct
  common sets. At a new input at most one new off-diagonal
  intersection is possible, along with the new diagonal.
* excess_limit and obstruction_zero_iff identify the limit of
  targetExcess K b as K grows. The two terms count infinite
  common paths once and shared stems into other cycles twice.
* adaptive_balance: at most 4H targets, selected using all
  pairs of starts below H, capture this limit to O(H^(-1/80))
  after the usual normalization at 4. The list also works for
  the corresponding empirical obstruction for each N >= H.
* rank_balance bounds the sum of ALL omitted absolute two-parent
  balances. large_balance bounds the number exceeding a threshold.

The list uses actual orbits, with no bound on where two low
starts first meet. The sign of the limit remains open.
-/

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

/-!
## A finite portion of one ordinary orbit loses at most one point per step

Even when the path returns to a cycle, its shortest prefix containing
the prescribed set has no repeated point. No bound on its length is used.
-/

noncomputable def visitDate (x y : ℕ) :=
  if v : ∃ t, collatzStep^[t] x = y then Nat.find v else 0

lemma visitDate_eq (u : reachesTarget y x) : collatzStep^[visitDate x y] x = y := by
  unfold reachesTarget at u
  rw [visitDate,dite_eq_left u]
  exact Nat.find_spec u

lemma visitDate_strict (p : reachesTarget y x) (q : j ≤ visitDate x y)
    (l : i < j) : collatzStep^[i] x ≠ collatzStep^[j] x := by
  intro b
  let d := visitDate x y
  have v : j ≤ d := q
  have a : collatzStep^[d-j+i] x = y := by
    rw [Function.iterate_add_apply,b,← Function.iterate_add_apply,Nat.sub_add_cancel v]
    exact visitDate_eq p
  have e : d ≤ d-j+i := by
    unfold d at a ⊢
    unfold reachesTarget at p
    rw [visitDate,dite_eq_left p] at a ⊢
    exact Nat.find_min' p a
  omega

lemma along_injective (p : reachesTarget y x) (q : i ≤ visitDate x y)
    (r : j ≤ visitDate x y) (e : collatzStep^[i] x = collatzStep^[j] x) : i = j := by
  rcases lt_trichotomy i j with u|u|u
  · exact (visitDate_strict p r u e).elim
  · exact u
  exact (visitDate_strict p q u e.symm).elim

lemma along_loss (p : ∀ y ∈ S, reachesTarget y x) :
    S.card ≤ (S.image collatzStep).card + 1 := by
  rcases S.eq_empty_or_nonempty with u|u
  · simp [u]
  obtain ⟨y,h,v⟩ := exists_max_image S (visitDate x) u
  have a (z : ℕ) (g : z ∈ S.erase y) : visitDate x z + 1 ≤ visitDate x y := by
    obtain ⟨k,b⟩ := mem_erase.mp g
    have d : visitDate x z ≠ visitDate x y := fun w =>
      k ((visitDate_eq (p z b)).symm.trans ((congrArg (fun i => collatzStep^[i] x) w).trans
        (visitDate_eq (p y h))))
    exact lt_of_le_of_ne (v z b) d
  have b : (S.erase y).card ≤ (S.image collatzStep).card := by
    refine card_le_card_of_injOn collatzStep (fun z r => mem_image.mpr
      ⟨z,mem_of_mem_erase r,rfl⟩) ?_
    intro z g w l e
    have vz := visitDate_eq (p z (mem_of_mem_erase g))
    have vw := visitDate_eq (p w (mem_of_mem_erase l))
    have t : visitDate x z + 1 = visitDate x w + 1 := by
      apply along_injective (p y h) (a z g) (a w l)
      rwa [Function.iterate_succ_apply',Function.iterate_succ_apply',vz,vw]
    rw [← vz,← vw,show visitDate x z = visitDate x w by omega]
  rw [card_erase_of_mem h] at b
  omega

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

theorem along_cover (p : ∀ y ∈ S, reachesTarget y x)
    (q : ∀ y ∈ S, ∃ t ≤ L, collatzStep^[t] y ∈ W) :
    S.card ≤ (L+1)*W.card + L := by
  induction L generalizing S with
  | zero =>
    simp only [nonpos_iff_eq_zero,exists_eq_left,Function.iterate_zero_apply] at q
    simpa using card_le_card (show S ⊆ W from fun _ r => q _ r)
  | succ L ih =>
    have t : ∀ y ∈ S \ W, reachesTarget y x :=
      fun y r => p y (mem_sdiff.mp r).1
    have e : ∀ y ∈ (S \ W).image collatzStep, reachesTarget y x := by
      intro y r
      obtain ⟨z,l,rfl⟩ := mem_image.mp r
      exact follows (t _ l) ⟨1,rfl⟩
    have v := ih e (by
      intro y r
      obtain ⟨z,l,rfl⟩ := mem_image.mp r
      obtain ⟨m,u,b⟩ := q z (mem_sdiff.mp l).1
      cases m with
      | zero => exact ((mem_sdiff.mp l).2 b).elim
      | succ m => exact ⟨m,by omega,b⟩)
    have a : S.card ≤ W.card + (S \ W).card := card_le_card (show S ⊆ W ∪ (S \ W) by
      intro y r
      by_cases g : y ∈ W
      · exact mem_union_left _ g
      exact mem_union_right _ (mem_sdiff.mpr ⟨r,g⟩)) |>.trans (card_union_le ..)
    have := along_loss t
    rw [Nat.succ_mul]
    omega

lemma ordinary_short (x t : ℕ) :
    ∃ i ≤ 2*t, collatzStep^[i] x = T^[t] x := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨j,r,h⟩ := shortcut_ordinary x
    obtain ⟨i,u,v⟩ := ih (T x)
    exact ⟨i+j,by omega,by rw [Function.iterate_add_apply,h,v,Function.iterate_succ_apply]⟩

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

def anchors (K L : ℕ) := range (2^K) ∪ slowBand K L

lemma orbit_charge (x L : ℕ) (u : 150 ≤ K) (g : N < 2^L) :
    (Ceiling.traceSet N x).card ≤ (300*L+1)*(anchors K L).card + 300*L := by
  apply along_cover (x:=x) (fun _ r => (mem_filter.mp r).2)
  intro y r
  unfold anchors
  rcases lt_or_ge y (2^K) with b|b
  · exact ⟨0,Nat.zero_le _,mem_union_left _ (mem_range.mpr b)⟩
  have q : y < 2^L := (mem_Icc.mp (mem_filter.mp r).1).2.trans_lt g
  obtain ⟨t,l,z,v⟩ := short_or_slow u b q
  obtain ⟨i,u,e⟩ := ordinary_short y t
  refine ⟨i,by omega,?_⟩
  rw [e]
  rcases v with a|⟨a,p⟩
  · rw [a.1]
    exact mem_union_left _ (mem_range.mpr a.2.1)
  rw [a.1]
  exact mem_union_right _ p

lemma anchor_scale (b : j ≤ L) :
    ((slowSites j).card:ℝ) * 2^(6*(L/150)) ≤ 2^(L+7) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^(6*(j/150)) by positivity)
  rw [mul_right_comm,← pow_add]
  refine (mul_le_mul_of_nonneg_right (slow_card j) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma anchor_total (v : 150 ≤ L) :
    ((anchors 150 L).card:ℝ)*2^(6*(L/150)) ≤ ((L:ℝ)+1)*2^(L+7) := by
  have r := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_union_le (range (2^150)) (slowBand 150 L)).trans
      (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum] at r
  refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
  rw [add_mul,sum_mul,← pow_add,add_mul,one_mul,add_comm]
  refine add_le_add ?_ (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (sum_le_sum (g:=fun _ => (2:ℝ)^(L+7)) fun j b =>
    anchor_scale (mem_Ico.mp b).2.le).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

lemma anchors_loss (x : ℕ) (g : N < 2^h) (v : 150 ≤ h) :
    ((Ceiling.traceSet N x).card:ℝ)*2^(6*(h/150)) ≤
    (300*(h:ℝ)+1)*(h+2)*2^(h+7) := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr (orbit_charge x h le_rfl g)
  push_cast at t
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  have z : (2:ℝ)^(6*(h/150)) ≤ 2^(h+7) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [mul_le_mul_of_nonneg_left (anchor_total v) (show (0:ℝ)≤300*h+1 by positivity),
    mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ 300*h by positivity),
    show (0:ℝ) ≤ 2^(h+7) by positivity]

lemma anchors_factor (v : 64 ≤ n) :
    (400*(n:ℝ)+2)^3 * 300 * 2^13 ≤ 2^(2*n) := by
  induction n, v using Nat.le_induction with
  | base => norm_num
  | succ n v ih =>
    have u : (400*(↑(n+1:ℕ):ℝ)+2) ≤ 3/2*(400*n+2) := by
      push_cast
      linarith only [show (64:ℝ) ≤ n by exact_mod_cast v]
    have w := pow_le_pow_left₀ (by positivity) u 3
    rw [Nat.mul_succ,pow_add]
    linarith only [w,ih,show (0:ℝ) ≤ 2^(2*n) by positivity]

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

/-- The factor 400*n+1 is spare room for the even multiples of an odd landing. -/
theorem orbit_sparse_power (v : 64 ≤ n) (x : ℕ) (g : N < 2^(400*n)) :
    ((400*(n:ℝ)+1)*(Ceiling.traceSet N x).card)*2^(14*n) ≤ 2^(400*n) := by
  let h := 400*n
  let A : ℝ := (Ceiling.traceSet N x).card
  have a : A*2^(6*(h/150)) ≤ (300*(h:ℝ)+1)*(h+2)*2^(h+7) :=
    anchors_loss x g (by unfold h;omega)
  have b : ((h:ℝ)+1)*(300*h+1)*(h+2)*2^13 ≤ 2^(2*n) := by
    refine le_trans ?_ (anchors_factor v)
    have z : ((h:ℝ)+1)*(300*h+1) ≤ (h+2)*(300*(h+2)) := by
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have f := mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ h+2 by positivity)
    have w : (h:ℝ) = 400*n := by simp [h]
    rw [← w]
    linarith only [f]
  have z : (2:ℝ)^(14*n+2*n) ≤ 2^(6*(h/150)+6) :=
    pow_le_pow_right₀ (by norm_num) (by unfold h;omega)
  have e : ((h:ℝ)+1)*A*2^(14*n) ≤ 2^h := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2*n) by positivity)
    rw [mul_assoc,← pow_add]
    refine (mul_le_mul_of_nonneg_left z (by unfold A;positivity)).trans ?_
    rw [pow_add]
    rw [pow_add] at a
    linarith only [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ h+1 by positivity),
      mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 2^h by positivity)]
  simpa only [A,h,Nat.cast_mul,Nat.cast_ofNat] using e

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

lemma low_miss_bound (b : R < 2^h) :
    ((population (MissOr R P) R).card:ℝ) ≤ ((h:ℝ)+1)*(population P R).card := by
  let A (i : ℕ) := (population P R).image (fun a => 2^i*a)
  have f : population (MissOr R P) R ⊆ (range (h+1)).biUnion A := by
    intro x g
    obtain ⟨l,p⟩ := mem_filter.mp g
    obtain ⟨u,v⟩ := mem_Icc.mp l
    obtain ⟨a,i,o,d,q,t⟩ := Ceiling.odd_core u v
    have e : i < h := by
      apply lt_of_not_ge
      intro r
      apply (v.trans_lt b).not_ge
      rw [q]
      exact (Nat.pow_le_pow_right (by decide) r).trans (Nat.le_mul_of_pos_right _ o.pos)
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨o.pos,d⟩,?_⟩,q.symm⟩⟩
    simpa only [MissOr,t] using p
  have g : (population (MissOr R P) R).card ≤ (h+1)*(population P R).card := by
    refine ((card_le_card f).trans card_biUnion_le).trans ?_
    have v (i : ℕ) : (A i).card ≤ (population P R).card := card_image_le
    exact (sum_le_sum (s:=range (h+1)) (fun i _ => v i)).trans_eq (by simp)
  exact_mod_cast g

lemma mark_subset (h : ℕ) (P : ℕ → Prop) : lowerMarks (2^h) P ⊆ population P (2^h-1) := by
  intro x r
  obtain ⟨e,g,v⟩ := mem_filter.mp r
  have t := mem_range.mp e
  have w : 0 < (2:ℕ)^h := by positivity
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,v⟩

lemma miss_rule (h : ℕ) (P : ℕ → Prop) : AboveRule (2^h) (MissOr (2^h-1) P) := by
  intro x u
  have z : 0 < (2:ℕ)^h := by positivity
  exact miss_late (by omega)

lemma split_miss (h N : ℕ) (P : ℕ → Prop) :
    population P N ⊆ population (HalfAbove (2^h) P) N ∪ population P (2^h-1) := by
  intro x r
  obtain ⟨l,v⟩ := mem_filter.mp r
  obtain ⟨u,q⟩ := mem_Icc.mp l
  rcases le_or_gt (2^h) (2*x) with b|b
  · exact mem_union_left _ (mem_filter.mpr ⟨l,b,v⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨u,by omega⟩,v⟩)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

lemma scale_400 (v : 1 ≤ n) : 400*n ≤ longDepth n := by
  induction n, v using Nat.le_induction with
  | base => decide
  | succ n v ih =>
    unfold longDepth at *
    rw [pow_succ]
    omega

lemma priced_miss (x : ℕ) (g : 64 ≤ n) :
    ((population (MissOr (2^(400*n)-1) (fun y => reachesTarget y x))
        (2^(400*n)-1)).card:ℝ)*2^(14*n) ≤ 2^(400*n) := by
  have t : 0 < (2:ℕ)^(400*n) := by positivity
  have b : 2^(400*n)-1 < (2:ℕ)^(400*n) := by omega
  have w := low_miss_bound (P:=fun y => reachesTarget y x) b
  push_cast at w
  exact (mul_le_mul_of_nonneg_right w (by positivity)).trans (orbit_sparse_power g x b)

theorem orbit_landing_power :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ N ≥ 2^(400*n), ∀ x : ℕ,
      ((population (landingFailsOrLiesOnOrbit (2^(400*n)-1) x) N).card:ℝ)*2^(5*n) ≤ B*N := by
  obtain ⟨A,t,g⟩ := half_power
  refine ⟨A+1,by positivity,fun n u N q x => ?_⟩
  let h := 400*n
  let P := MissOr (2^h-1) (fun y => reachesTarget y x)
  have w : ((population P (2^h-1)).card:ℝ)*2^(14*n) ≤ 2^h := priced_miss x u
  have b : FewMarks h n P := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (mark_subset h P))) (by positivity)).trans w
  have v := g h n (by unfold h;omega) (by unfold h;omega) (scale_400 (by omega)) P (miss_rule _ _) b N
  have r : ((population P (2^h-1)).card:ℝ)*2^(5*n) ≤ N := by
    refine le_trans ?_ (w.trans (by exact_mod_cast q))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have f := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (split_miss h N P)).trans (card_union_le ..))
  rw [Nat.cast_add] at f
  change ((population P N).card:ℝ)*2^(5*n) ≤ (A+1)*N
  linarith only [mul_le_mul_of_nonneg_right f (show (0:ℝ) ≤ 2^(5*n) by positivity),v,r]

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

/-- One exceptional set covers all larger thresholds in both coordinates,
including thresholds chosen separately for each pair. -/
theorem common_power :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ N : ℕ, 2^(400*n) ≤ N →
      ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ B/2^(5*n)*(N:ℝ)^2 ∧
        ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E →
          ∀ R ≥ 2^(400*n)-1, ∀ K ≥ 2^(400*n)-1, CutPair R K x y := by
  obtain ⟨A,t,g⟩ := orbit_landing_power
  refine ⟨2*A,by positivity,fun n u N q => ?_⟩
  let R := 2^(400*n)-1
  obtain ⟨E,v,e⟩ := lost_symmetric (landingFailsOrLiesOnOrbit R) N
    (δ:=A/2^(5*n)) (by
      intro x
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact g n u N q x)
  refine ⟨E,v.trans_eq (by ring),fun x hx y hy m a s b r => ?_⟩
  obtain ⟨f,h⟩ := e x hx y hy m
  obtain ⟨i,j,k⟩ := arm_safe h s
  obtain ⟨l,p,z⟩ := arm_safe f r
  exact ⟨i,l,j,p,fun w d c => ⟨k w d c,z d w c.symm⟩⟩

theorem finite_matrix_power :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ N ≥ 2^(400*n),
      ∀ R ≥ 2^(400*n)-1, ∀ Q : Set ℕ → Prop,
      |observation N Q - readMatrix R Q (cell R N)| ≤ B/2^(5*n) := by
  obtain ⟨B,t,g⟩ := common_power
  refine ⟨B,t,fun n u N q R r Q => ?_⟩
  obtain ⟨E,v,e⟩ := g n u N q
  rw [← through_exact]
  exact pair_error (by positivity) v (fun x a y b z => (e x a y b z R r R r).query Q)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

lemma table_event (f : CellLaw w) (R : ℕ) (Q : Set ℕ → Prop) :
    Tendsto (fun N => readMatrix R Q (cell R N)) atTop (𝓝 (readMatrix R Q (w R))) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  filter_upwards [finite_test_limit f R (ε/2) (half_pos u)] with N l
  exact (Real.dist_eq ..).trans_lt ((l Q).trans_lt (half_lt_self u))

/-- Uniform in the predicate, including events chosen using both the cutoff and the law. -/
theorem matrix_power (f : CellLaw w) (g : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ R ≥ 2^(400*n)-1, ∀ Q : Set ℕ → Prop,
      |μ Q - readMatrix R Q (w R)| ≤ B/2^(5*n) := by
  obtain ⟨B,t,h⟩ := finite_matrix_power
  refine ⟨B,t,fun n u R v Q => ?_⟩
  refine le_of_tendsto (((g.at_event Q).sub (table_event f R Q)).abs) ?_
  filter_upwards [eventually_ge_atTop (2^(400*n))] with N q
  exact h n u N q R v Q

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-!
## A linear bound on the number of different common sets

Of two different common sets obtained with the same new first
argument, at least one is already a common set of two old arguments.
-/

lemma rows_three (r : a ∈ Common x z) (v : a ∉ Common x y) :
    Common x y = Common y z := by
  have b : ¬ reachesTarget a y := fun e => v ⟨r.1,e⟩
  ext t
  constructor
  · intro p
    have d := (ordered_hits r.1 p.1).resolve_right (fun g => b (follows p.2 g))
    exact ⟨p.2,follows r.2 d⟩
  intro p
  have d := (ordered_hits r.2 p.2).resolve_right (fun g => b (follows p.1 g))
  exact ⟨follows r.1 d,p.1⟩

noncomputable def commonRows (S : Finset ℕ) :=
  (S ×ˢ S).image fun t => Common t.1 t.2

lemma row_member (p : x ∈ S) (q : y ∈ S) : Common x y ∈ commonRows S :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨p,q⟩,rfl⟩

lemma one_new_row (x : ℕ) (S : Finset ℕ) :
    ((S.image (Common x)) \ commonRows S).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a p b q
  obtain ⟨r,m⟩ := mem_sdiff.mp p
  obtain ⟨s,t⟩ := mem_sdiff.mp q
  obtain ⟨y,u,rfl⟩ := mem_image.mp r
  obtain ⟨z,v,rfl⟩ := mem_image.mp s
  exact Set.Subset.antisymm
    (fun _ f => by
      by_contra g
      exact t ((rows_three f g).symm ▸ row_member v u))
    (fun _ f => by
      by_contra g
      exact m ((rows_three f g).symm ▸ row_member u v))

theorem commonRows_size (S : Finset ℕ) : (commonRows S).card ≤ 2*S.card := by
  induction S using Finset.induction_on with
  | empty => simp [commonRows]
  | @insert x S h ih =>
    let U := S.image (Common x) \ commonRows S
    have e : commonRows (insert x S) ⊆ insert (Common x x) (commonRows S ∪ U) := by
      intro A p
      obtain ⟨⟨y,z⟩,q,rfl⟩ := mem_image.mp p
      obtain ⟨r,s⟩ := mem_product.mp q
      have u (a : ℕ) (g : a ∈ S) : Common x a ∈ commonRows S ∪ U := by
        by_cases f : Common x a ∈ commonRows S
        · exact mem_union_left _ f
        exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image.mpr ⟨a,g,rfl⟩,f⟩)
      dsimp only at r s ⊢
      rcases mem_insert.mp r with rfl|a <;> rcases mem_insert.mp s with rfl|b
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (u _ b)
      · exact mem_insert_of_mem ((show Common z y = Common y z from
          Set.ext fun _ => and_comm) ▸ u _ a)
      exact mem_insert_of_mem (mem_union_left _ (row_member a b))
    refine ((card_le_card e).trans (card_insert_le ..)).trans ?_
    have t : U.card ≤ 1 := one_new_row x S
    have f := card_union_le (commonRows S) U
    rw [card_insert_of_notMem h]
    omega

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

def OutsideRows (R : ℕ) (s : Set ℕ) := s ∉ commonRows (range (R+1))

lemma absent_rows (R : ℕ) (v : ℕ → ℝ) : readMatrix R (OutsideRows R) v = 0 := by
  have t : tests R (OutsideRows R) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p r => ?_
    obtain ⟨a,b⟩ := mem_filter.mp r
    obtain ⟨x,y⟩ := mem_product.mp a
    exact b (row_member x y)
  rw [readMatrix,t,sum_empty]

/-- At most 2(R+1) distinct sets carry all but O(R^(-1/80)) of the
limiting common-set law, with no bound on where two low paths will meet. -/
theorem common_list_power (g : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ R ≥ 2^(400*n)-1,
      (commonRows (range (R+1))).card ≤ 2*(R+1) ∧ μ (OutsideRows R) ≤ B/2^(5*n) := by
  obtain ⟨w,f⟩ := has_cell_law
  obtain ⟨B,t,h⟩ := matrix_power f g
  refine ⟨B,t,fun n u R v => ⟨by simpa using commonRows_size (range (R+1)),?_⟩⟩
  have r := h n u R v (OutsideRows R)
  rw [absent_rows,sub_zero] at r
  exact (le_abs_self _).trans r

theorem finite_list_power :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ N ≥ 2^(400*n), ∀ R ≥ 2^(400*n)-1,
      observation N (OutsideRows R) ≤ B/2^(5*n) := by
  obtain ⟨B,t,h⟩ := finite_matrix_power
  refine ⟨B,t,fun n u N q R v => ?_⟩
  have r := h n u N q R v (OutsideRows R)
  rw [absent_rows,sub_zero] at r
  exact (le_abs_self _).trans r

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma flag_bounds (p : Prop) : 0 ≤ flag p ∧ flag p ≤ 1 := by
  unfold flag
  split <;> norm_num

lemma flag_yes {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
lemma flag_no {p : Prop} (h : ¬p) : flag p = 0 := ite_eq_right h

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
# Signed contributions from the entire common set

All targets use the unrestricted orbit. A fixed finite list is eventually
read exactly in the finite graph for each individual pair.
-/

noncomputable def delta (s : Set ℕ) (z : ℕ) :=
  flag (z ∈ s) - ∑ u ∈ parents (2*z) z, flag (u ∈ s)

lemma common_forward (h : u ∈ Common x y) (t : reachesTarget z u) : z ∈ Common x y :=
  ⟨follows h.1 t,follows h.2 t⟩

lemma common_step : Set.MapsTo collatzStep (Common x y) (Common x y) :=
  fun _ h => common_forward h ⟨1,rfl⟩

lemma first_common (h : (Common x y).Nonempty) :
    ∃ a ∈ Common x y, ∀ z ∈ Common x y, reachesTarget z a := by
  obtain ⟨a,⟨j,rfl⟩,q⟩ := h
  have t : ∃ i : ℕ, reachesTarget (collatzStep^[i] x) y := ⟨j,q⟩
  refine ⟨_,⟨⟨Nat.find t,rfl⟩,Nat.find_spec t⟩,?_⟩
  rintro _ ⟨⟨i,rfl⟩,v⟩
  have l := Nat.find_min' t v
  exact ⟨i-Nat.find t,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel l]⟩

lemma common_finite (m : z ∈ Common x y) (c : Cyclic z) : (Common x y).Finite := by
  obtain ⟨B,h⟩ := (ancestor_bounded m.1).mpr c.bounded
  refine (Set.finite_Iic B).subset fun _ t => ?_
  obtain ⟨i,e⟩ := t.1
  exact e ▸ h i

lemma common_fork_period (p : u ∈ Common x y) (q : v ∈ Common x y)
    (d : u ≠ v) (a : collatzStep u = z) (b : collatzStep v = z) : Cyclic z := by
  obtain ⟨H,t,h⟩ := ((reach_eventually u v).and (reach_eventually v u)).exists
  rcases ordered_hits p.1 q.1 with f|f
  · exact same_successor_cycle (mem_path.mp (t.mpr f)) d a b
  exact same_successor_cycle (mem_path.mp (h.mpr f)) d.symm b a

lemma infinite_injective (t : (Common x y).Infinite) : NoFork (Common x y) := by
  intro u p v q e
  by_contra d
  exact t (common_finite (common_step p) (common_fork_period p q d rfl e.symm))

lemma parent_mem (e : collatzStep u = z) : u ∈ parents (2*z) z := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_,e⟩
  simp only [collatzStep,Nat.even_iff] at e
  split at e <;> omega

noncomputable def feeders (s : Set ℕ) (z : ℕ) :=
  (parents (2*z) z).filter (· ∈ s)

lemma feeder_iff {s : Set ℕ} : u ∈ feeders s z ↔ u ∈ s ∧ collatzStep u = z :=
  ⟨fun h => ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩,
    fun h => mem_filter.mpr ⟨parent_mem h.2,h.1⟩⟩

lemma delta_card (s : Set ℕ) (z : ℕ) : delta s z = flag (z ∈ s) - (feeders s z).card := by
  simp only [delta,feeders,flag,sum_boole]

lemma delta_absent (h : z ∉ Common x y) : delta (Common x y) z = 0 := by
  have u : feeders (Common x y) z = ∅ := by
    refine eq_empty_of_forall_notMem fun a t => ?_
    obtain ⟨p,rfl⟩ := feeder_iff.mp t
    exact h (common_step p)
  rw [delta_card,u,card_empty,Nat.cast_zero,flag_no h,sub_zero]

lemma delta_nonneg_of_inj (h : Set.InjOn collatzStep (feeders (Common x y) z)) :
    0 ≤ delta (Common x y) z := by
  by_cases m : z ∈ Common x y
  case neg => exact (delta_absent m).ge
  have q : (feeders (Common x y) z).card ≤ 1 := card_le_one.mpr fun _ a _ b =>
    h a b ((feeder_iff.mp a).2.trans (feeder_iff.mp b).2.symm)
  rw [delta_card,flag_yes m,sub_nonneg]
  exact_mod_cast q

lemma delta_injective (p : NoFork (Common x y)) (z : ℕ) :
    0 ≤ delta (Common x y) z :=
  delta_nonneg_of_inj fun _ a _ b => p (feeder_iff.mp a).1 (feeder_iff.mp b).1

lemma delta_transient (p : ¬Cyclic z) (x y : ℕ) : 0 ≤ delta (Common x y) z := by
  refine delta_nonneg_of_inj ?_
  intro u a v b _
  obtain ⟨i,r⟩ := feeder_iff.mp a
  obtain ⟨j,s⟩ := feeder_iff.mp b
  exact Classical.byContradiction fun d => p (common_fork_period i j d r s)

lemma delta_nonpos_of_feeder (t : (feeders (Common x y) z).Nonempty) :
    delta (Common x y) z ≤ 0 := by
  have b : (1:ℝ) ≤ (feeders (Common x y) z).card := by
    exact_mod_cast (show 1 ≤ (feeders (Common x y) z).card from card_pos.mpr t)
  rw [delta_card,sub_nonpos]
  exact (flag_bounds _).2.trans b

lemma delta_periodic (p : Cyclic z) (x y : ℕ) : delta (Common x y) z ≤ 0 := by
  by_cases m : z ∈ Common x y
  case neg => exact (delta_absent m).le
  obtain ⟨j,h,e⟩ := p
  cases j with
  | zero => omega
  | succ i =>
    rw [Function.iterate_succ_apply'] at e
    exact delta_nonpos_of_feeder ⟨_,feeder_iff.mpr ⟨common_forward m ⟨i,rfl⟩,e⟩⟩

lemma delta_four (x y : ℕ) : delta (Common x y) 4 = -flag (8 ∈ Common x y) := by
  have r : parents (2*4) 4 = {1,8} := by
    ext a
    simp only [parents,mem_filter,mem_range,mem_insert,mem_singleton,collatzStep,Nat.even_iff]
    split <;> omega
  have g : 4 ∈ Common x y ↔ 1 ∈ Common x y :=
    ⟨fun h => common_forward h ⟨2,by decide⟩,fun h => common_forward h ⟨1,by decide⟩⟩
  rw [delta,r,sum_insert (by decide : 1 ∉ ({8} : Finset ℕ)),sum_singleton,g]
  ring

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

lemma read_mark (x y z : ℕ) :
    ∀ᶠ H : ℕ in atTop, mark (core H x y) z = flag (z ∈ Common x y) := by
  filter_upwards [reach_eventually x z,reach_eventually y z] with H a b
  exact congrArg flag (propext (mem_inter.trans (a.and b)))

lemma read_delta (x y z : ℕ) :
    ∀ᶠ H : ℕ in atTop, net H x y z = delta (Common x y) z := by
  have r : ∀ᶠ H : ℕ in atTop, ∀ u ∈ parents (2*z) z,
      mark (core H x y) u = flag (u ∈ Common x y) :=
    (eventually_all_finset _).mpr fun u _ => read_mark x y u
  filter_upwards [r,read_mark x y z,eventually_ge_atTop (2*z)] with H h m l
  rw [net,← parent_marks (core_limit H x y),parents_full l,m,sum_congr rfl h,delta]

lemma delta_cut (x y : ℕ) (S : Finset ℕ) :
    -1 ≤ ∑ z ∈ S, delta (Common x y) z ∧ ∑ z ∈ S, delta (Common x y) z ≤ 1 := by
  have a : ∀ᶠ H : ℕ in atTop, ∀ z ∈ S, net H x y z = delta (Common x y) z :=
    (eventually_all_finset _).mpr fun z _ => read_delta x y z
  obtain ⟨H,h,l⟩ := (a.and (eventually_ge_atTop (S.sup id))).exists
  have s : S ⊆ range (H+1) :=
    fun z hz => mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hz).trans l))
  rw [← sum_congr rfl h]
  exact net_bound x y s

lemma finite_no_head (h : (Common x y).Finite) (p : NoFork (Common x y)) (z : ℕ) :
    delta (Common x y) z = 0 := by
  by_cases m : z ∈ Common x y
  case neg => exact delta_absent m
  have t := ((h.injOn_iff_bijOn_of_mapsTo common_step).mp p).surjOn
  obtain ⟨u,i,e⟩ := t m
  exact le_antisymm (delta_nonpos_of_feeder ⟨u,feeder_iff.mpr ⟨i,e⟩⟩)
    (delta_injective p z)

lemma fork_gives_loss (p : ¬NoFork (Common x y)) :
    ∃ z, delta (Common x y) z ≤ -1 := by
  unfold NoFork Set.InjOn at p
  push Not at p
  obtain ⟨u,a,v,b,e,d⟩ := p
  have h : 1 < (feeders (Common x y) (collatzStep u)).card :=
    one_lt_card.mpr ⟨u,feeder_iff.mpr ⟨a,rfl⟩,v,feeder_iff.mpr ⟨b,e.symm⟩,d⟩
  have t : (2:ℝ) ≤ (feeders (Common x y) (collatzStep u)).card := by
    exact_mod_cast (show 2 ≤ _ from h)
  refine ⟨collatzStep u,?_⟩
  rw [delta_card,flag_yes (common_step a)]
  linarith

lemma head_exists (r : (Common x y).Infinite ∨ ¬NoFork (Common x y)) :
    ∃ a, delta (Common x y) a = 1 := by
  have q : (Common x y).Nonempty := by
    rcases r with i|i
    · exact i.nonempty
    by_contra v
    exact i (fun _ m => (v ⟨_,m⟩).elim)
  obtain ⟨a,m,f⟩ := first_common q
  have n : ¬ Cyclic a := by
    intro g
    rcases r with i|i
    · exact i (common_finite m g)
    exact i fun _ t _ s => (g.forward (f _ t)).injective (g.forward (f _ s))
  have e : feeders (Common x y) a = ∅ := by
    refine eq_empty_of_forall_notMem fun u h => ?_
    obtain ⟨i,v⟩ := feeder_iff.mp h
    obtain ⟨j,rfl⟩ := f u i
    exact n ⟨j+1,Nat.succ_pos _,by rwa [Function.iterate_succ_apply']⟩
  exact ⟨a,by rw [delta_card,e,flag_yes m,card_empty,Nat.cast_zero,sub_zero]⟩

noncomputable def gain (K : ℕ) (s : Set ℕ) :=
  ∑ z ∈ (range (K+1)).filter (fun z => 0 < delta s z), delta s z

noncomputable def loss (K : ℕ) (s : Set ℕ) :=
  -(∑ z ∈ (range (K+1)).filter (fun z => delta s z < 0), delta s z)

lemma gain_bounds (K x y : ℕ) : 0 ≤ gain K (Common x y) ∧ gain K (Common x y) ≤ 1 :=
  ⟨sum_nonneg (fun _ t => (mem_filter.mp t).2.le),(delta_cut ..).2⟩

lemma loss_bounds (K x y : ℕ) : 0 ≤ loss K (Common x y) ∧ loss K (Common x y) ≤ 1 :=
  ⟨neg_nonneg.mpr (sum_nonpos (fun _ t => (mem_filter.mp t).2.le)),neg_le.mpr (delta_cut ..).1⟩

lemma gain_eventual (p : (Common x y).Infinite ∨ ¬NoFork (Common x y)) :
    ∀ᶠ K in atTop, gain K (Common x y) = 1 := by
  obtain ⟨z,e⟩ := head_exists p
  filter_upwards [eventually_ge_atTop z] with K l
  refine le_antisymm (gain_bounds K x y).2 ?_
  exact e.ge.trans (single_le_sum (f:=delta (Common x y))
    (fun _ h => (mem_filter.mp h).2.le) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le l),by rw [e];norm_num⟩))

lemma loss_eventual (p : ¬NoFork (Common x y)) :
    ∀ᶠ K in atTop, loss K (Common x y) = 1 := by
  obtain ⟨z,e⟩ := fork_gives_loss p
  filter_upwards [eventually_ge_atTop z] with K l
  refine le_antisymm (loss_bounds K x y).2 ?_
  rw [loss,← sum_neg_distrib]
  exact (le_neg.mpr e).trans (single_le_sum (f:=fun a => -delta (Common x y) a)
    (fun _ h => neg_nonneg.mpr (mem_filter.mp h).2.le) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le l),by linarith⟩))

lemma loss_zero (p : NoFork (Common x y)) (K : ℕ) : loss K (Common x y) = 0 := by
  rw [loss,neg_eq_zero]
  exact sum_eq_zero fun z h =>
    le_antisymm (mem_filter.mp h).2.le (delta_injective p z)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-- Count a shared escaping tail once. Count a shared transient tail
into a cycle twice, once on entry into the common path and once for
the extra common parent on the cycle. -/
noncomputable def points (s : Set ℕ) :=
  flag s.Infinite + 2 * flag (¬NoFork s)

noncomputable def headSum (K : ℕ) (s : Set ℕ) := ∑ z ∈ range (K+1), |delta s z|

lemma headSum_eq (K : ℕ) (s : Set ℕ) : headSum K s = gain K s + loss K s := by
  rw [headSum,gain,loss,sum_filter,sum_filter,← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases lt_trichotomy (delta s z) 0 with l|l|l
  · rw [abs_of_neg l,ite_eq_right (not_lt.mpr l.le),ite_eq_left l,zero_add]
  · simp [l]
  rw [abs_of_pos l,ite_eq_left l,ite_eq_right (not_lt.mpr l.le),neg_zero,add_zero]

lemma points_upper (x y : ℕ) : points (Common x y) ≤ 2 := by
  by_cases q : NoFork (Common x y)
  · rw [points,flag_no (not_not.mpr q)]
    linarith [(flag_bounds (Common x y).Infinite).2]
  rw [points,flag_no (mt infinite_injective q),flag_yes q]
  norm_num

lemma finite_empty_score (f : (Common x y).Finite) (p : NoFork (Common x y)) (K : ℕ) :
    headSum K (Common x y) = 0 := by
  simp [headSum,finite_no_head f p]

lemma score_bound (K x y : ℕ) : headSum K (Common x y) ≤ points (Common x y) := by
  by_cases q : NoFork (Common x y)
  · by_cases t : (Common x y).Infinite
    · rw [headSum_eq,loss_zero q,points,flag_yes t,flag_no (not_not.mpr q)]
      simpa using (gain_bounds K x y).2
    rw [finite_empty_score (Set.not_infinite.mp t) q,points,flag_no t,flag_no (not_not.mpr q)]
    norm_num
  rw [headSum_eq,points,flag_no (mt infinite_injective q),flag_yes q]
  linarith [(gain_bounds K x y).2,(loss_bounds K x y).2]

theorem score_eventual (x y : ℕ) :
    ∀ᶠ K in atTop, headSum K (Common x y) = points (Common x y) := by
  by_cases q : NoFork (Common x y)
  · by_cases t : (Common x y).Infinite
    · filter_upwards [gain_eventual (Or.inl t)] with K k
      rw [headSum_eq,k,loss_zero q,points,flag_yes t,flag_no (not_not.mpr q)]
      norm_num
    filter_upwards with K
    rw [finite_empty_score (Set.not_infinite.mp t) q,points,flag_no t,flag_no (not_not.mpr q)]
    norm_num
  filter_upwards [gain_eventual (Or.inr q),loss_eventual q] with K k f
  rw [headSum_eq,k,f,points,flag_no (mt infinite_injective q),flag_yes q]
  norm_num

def OtherFork (s : Set ℕ) := ¬NoFork s ∧ 8 ∉ s

lemma eight_forces_fork (p : 8 ∈ Common x y) : ¬NoFork (Common x y) := by
  intro g
  have v := delta_injective g 4
  rw [delta_four,flag_yes p] at v
  norm_num at v

lemma score_split (x y : ℕ) :
    points (Common x y) = flag (Common x y).Infinite +
      2 * (flag (OtherFork (Common x y)) + flag (8 ∈ Common x y)) := by
  by_cases p : 8 ∈ Common x y
  · have t : ¬OtherFork (Common x y) := fun q => q.2 p
    rw [points,flag_yes (eight_forces_fork p),flag_no t,flag_yes p,zero_add]
  simp [points,OtherFork,p,flag]

lemma short_list (K x y : ℕ) :
    points (Common x y) - headSum K (Common x y) ≤
      2 * flag (headSum K (Common x y) ≠ points (Common x y)) := by
  by_cases h : headSum K (Common x y) = points (Common x y)
  · rw [h,sub_self,flag_no (not_not.mpr rfl),mul_zero]
  rw [flag_yes h,mul_one]
  exact (sub_le_self _ (sum_nonneg (fun _ _ => abs_nonneg _))).trans (points_upper ..)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

noncomputable def mean (N : ℕ) (f : Set ℕ → ℝ) :=
  (∑ t ∈ square N, f (Common t.1 t.2))/(N:ℝ)^2

lemma mean_add (N : ℕ) (f g : Set ℕ → ℝ) :
    mean N (fun s => f s + g s) = mean N f + mean N g := by
  simp only [mean,sum_add_distrib,add_div]

lemma mean_sub (N : ℕ) (f g : Set ℕ → ℝ) :
    mean N (fun s => f s - g s) = mean N f - mean N g := by
  simp only [mean,sum_sub_distrib,sub_div]

lemma mean_scale (N : ℕ) (k : ℝ) (f : Set ℕ → ℝ) :
    mean N (fun s => k * f s) = k * mean N f := by
  simp only [mean,← mul_sum,mul_div_assoc]

lemma mean_sum (N : ℕ) (S : Finset ℕ) (f : ℕ → Set ℕ → ℝ) :
    mean N (fun s => ∑ z ∈ S, f z s) = ∑ z ∈ S, mean N (f z) := by
  unfold mean
  rw [sum_comm, sum_div]

lemma mean_mono {f g : Set ℕ → ℝ} (h : ∀ x y, f (Common x y) ≤ g (Common x y)) (N : ℕ) :
    mean N f ≤ mean N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun t _ => h t.1 t.2) (sq_nonneg _)

lemma mean_event (N : ℕ) (Q : Set ℕ → Prop) :
    mean N (fun s => flag (Q s)) = observation N Q := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [mean,observation,pair_sum,square,sum_product,sum_product,d]
  simp only [sum_Ico_eq_sum_range,Nat.add_sub_cancel,add_comm 1]
  rfl

lemma event_limit (h : CommonLaw μ) (Q : Set ℕ → Prop) :
    Tendsto (fun N => mean N (fun s => flag (Q s))) atTop (𝓝 (μ Q)) :=
  (h.at_event Q).congr fun N => (mean_event N Q).symm

lemma mean_visit (N z : ℕ) : mean N (fun s => flag (z ∈ s)) = densitiesAt N z ^ 2 := by
  rw [mean_event N (fun s => z ∈ s)]
  change pairFraction (fun x y => reachesTarget z x ∧ reachesTarget z y) N = _
  rw [pairFraction_rect,← sq]
  rfl

lemma mean_delta (N z : ℕ) :
    mean N (fun s => delta s z) = targetBalance (densitiesAt N) z := by
  unfold delta
  rw [mean_sub,mean_visit,mean_sum N _ (fun u s => flag (u ∈ s))]
  simp only [mean_visit,targetBalance]

lemma mean_absolute (N z : ℕ) :
    mean N (fun s => |delta s z|) = |targetBalance (densitiesAt N) z| := by
  rw [← mean_delta,mean,mean,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  by_cases p : Cyclic z
  · rw [sum_congr rfl (fun t _ => abs_of_nonpos (delta_periodic p t.1 t.2)),
      sum_neg_distrib,abs_of_nonpos (sum_nonpos (fun _ _ => delta_periodic p ..))]
  rw [sum_congr rfl (fun t _ => abs_of_nonneg (delta_transient p t.1 t.2)),
    abs_of_nonneg (sum_nonneg (fun _ _ => delta_transient p ..))]

lemma mean_full_head (N K : ℕ) :
    mean N (headSum K) = ∑ z ∈ range (K+1), |targetBalance (densitiesAt N) z| := by
  unfold headSum
  rw [mean_sum N _ (fun z s => |delta s z|)]
  exact sum_congr rfl fun z _ => mean_absolute N z

lemma reference (N : ℕ) : targetBalance (densitiesAt N) 4 = -(densitiesAt N 8 ^ 2) := by
  rw [← mean_delta,← mean_visit]
  unfold mean
  simp only [delta_four,sum_neg_distrib,neg_div]

lemma mean_head (k : 4 ≤ K) (N : ℕ) :
    mean N (headSum K) = targetExcess K (densitiesAt N) + 2 * densitiesAt N 8 ^ 2 := by
  have m : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  rw [mean_full_head,← add_sum_erase _ _ m,reference,abs_neg,abs_of_nonneg (sq_nonneg _),
    targetExcess]
  ring

lemma mean_total (N : ℕ) : mean N points =
    mean N (fun s => flag s.Infinite) +
      2 * (mean N (fun s => flag (OtherFork s)) + densitiesAt N 8 ^ 2) := by
  rw [← mean_visit,← mean_add,← mean_scale,← mean_add]
  exact congrArg (fun r : ℝ => r / (N:ℝ)^2) (sum_congr rfl fun t _ => score_split t.1 t.2)

noncomputable def obstruction (μ : (Set ℕ → Prop) → ℝ) : ℝ :=
  μ Set.Infinite + 2 * μ OtherFork

noncomputable def difference (K : ℕ) (s : Set ℕ) := points s - headSum K s

lemma difference_limit (p : DensityList b) (h : CommonLaw μ) (k : 4 ≤ K) :
    Tendsto (fun N => mean N (difference K)) atTop (𝓝 (obstruction μ - targetExcess K b)) := by
  refine (((event_limit h Set.Infinite).add
    ((event_limit h OtherFork).const_mul 2)).sub (target_limit p K)).congr ?_
  intro N
  unfold difference
  rw [mean_sub,mean_head k,mean_total]
  ring

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

def NotRead (K : ℕ) (s : Set ℕ) := headSum K s ≠ points s

lemma gaps_small (h : CommonLaw μ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ K in atTop, μ (NotRead K) ≤ ε := by
  obtain ⟨N,l⟩ := h ε he
  have a : ∀ᶠ K in atTop, ∀ t ∈ square N,
      headSum K (Common t.1 t.2) = points (Common t.1 t.2) :=
    (eventually_all_finset _).mpr fun t _ => score_eventual t.1 t.2
  filter_upwards [a] with K k
  have m : observation N (NotRead K) = 0 := by
    have s : ∑ t ∈ square N, flag (NotRead K (Common t.1 t.2)) = 0 := by
      refine sum_eq_zero fun t ht => flag_no ?_
      intro d
      change headSum K (Common t.1 t.2) ≠ points (Common t.1 t.2) at d
      exact d (k t ht)
    rw [← mean_event,mean,s,zero_div]
  have t := l N le_rfl (NotRead K)
  rw [m,zero_sub,abs_neg] at t
  exact (le_abs_self _).trans t

lemma head_le_obstruction (p : DensityList b) (h : CommonLaw μ) (k : 4 ≤ K) :
    targetExcess K b ≤ obstruction μ := by
  apply sub_nonneg.mp
  refine ge_of_tendsto (difference_limit p h k) ?_
  filter_upwards with N
  exact div_nonneg (sum_nonneg fun _ _ => sub_nonneg.mpr (score_bound ..)) (sq_nonneg _)

lemma gap_bound (p : DensityList b) (h : CommonLaw μ) (k : 4 ≤ K) :
    obstruction μ - targetExcess K b ≤ 2 * μ (NotRead K) := by
  refine le_of_tendsto_of_tendsto (difference_limit p h k) ((event_limit h (NotRead K)).const_mul 2) ?_
  filter_upwards with N
  rw [← mean_scale]
  exact mean_mono (fun _ _ => short_list ..) N

/-- Count actual common tails. The uniform event law permits the order
of the sample limit and the list limit used here. -/
theorem excess_limit (p : DensityList b) (h : CommonLaw μ) :
    Tendsto (fun K => targetExcess K b) atTop (𝓝 (obstruction μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop 4,gaps_small h (ε/3) (by positivity)] with K k r
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (head_le_obstruction p h k))]
  linarith [gap_bound p h k]

lemma event_nonneg (h : CommonLaw μ) (Q : Set ℕ → Prop) : 0 ≤ μ Q := by
  refine ge_of_tendsto (event_limit h Q) ?_
  filter_upwards with N
  exact div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (sq_nonneg _)

lemma obstruction_nonneg (h : CommonLaw μ) : 0 ≤ obstruction μ :=
  add_nonneg (event_nonneg h _) (mul_nonneg (by norm_num) (event_nonneg h _))

lemma excess_mono_list (b : ℕ → ℝ) : Monotone fun K => targetExcess K b := by
  intro i j l
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg
    (erase_subset_erase 4 (range_mono (Nat.succ_le_succ l))) (fun _ _ _ => abs_nonneg _)) le_rfl

theorem obstruction_zero_iff (h : CommonLaw μ) :
    obstruction μ = 0 ↔ ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨b,p⟩ := density_list
  rw [← target_test p]
  constructor
  · intro l K
    have q := head_le_obstruction p h (le_max_left 4 K)
    rw [l] at q
    exact sub_nonpos.mp ((excess_mono_list b (le_max_right 4 K)).trans q)
  intro u
  exact le_antisymm (le_of_tendsto (excess_limit p h)
    (Eventually.of_forall fun K => sub_nonpos.mpr (u K))) (obstruction_nonneg h)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

lemma delta_large (u : delta A z ≠ 0) : 1 ≤ |delta A z| := by
  rw [delta_card] at u ⊢
  let k := (feeders A z).card
  change flag (z ∈ A) - (k:ℝ) ≠ 0 at u
  change 1 ≤ |flag (z ∈ A) - (k:ℝ)|
  by_cases t : z ∈ A
  · rw [flag_yes t] at u ⊢
    have e : k ≠ 1 := fun q => u (by rw [q,Nat.cast_one,sub_self])
    rcases Nat.eq_zero_or_pos k with q|q
    · simp [q]
    have w : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    exact le_trans (by linarith : 1 ≤ -(1-(k:ℝ))) (neg_le_abs _)
  rw [flag_no t] at u ⊢
  have e : k ≠ 0 := fun q => u (by simp [q])
  rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
  exact_mod_cast (show 1 ≤ k by omega)

lemma sparse_charges (x y : ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ 2 ∧ ∀ z, delta (Common x y) z ≠ 0 → z ∈ Z := by
  obtain ⟨K,r⟩ := (score_eventual x y).exists
  let s := Common x y
  let Z := (range (K+1)).filter fun z => delta s z ≠ 0
  refine ⟨Z,?_,fun z e => ?_⟩
  · have a : (Z.card:ℝ) ≤ 2 := by
      calc
        _ = ∑ _z ∈ Z, (1:ℝ) := by simp
        _ ≤ ∑ z ∈ Z, |delta s z| := sum_le_sum fun z p => delta_large (mem_filter.mp p).2
        _ ≤ headSum K s := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => abs_nonneg _
        _ ≤ 2 := (score_bound ..).trans (points_upper ..)
    exact_mod_cast a
  refine mem_filter.mpr ⟨?_,e⟩
  by_contra v
  have d := mem_range.not.mp v
  have f : insert z (range (K+1)) ⊆ range (z+1) :=
    insert_subset (mem_range.mpr (by omega)) (range_mono (by omega))
  have g : (∑ u ∈ insert z (range (K+1)), |delta s u|) ≤ headSum z s :=
    sum_le_sum_of_subset_of_nonneg f fun _ _ _ => abs_nonneg _
  rw [sum_insert v] at g
  have q : |delta s z| + headSum K s ≤ points s := g.trans (score_bound ..)
  exact (not_le_of_gt (abs_pos.mpr e)) (by
    change headSum K s = points s at r
    change |delta s z| ≤ 0
    linarith only [q,r])

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

def CoversCharges (R : ℕ) (Z : Finset ℕ) :=
  ∀ s ∈ commonRows (range (R+1)), ∀ z, delta s z ≠ 0 → z ∈ Z

theorem select_charges (R : ℕ) :
    ∃ Z : Finset ℕ, Z.card ≤ 4*(R+1) ∧ CoversCharges R Z := by
  let G := commonRows (range (R+1))
  have a : ∀ s ∈ G, ∃ Z : Finset ℕ, Z.card ≤ 2 ∧ ∀ z, delta s z ≠ 0 → z ∈ Z := by
    intro s u
    obtain ⟨p,_,rfl⟩ := mem_image.mp u
    exact sparse_charges p.1 p.2
  choose! Z c d using a
  refine ⟨G.biUnion Z,?_,fun s g z t => mem_biUnion.mpr ⟨s,g,d s g z t⟩⟩
  refine (card_biUnion_le.trans (sum_le_sum c)).trans ?_
  have h : G.card ≤ 2*(R+1) := by simpa [G] using commonRows_size (range (R+1))
  rw [sum_const,smul_eq_mul]
  omega

noncomputable def selectedSum (S : Finset ℕ) (s : Set ℕ) :=
  ∑ z ∈ S, |delta s z|

lemma selected_le (S : Finset ℕ) (x y : ℕ) :
    selectedSum S (Common x y) ≤ points (Common x y) := by
  obtain ⟨n,u⟩ := exists_nat_subset_range S
  exact (sum_le_sum_of_subset_of_nonneg (u.trans (range_mono (Nat.le_succ n)))
    (fun _ _ _ => abs_nonneg _)).trans (score_bound n x y)

lemma price_selected (v : CoversCharges R S) (p : ¬ OutsideRows R (Common x y)) :
    selectedSum S (Common x y) = points (Common x y) := by
  refine le_antisymm (selected_le ..) ?_
  obtain ⟨K,u⟩ := (score_eventual x y).exists
  rw [← u]
  unfold headSum selectedSum
  rw [← sum_filter_of_ne (p:=fun z => z ∈ S) (by
    intro z _ b
    exact v _ (not_not.mp p) z (fun w => b (by rw [w,abs_zero])))]
  exact sum_le_sum_of_subset_of_nonneg (fun _ e => (mem_filter.mp e).2)
    (fun _ _ _ => abs_nonneg _)

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

noncomputable def selectedExcess (S : Finset ℕ) (b : ℕ → ℝ) :=
  ∑ z ∈ S, |targetBalance b z| - 2*b 8^2

lemma summary_selected (S : Finset ℕ) (N : ℕ) :
    mean N (fun s => points s - selectedSum S s) =
      observation N Set.Infinite + 2*observation N OtherFork - selectedExcess S (densitiesAt N) := by
  unfold selectedSum selectedExcess
  rw [mean_sub,mean_total,mean_sum N _ (fun z s => |delta s z|),
    mean_event,mean_event,sum_congr rfl (fun z _ => mean_absolute N z)]
  ring

lemma selected_bound (v : CoversCharges R S) (N : ℕ) :
    0 ≤ mean N (fun s => points s - selectedSum S s) ∧
    mean N (fun s => points s - selectedSum S s) ≤ 2*observation N (OutsideRows R) := by
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sub_nonneg.mpr (selected_le ..)) (sq_nonneg _)
  rw [← mean_event,← mean_scale]
  apply mean_mono
  intro x y
  by_cases a : OutsideRows R (Common x y)
  · rw [flag_yes a,mul_one]
    exact (sub_le_self _ (sum_nonneg fun _ _ => abs_nonneg _)).trans (points_upper ..)
  rw [flag_no a,mul_zero,price_selected v a,sub_self]

lemma selected_limit (p : DensityList b) (h : CommonLaw μ) (S : Finset ℕ) :
    Tendsto (fun N => mean N (fun s => points s - selectedSum S s)) atTop
      (𝓝 (obstruction μ - selectedExcess S b)) := by
  have t : Tendsto (fun N => selectedExcess S (densitiesAt N)) atTop (𝓝 (selectedExcess S b)) :=
    (tendsto_finsetSum (f:=fun z N => |targetBalance (densitiesAt N) z|)
      S (fun z _ => (balance_limit p z).abs)).sub (((p 8).pow 2).const_mul 2)
  exact (((h.at_event Set.Infinite).add ((h.at_event OtherFork).const_mul 2)).sub t).congr
    fun N => (summary_selected S N).symm

lemma selected_interval (p : DensityList b) (h : CommonLaw μ) (v : CoversCharges R S) :
    0 ≤ obstruction μ - selectedExcess S b ∧
      obstruction μ - selectedExcess S b ≤ 2*μ (OutsideRows R) := by
  have t := selected_limit p h S
  exact ⟨ge_of_tendsto' t fun N => (selected_bound v N).1,
    le_of_tendsto_of_tendsto' t ((h.at_event _).const_mul _) fun N => (selected_bound v N).2⟩

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

/-- The selected list uses x,y≤R, with no bound on where their paths meet.
The inequality holds for the limiting obstruction and for the exact empirical
test at each large enough N, using the very same list of targets. -/
theorem adaptive_balance (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ R ≥ 2^(400*n)-1,
      ∃ S : Finset ℕ, S.card ≤ 4*(R+1) ∧ CoversCharges R S ∧
        0 ≤ obstruction μ - selectedExcess S b ∧
        obstruction μ - selectedExcess S b ≤ B/2^(5*n) ∧
        ∀ N ≥ 2^(400*n),
          0 ≤ observation N Set.Infinite + 2*observation N OtherFork -
            selectedExcess S (densitiesAt N) ∧
          observation N Set.Infinite + 2*observation N OtherFork -
            selectedExcess S (densitiesAt N) ≤ B/2^(5*n) := by
  obtain ⟨A,t,g⟩ := common_list_power h
  obtain ⟨B,u,f⟩ := finite_list_power
  refine ⟨2*(A+B),by positivity,fun n l R v => ?_⟩
  obtain ⟨S,m,c⟩ := select_charges R
  obtain ⟨r,z⟩ := selected_interval p h c
  refine ⟨S,m,c,r,z.trans ?_,fun N q => ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((g _ l R v).2.trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right u.le) (by positivity))) (by norm_num)
  rw [← summary_selected, mul_div_assoc]
  obtain ⟨s,w⟩ := selected_bound c N
  exact ⟨s,w.trans (mul_le_mul_of_nonneg_left ((f _ l N q R v).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left t.le) (by positivity))) (by norm_num))⟩

end CollatzConjecture.Ceiling.CommonOrbitPower

namespace CollatzConjecture.Ceiling.CommonOrbitPower
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier ComponentContrast PassageCount HighComponentPower UniformPassagePower
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {W : Finset ℕ}

variable {F : Finset (Set ℕ)} {A D₁ : Set ℕ} {w : ℕ → ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

open Fork Frontier
variable {b : ℕ → ℝ}

lemma omitted_charge (p : DensityList b) (h : CommonLaw μ) (v : CoversCharges R S)
    (J : Finset ℕ) :
    (∑ z ∈ J \ S, |targetBalance b z|) ≤ obstruction μ - selectedExcess S b := by
  have g : CoversCharges R (S ∪ (J \ S)) := fun s a z d => mem_union_left _ (v _ a z d)
  have f := (selected_interval p h g).1
  have e : Disjoint S (J \ S) := disjoint_left.mpr fun _ a w => (mem_sdiff.mp w).2 a
  unfold selectedExcess at *
  rw [sum_union e] at f
  linarith only [f]

/-- An l1 estimate, hence uniform over all further target lists.
The bound counts retained targets, with no numerical bound on their height. -/
theorem rank_balance (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n →
      ∃ S : Finset ℕ, S.card ≤ 4*2^(400*n) ∧
        ∀ J : Finset ℕ, (∑ z ∈ J \ S, |targetBalance b z|) ≤ B/2^(5*n) := by
  obtain ⟨B,t,g⟩ := adaptive_balance p h
  refine ⟨B,t,fun n u => ?_⟩
  obtain ⟨S,m,c,_,v,_⟩ := g n u _ le_rfl
  have z : 0 < (2:ℕ)^(400*n) := by positivity
  rw [Nat.sub_add_cancel z] at m
  exact ⟨S,m,fun J => (omitted_charge p h c J).trans v⟩

/-- At most O(2^(400*n)) individual charges can exceed B*2^(-405*n). -/
theorem large_balance (p : DensityList b) (h : CommonLaw μ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 64 ≤ n → ∀ J : Finset ℕ,
      (∀ z ∈ J, B/2^(405*n) ≤ |targetBalance b z|) → J.card ≤ 5*2^(400*n) := by
  obtain ⟨B,t,g⟩ := rank_balance p h
  refine ⟨B,t,fun n u J l => ?_⟩
  obtain ⟨S,m,v⟩ := g n u
  have c : ∑ _z ∈ J \ S, B/2^(405*n) ≤ B/2^(5*n) :=
    (sum_le_sum (fun z r => l z (mem_sdiff.mp r).1)).trans (v J)
  rw [sum_const,nsmul_eq_mul] at c
  have a : ((J \ S).card:ℝ) ≤ 2^(400*n) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < B/2^(405*n) by positivity)
    refine c.trans_eq ?_
    rw [show 405*n = 400*n+5*n by omega,pow_add]
    field_simp
  have b : (J \ S).card ≤ 2^(400*n) := by exact_mod_cast a
  have e := le_trans (card_le_card (show J ⊆ S ∪ (J \ S) by
    intro z r
    by_cases q : z ∈ S
    · exact mem_union_left _ q
    exact mem_union_right _ (mem_sdiff.mpr ⟨r,q⟩))) (card_union_le ..)
  omega

end CollatzConjecture.Ceiling.CommonOrbitPower
