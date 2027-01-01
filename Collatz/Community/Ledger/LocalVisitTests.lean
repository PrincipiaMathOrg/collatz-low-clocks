import Collatz.Community.Ledger.TwoParentMatrix

/-
Visit counts on arbitrary regions and a finite list of target densities at a time.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# Where a retained path enters a cycle

Every retained path has an incoming-parent surplus of either zero or one
after restoring its starting vertex. Its location can be recovered by
a local calculation. No period or cycle list is needed.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {H T x y z u v : ℕ}

noncomputable def flag (p : Prop) : ℝ := if p then 1 else 0
noncomputable def mark (A : Finset ℕ) (z : ℕ) : ℝ := flag (z ∈ A)
noncomputable def surplus (H x z : ℕ) : ℝ :=
  (incoming (path H x) z).card + flag (z = x) - mark (path H x) z

theorem path_limit (H x : ℕ) : path H x ⊆ range (H+1) :=
  filter_subset ..

theorem core_limit (H x y : ℕ) : core H x y ⊆ range (H+1) :=
  inter_subset_left.trans (path_limit H x)

theorem marked {A : Finset ℕ} (a : z ∈ A) : mark A z = 1 := by
  simp [mark,flag,a]

theorem unmarked {A : Finset ℕ} (a : z ∉ A) : mark A z = 0 := by
  simp [mark,flag,a]

theorem not_fed (k : z ≤ H) (p : z ∉ path H x) :
    (incoming (path H x) z).card = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem fun u hu => p ?_
  obtain ⟨a,rfl⟩ := mem_filter.mp hu
  have b := mem_path.mp a
  exact mem_path.mpr (b.trans (Inside.step (inside_end b) k))

theorem surplus_out (k : z ≤ H) (p : z ∉ path H x) : surplus H x z = 0 := by
  have h : z ≠ x := fun e => p (mem_path.mpr (e ▸ Inside.refl k))
  simp [surplus,not_fed k p,flag,h,unmarked p]

theorem surplus_nonneg (k : z ≤ H) : 0 ≤ surplus H x z := by
  by_cases a : z ∈ path H x
  case neg => exact (surplus_out k a).ge
  rw [surplus,marked a]
  by_cases e : z = x
  · simp [flag,e]
  have c : 0 < (incoming (path H x) z).card := by
    obtain ⟨j,rfl,h⟩ := mem_path.mp a
    cases j with
    | zero => exact (e rfl).elim
    | succ i =>
      exact card_pos.mpr ⟨collatzStep^[i] x,mem_filter.mpr ⟨mem_path.mpr
        ⟨i,rfl,fun t ht => h t (by omega)⟩,(Function.iterate_succ_apply' ..).symm⟩⟩
  rw [flag,ite_eq_right e,add_zero,sub_nonneg]
  exact_mod_cast c

theorem sum_surplus (a : x ≤ H) :
    (∑ z ∈ range (H+1), surplus H x z) =
      ((feed (path H x) (path H x)).card:ℝ) + 1 - (path H x).card := by
  rw [← sum_subset (path_limit H x) (fun z hz h => surplus_out
    (Nat.le_of_lt_succ (mem_range.mp hz)) h)]
  have l : ∑ z ∈ path H x, mark (path H x) z = ((path H x).card:ℝ) := by
    rw [sum_congr rfl (fun z hz => marked (A:=path H x) hz)]
    simp
  have t : x ∈ path H x := mem_path.mpr (Inside.refl a)
  have f : ∑ z ∈ path H x, flag (z=x) = 1 := by
    rw [sum_eq_single_of_mem x t]
    · simp [flag]
    exact fun y _ hy => by simp [flag,hy]
  simp only [surplus,sum_sub_distrib,sum_add_distrib,← Nat.cast_sum,feed_sum,l,f]

theorem surplus_total (a : x ≤ H) : (∑ z ∈ range (H+1), surplus H x z) ≤ 1 := by
  rw [sum_surplus a]
  have p : ((feed (path H x) (path H x)).card:ℝ) ≤ (path H x).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset ..))
  linarith

theorem surplus_le (a : x ≤ H) (k : z ≤ H) : surplus H x z ≤ mark (path H x) z := by
  by_cases h : z ∈ path H x
  case neg => rw [surplus_out k h,unmarked h]
  rw [marked h]
  exact (single_le_sum (f:=surplus H x) (fun _ hu => surplus_nonneg
    (Nat.le_of_lt_succ (mem_range.mp hu))) (path_limit _ _ h)).trans (surplus_total a)

theorem surplus_open (a : x ≤ H) (p : ¬Stays H x) (k : z ≤ H) : surplus H x z = 0 := by
  have d := feed_open (Join.refl a) p
  simp only [core,inter_self] at d
  refine le_antisymm ((single_le_sum (f:=surplus H x) (fun _ hu => surplus_nonneg
    (Nat.le_of_lt_succ (mem_range.mp hu))) (mem_range.mpr (Nat.lt_succ_of_le k))).trans ?_)
    (surplus_nonneg k)
  rw [sum_surplus a,← d]
  simp

/-- An ordered pair's contribution to the count of distinct entrances. -/
noncomputable def separate (H x y z : ℕ) : ℝ :=
  surplus H x z * (mark (path H y) z - surplus H y z)

theorem separate_out (k : z ≤ H) (h : z ∉ core H x y) : separate H x y z = 0 := by
  by_cases a : z ∈ path H x
  · have b : z ∉ path H y := fun v => h (mem_inter.mpr ⟨a,v⟩)
    simp [separate,unmarked b,surplus_out k b]
  simp [separate,surplus_out k a]

theorem separate_bound (hx : x ≤ H) (hy : y ≤ H) {S : Finset ℕ} (le : S ⊆ range (H+1)) :
    0 ≤ ∑ z ∈ S, separate H x y z ∧
    ∑ z ∈ S, separate H x y z ≤ 1 := by
  have k {z} (hz : z ∈ S) : z ≤ H := Nat.le_of_lt_succ (mem_range.mp (le hz))
  refine ⟨sum_nonneg (fun z hz => mul_nonneg (surplus_nonneg (k hz))
    (sub_nonneg.mpr (surplus_le hy (k hz)))),?_⟩
  refine (sum_le_sum (g:=surplus H x) ?_).trans
    ((sum_le_sum_of_subset_of_nonneg le (fun z hz _ => surplus_nonneg
      (Nat.le_of_lt_succ (mem_range.mp hz)))).trans (surplus_total hx))
  intro z hz
  have v : mark (path H y) z ≤ 1 := by unfold mark flag; split <;> norm_num
  exact mul_le_of_le_one_right (surplus_nonneg (k hz))
    ((sub_le_self _ (surplus_nonneg (k hz))).trans v)

end CollatzConjecture.Ceiling.Frontier

/-!
# Signed crossings of an arbitrary cut

A shared path can enter and leave a set many times. Its net contribution
is always between -1 and 1, including for equal or comparable starts.
This bound is independent of every height.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {H T x y z u v : ℕ}

noncomputable def net (H x y z : ℕ) : ℝ :=
  mark (core H x y) z - (incoming (core H x y) z).card

theorem net_out (k : z ≤ H) (h : z ∉ core H x y) : net H x y z = 0 := by
  have n : (incoming (core H x y) z).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun u hu => h ?_)
    obtain ⟨a,rfl⟩ := mem_filter.mp hu
    exact (mem_filter.mp (mem_feed.mpr ⟨a,k⟩)).2
  simp [net,unmarked h,n]

theorem net_total (H x y : ℕ) : (∑ z ∈ range (H+1), net H x y z) =
    ((core H x y).card:ℝ) - (feed (core H x y) (core H x y)).card := by
  rw [← sum_subset (core_limit H x y) (fun z hz h => net_out
    (Nat.le_of_lt_succ (mem_range.mp hz)) h)]
  have l : ∑ z ∈ core H x y, mark (core H x y) z = ((core H x y).card:ℝ) := by
    rw [sum_congr rfl (fun z hz => marked (A:=core H x y) hz)]
    simp
  simp only [net,sum_sub_distrib,← Nat.cast_sum,feed_sum,l]

theorem core_next (p : u ∈ core H x y) (q : Inside H u v) : v ∈ core H x y :=
  mem_core.mpr ⟨(mem_core.mp p).1.trans q,(mem_core.mp p).2.trans q⟩

theorem from_earlier (p : u ∈ core H x y) (q : Inside H u v) (d : u ≠ v) :
    0 < (incoming (core H x y) v).card := by
  obtain ⟨j,rfl,h⟩ := q
  cases j with
  | zero => exact (d rfl).elim
  | succ i =>
    have t : Inside H u (collatzStep^[i] u) := ⟨i,rfl,fun a ha => h a (by omega)⟩
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨core_next p t,(Function.iterate_succ_apply' ..).symm⟩⟩

theorem net_pos (k : z ≤ H) (h : 0 < net H x y z) :
    z ∈ core H x y ∧ (incoming (core H x y) z).card = 0 := by
  have a : z ∈ core H x y := by
    by_contra v
    exact h.ne' (net_out k v)
  rw [net,marked a,sub_pos] at h
  have t : (incoming (core H x y) z).card < 1 := by exact_mod_cast h
  exact ⟨a,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)⟩

theorem net_pos_unique (k : u ≤ H) (l : v ≤ H) (a : 0 < net H x y u)
    (b : 0 < net H x y v) : u = v := by
  obtain ⟨p,hp⟩ := net_pos k a
  obtain ⟨q,hq⟩ := net_pos l b
  by_contra d
  rcases inside_order (mem_core.mp p).1 (mem_core.mp q).1 with e|e
  · exact (from_earlier p e d).ne' hq
  exact (from_earlier q e (Ne.symm d)).ne' hp

theorem net_upper (x y : ℕ) {S : Finset ℕ} (a : S ⊆ range (H+1)) :
    ∑ z ∈ S, net H x y z ≤ 1 := by
  have k {z} (hz : z ∈ S) : z ≤ H := Nat.le_of_lt_succ (mem_range.mp (a hz))
  by_cases t : ∃ z ∈ S, 0 < net H x y z
  · obtain ⟨z,hz,h⟩ := t
    rw [← add_sum_erase _ _ hz]
    have m : net H x y z = 1 := by
      obtain ⟨r,s⟩ := net_pos (k hz) h
      simp [net,marked r,s]
    rw [m]
    refine add_le_of_nonpos_right (sum_nonpos fun v hv => le_of_not_gt fun g => ?_)
    obtain ⟨d,f⟩ := mem_erase.mp hv
    exact d (net_pos_unique (k f) (k hz) g h)
  push Not at t
  exact (sum_nonpos t).trans zero_le_one

theorem net_bound (x y : ℕ) {S : Finset ℕ} (s : S ⊆ range (H+1)) :
    -1 ≤ ∑ z ∈ S, net H x y z ∧ ∑ z ∈ S, net H x y z ≤ 1 := by
  refine ⟨?_,net_upper _ _ s⟩
  have b := net_upper x y (show range (H+1) \ S ⊆ range (H+1) from sdiff_subset)
  have f : (0:ℝ) ≤ ∑ z ∈ range (H+1), net H x y z := by
    rw [net_total,sub_nonneg]
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  rw [← sum_sdiff s] at f
  linarith

end CollatzConjecture.Ceiling.Frontier

/-!
# Recover the two interior score indicators by summation

On incomparable pairs the full signed current is the indicator of
score one. The surplus against the other path, excluding its own surplus,
is the indicator of score two.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {H T x y z : ℕ}

theorem separate_local (m : ¬reachesTarget x y) (n : ¬reachesTarget y x)
    (h : z ∈ core H x y) :
    separate H x y z + double (core H x y) z + 1 =
      ((incoming (path H x) z).card:ℝ) := by
  obtain ⟨px,py⟩ := mem_inter.mp h
  have a : z ≠ x := fun e => m (by
    obtain ⟨i,r,_⟩ := mem_path.mp py
    exact ⟨i,r.trans e⟩)
  have b : z ≠ y := fun e => n (by
    obtain ⟨i,r,_⟩ := mem_path.mp px
    exact ⟨i,r.trans e⟩)
  have u := incoming_positive m h
  have v := incoming_positive n (show z ∈ core H y x from by rw [core_swap];exact h)
  have l := incoming_le (path H x) z
  have k := incoming_le (path H y) z
  have r := (local_count u v).2
  have s := (local_count v u).2
  rw [inter_comm (path H y) (path H x)] at s
  have t : (incoming (path H x) z).card = 1 ∨ (incoming (path H x) z).card = 2 := by omega
  have w : (incoming (path H y) z).card = 1 ∨ (incoming (path H y) z).card = 2 := by omega
  rw [separate,surplus,surplus,marked px,marked py,flag,flag,ite_eq_right a,ite_eq_right b]
  unfold core
  rcases t with t|t
  · have d : double (path H x ∩ path H y) z = 0 := by omega
    rw [d,t]
    simp
  rcases w with w|w
  · have d : double (path H x ∩ path H y) z = 0 := by omega
    norm_num [t,w,d]
  norm_num [t,w,double,incoming_eq_two t w]

theorem separate_closed (m : ¬reachesTarget x y) (n : ¬reachesTarget y x)
    (g : Join H x y) (b : Stays H x) :
    (∑ z ∈ range (H+1), separate H x y z) + doubles (core H x y) = 1 := by
  rw [← sum_subset (core_limit H x y) (fun z hz h => separate_out
    (Nat.le_of_lt_succ (mem_range.mp hz)) h)]
  have e := sum_congr (rfl : core H x y = core H x y) (fun z hz => separate_local m n hz)
  have t := incoming_arm g m
  rw [feed_closed b] at t
  simp only [sum_add_distrib,← Nat.cast_sum,t,Nat.cast_add,Nat.cast_one,
    sum_const,nsmul_eq_mul,mul_one] at e
  unfold doubles
  linarith

theorem charges_full (hx : x ≤ H) (m : ¬reachesTarget x y) (n : ¬reachesTarget y x) :
    (∑ z ∈ range (H+1), net H x y z) = flag (score H x y = 1) ∧
    (∑ z ∈ range (H+1), separate H x y z) = flag (score H x y = 2) := by
  by_cases g : Join H x y
  case neg =>
    have h : ∀ z, z ∉ core H x y := fun z p => g ⟨z,mem_core.mp p⟩
    rw [sum_eq_zero (fun z hz => net_out (Nat.le_of_lt_succ (mem_range.mp hz)) (h z)),
      sum_eq_zero (fun z hz => separate_out (Nat.le_of_lt_succ (mem_range.mp hz)) (h z))]
    simp [flag,zero_score g]
  rw [net_total]
  by_cases b : Stays H x
  · obtain ⟨q,d⟩ := closed_score g m n b
    have e := separate_closed m n g b
    rw [feed_closed b,sub_self,flag,flag,ite_eq_right (by omega : score H x y ≠ 1)]
    refine ⟨rfl,?_⟩
    rcases (show doubles (core H x y) = 0 ∨ doubles (core H x y) = 1 by omega) with a|a
    · simp [a] at e
      simp [q,a]
      exact e
    simp [a] at e
    simp [q,a]
    linarith
  rw [open_score g m n b,← feed_open g b]
  have t : ∑ z ∈ range (H+1), separate H x y z = 0 :=
    sum_eq_zero fun z hz => by
      rw [separate,surplus_open hx b (Nat.le_of_lt_succ (mem_range.mp hz)),zero_mul]
  simp [flag,t]

end CollatzConjecture.Ceiling.Frontier

/-!
# Why one fixed finite set captures both signed counts

The low visits from common_tails precede all common states. Above a fixed
height the part of a shared path that can still change with the ceiling
has exactly one shared predecessor at each vertex. It contributes zero
to both local expressions.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {H T R x y a b z i j : ℕ}

theorem suffix_inside (k : i ≤ j) (h : ∀ t ≤ j, collatzStep^[t] x ≤ H) :
    Inside H (collatzStep^[i] x) (collatzStep^[j] x) := by
  refine ⟨j-i,by rw [← Function.iterate_add_apply,Nat.sub_add_cancel k],?_⟩
  intro t ht
  rw [← Function.iterate_add_apply]
  exact h _ (by omega)

theorem low_prefix (p : CutPair R R x y) (h : z ∈ core H x y) :
    ∃ a ≤ R, ∃ b ≤ R, Inside H x a ∧ Inside H y b ∧ Inside H a z ∧ Inside H b z := by
  obtain ⟨i,j,f,g,k⟩ := p
  obtain ⟨⟨u,e,r⟩,v,d,s⟩ := mem_core.mp h
  obtain ⟨l,m⟩ := k u v (e.trans d.symm)
  refine ⟨_,(firstOddLanding_some_spec f).1,_,(firstOddLanding_some_spec g).1,
    ⟨i,rfl,fun _ w => r _ (w.trans l.le)⟩,
    ⟨j,rfl,fun _ w => s _ (w.trans m.le)⟩,?_,?_⟩
  · rw [← e]
    exact suffix_inside l.le r
  rw [← d]
  exact suffix_inside m.le s

theorem shared_before_high (t : T ≤ H) (k : T < z)
    (u : Inside H x a) (v : Inside H y b) (p : Inside H a z) (m : Join T a b) :
    0 < (incoming (core H x y) z).card := by
  obtain ⟨w,e,d⟩ := m
  have q : w ∈ core H x y := mem_core.mpr ⟨u.trans (e.mono t),v.trans (d.mono t)⟩
  refine from_earlier q ?_ (ne_of_lt ((inside_end e).trans_lt k))
  obtain ⟨i,rfl,h⟩ := e
  obtain ⟨j,rfl,r⟩ := p
  have c : i ≤ j := le_of_not_gt (fun l => k.not_ge (h j l.le))
  exact suffix_inside c r

theorem high_zero (R : ℕ) : ∃ T : ℕ, ∀ H ≥ T, ∀ x ≤ H, ∀ y, CutPair R R x y →
    ∀ z ≤ H, T < z → net H x y z = 0 ∧ separate H x y z = 0 := by
  obtain ⟨T,f⟩ := finite_decisions R
  obtain ⟨j,r,_⟩ := f T le_rfl
  refine ⟨T,fun H t x hx y p z hz k => ?_⟩
  by_cases h : z ∈ core H x y
  case neg => exact ⟨net_out hz h,separate_out hz h⟩
  obtain ⟨a,ha,b,hb,u,v,c,d⟩ := low_prefix p h
  have out : ¬Stays H x := by
    intro w
    obtain ⟨i,e,_⟩ := u
    have e' : Stays T a := r a ha ((ancestor_bounded (x:=x) ⟨i,e⟩).mp ⟨H,w⟩)
    obtain ⟨l,rfl,_⟩ := c
    exact k.not_ge (e' l)
  have s := surplus_open hx out hz
  have pos := shared_before_high t k u v c (j a ha b hb (Join.same ⟨z,c,d⟩))
  refine ⟨?_,by rw [separate,s,zero_mul]⟩
  rw [net,marked h,sub_eq_zero]
  have sub : ((incoming (core H x y) z).card:ℝ) ≤ (incoming (path H x) z).card :=
    Nat.cast_le.mpr (card_le_card (incoming_mono inter_subset_left z))
  have one : (1:ℝ) ≤ (incoming (core H x y) z).card := by exact_mod_cast pos
  rw [surplus,marked (mem_inter.mp h).1] at s
  have nn : 0 ≤ flag (z=x) := by unfold flag; split <;> norm_num
  linarith

/-- Uniform in H and in every finite region S containing the fixed initial
interval. The exceptional set does not depend on either choice. -/
theorem local_charges (ε : ℝ) (he : 0 < ε) : ∃ B : ℕ, ∀ N ≥ B,
    ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(N:ℝ)^2 ∧
    ∀ H ≥ N, ∀ S : Finset ℕ, range (B+1) ⊆ S → S ⊆ range (H+1) →
    ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E →
      (∑ z ∈ S, net H x y z) = flag (score H x y = 1) ∧
      (∑ z ∈ S, separate H x y z) = flag (score H x y = 2) := by
  obtain ⟨R,h⟩ := common_tails ε he
  obtain ⟨T,q⟩ := high_zero R
  refine ⟨max R T,fun N hn => ?_⟩
  obtain ⟨E,e,u⟩ := h N (by omega)
  refine ⟨E,e,fun H hh S s t x hx y hy k => ?_⟩
  have p := u x hx y hy k R le_rfl R le_rfl
  have a := (mem_Icc.mp hx).2.trans hh
  have v (z) (hz : z ∈ range (H+1)) (l : z ∉ S) :=
    q H (by omega) x a y p z (Nat.le_of_lt_succ (mem_range.mp hz))
      (lt_of_not_ge (fun g => l (s (mem_range.mpr (by omega)))))
  rw [sum_subset t (fun z hz l => (v z hz l).1),sum_subset t (fun z hz l => (v z hz l).2)]
  exact charges_full a p.unrelated.1 p.unrelated.2

end CollatzConjecture.Ceiling.Frontier

/-!
# Two statistics from a single visit-count column

All weights here are counts in the original sample, without division.
Neither statistic in the definitions refers to pairs of paths.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {N H x y z u : ℕ}

noncomputable def visits (N H z : ℕ) : ℝ :=
  ∑ x ∈ Icc 1 N, mark (path H x) z

noncomputable def parents (H z : ℕ) :=
  (range (H+1)).filter (fun u => collatzStep u = z)

noncomputable def entrances (N H z : ℕ) : ℝ :=
  (∑ u ∈ parents H z, visits N H u) + mark (Icc 1 N) z - visits N H z

noncomputable def flow (N H : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ z ∈ S, (visits N H z ^ 2 - ∑ u ∈ parents H z, visits N H u ^ 2)

noncomputable def splitMass (N H : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ z ∈ S, entrances N H z * (visits N H z - entrances N H z)

theorem parent_marks {A : Finset ℕ} (a : A ⊆ range (H+1)) (z : ℕ) :
    (∑ u ∈ parents H z, mark A u) = ((incoming A z).card:ℝ) := by
  have t : (parents H z).filter (· ∈ A) = incoming A z := by
    ext u
    simp only [parents,mem_filter,incoming]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨a h.1,h.2⟩,h.1⟩⟩
  rw [← t,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases b : u ∈ A <;> simp [mark,flag,b]

theorem entry_column (N H z : ℕ) :
    entrances N H z = ∑ x ∈ Icc 1 N, surplus H x z := by
  have a : ∑ x ∈ Icc 1 N, flag (z=x) = mark (Icc 1 N) z := by
    by_cases h : z ∈ Icc 1 N
    · rw [sum_eq_single_of_mem z h]
      · simp [flag,marked h]
      exact fun _ _ g => by simp [flag,Ne.symm g]
    rw [unmarked h]
    exact sum_eq_zero fun x hx => by
      have g : z ≠ x := fun e => h (e.symm ▸ hx)
      simp [flag,g]
  unfold entrances visits surplus
  rw [sum_comm]
  simp only [sum_sub_distrib,sum_add_distrib,a,parent_marks (path_limit H _)]

theorem square_product (f g : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ Icc 1 N, f x) * (∑ y ∈ Icc 1 N, g y) =
      ∑ t ∈ square N, f t.1 * g t.2 := by
  simp only [square,sum_product,sum_mul,mul_sum]
  rw [sum_comm]

theorem visits_square (N H z : ℕ) : visits N H z ^ 2 =
    ∑ t ∈ square N, mark (core H t.1 t.2) z := by
  rw [sq,visits,square_product]
  refine sum_congr rfl fun t _ => ?_
  by_cases a : z ∈ path H t.1 <;> by_cases b : z ∈ path H t.2 <;>
    simp [core,mark,flag,a,b]

theorem flow_pairs (N H : ℕ) (S : Finset ℕ) : flow N H S =
    ∑ t ∈ square N, ∑ z ∈ S, net H t.1 t.2 z := by
  rw [flow,sum_comm (s:=square N)]
  refine sum_congr rfl fun z _ => ?_
  simp only [visits_square,net,sum_sub_distrib]
  rw [sum_comm (s:=parents H z)]
  simp only [parent_marks (core_limit H _ _)]

theorem split_pairs (N H : ℕ) (S : Finset ℕ) : splitMass N H S =
    ∑ t ∈ square N, ∑ z ∈ S, separate H t.1 t.2 z := by
  rw [splitMass,sum_comm (s:=square N)]
  refine sum_congr rfl fun z _ => ?_
  simp only [entry_column,visits,← sum_sub_distrib,separate,square_product]

/-- Difference of squared counts on outward and inward arrows.
An arrow leaving the full graph is included if it leaves S. -/
theorem flow_edges (N : ℕ) {S : Finset ℕ} (s : S ⊆ range (H+1)) :
    flow N H S =
      (∑ u ∈ S with collatzStep u ∉ S, visits N H u ^ 2) -
      ∑ u ∈ range (H+1) with u ∉ S ∧ collatzStep u ∈ S, visits N H u ^ 2 := by
  let f := fun u => visits N H u ^ 2
  have e : ∑ z ∈ S, ∑ u ∈ parents H z, f u =
      ∑ u ∈ range (H+1), if collatzStep u ∈ S then f u else 0 := by
    simp only [parents,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => by simp
  have g : ∑ u ∈ S, f u = ∑ u ∈ range (H+1), if u ∈ S then f u else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr s]
  have h : ∑ u ∈ S with collatzStep u ∉ S, f u =
      ∑ u ∈ range (H+1), if u ∈ S ∧ collatzStep u ∉ S then f u else 0 := by
    rw [← sum_filter]
    have w : (range (H+1)).filter (fun u => u ∈ S ∧ collatzStep u ∉ S) =
        S.filter (fun u => collatzStep u ∉ S) := by
      ext u
      simp only [mem_filter]
      exact ⟨And.right,fun p => ⟨s p.1,p⟩⟩
    rw [w]
  rw [flow,sum_sub_distrib,e,g,h,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by
    by_cases a : u ∈ S <;> by_cases b : collatzStep u ∈ S <;> simp [a,b,f]

end CollatzConjecture.Ceiling.Frontier

/-!
# Uniform approximation on an arbitrary region containing a fixed core

The total error is measured in ordered pairs of original starts.
Regions need not be intervals, or be selected in advance.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {N H k : ℕ} {S : Finset ℕ} {E : Finset (ℕ × ℕ)}

theorem flagged_count (P : ℕ → Prop) (N H : ℕ) :
    ((selected P N H).card:ℝ) = ∑ t ∈ square N, flag (P (score H t.1 t.2)) := by
  rw [selected,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases a : P (score H t.1 t.2) <;> simp [flag,a]

theorem charge_error (f : ℕ → ℕ → ℝ)
    (b : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, -1 ≤ f x y ∧ f x y ≤ 1)
    (u : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → f x y = flag (score H x y = k)) :
    |(∑ t ∈ square N, f t.1 t.2) - ((selected (· = k) N H).card:ℝ)| ≤ 2*(E.card:ℝ) := by
  rw [flagged_count,← sum_sub_distrib]
  let r := fun t : ℕ × ℕ => if t ∈ E then (2:ℝ) else 0
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=r) ?_).trans ?_)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change |f x y - flag (score H x y = k)| ≤ r (x,y)
    by_cases q : (x,y) ∈ E
    · obtain ⟨l,m⟩ := b x hx y hy
      rw [show r (x,y) = 2 from ite_eq_left q,abs_le,flag]
      split <;> constructor <;> linarith
    simp [r,q,u _ hx _ hy q]
  unfold r
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (show (square N).filter (· ∈ E) ⊆ E from fun _ h => (mem_filter.mp h).2)))
    (by norm_num)

noncomputable def combined (N H : ℕ) (S : Finset ℕ) : ℝ := flow N H S + splitMass N H S

def Approximation (F : ℕ → ℕ → Finset ℕ → ℝ) (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N, ∀ S : Finset ℕ,
    range (B+1) ⊆ S → S ⊆ range (H+1) →
    |F N H S - ((selected P N H).card:ℝ)| ≤ ε*(N:ℝ)^2

theorem uniform_regions (ε : ℝ) (he : 0 < ε) : ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N,
    ∀ S : Finset ℕ, range (B+1) ⊆ S → S ⊆ range (H+1) →
    |flow N H S - ((selected (· = 1) N H).card:ℝ)| ≤ ε*(N:ℝ)^2 ∧
    |splitMass N H S - ((selected (· = 2) N H).card:ℝ)| ≤ ε*(N:ℝ)^2 := by
  obtain ⟨B,h⟩ := local_charges _ (half_pos he)
  refine ⟨B,fun N hn H hh S s t => ?_⟩
  obtain ⟨E,e,u⟩ := h N hn
  have v := u H hh S s t
  have w : 2*(E.card:ℝ) ≤ ε*(N:ℝ)^2 := by linarith
  rw [flow_pairs,split_pairs]
  constructor
  · exact (charge_error (fun x y => ∑ z ∈ S, net H x y z) (fun x _ y _ => net_bound x y t)
      (fun x hx y hy q => (v x hx y hy q).1)).trans w
  refine (charge_error (fun x y => ∑ z ∈ S, separate H x y z) ?_
    (fun x hx y hy q => (v x hx y hy q).2)).trans w
  intro x hx y hy
  obtain ⟨l,r⟩ := separate_bound ((mem_Icc.mp hx).2.trans hh) ((mem_Icc.mp hy).2.trans hh) t
  exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) l,r⟩

theorem flow_approx : Approximation flow (· = 1) := by
  intro ε he
  obtain ⟨B,h⟩ := uniform_regions ε he
  exact ⟨B,fun N hn H hh S s t => (h N hn H hh S s t).1⟩

theorem split_approx : Approximation splitMass (· = 2) := by
  intro ε he
  obtain ⟨B,h⟩ := uniform_regions ε he
  exact ⟨B,fun N hn H hh S s t => (h N hn H hh S s t).2⟩

theorem combined_approx : Approximation combined Middle := by
  intro ε he
  obtain ⟨B,h⟩ := uniform_regions _ (half_pos he)
  refine ⟨B,fun N hn H hh S s t => ?_⟩
  obtain ⟨a,b⟩ := h N hn H hh S s t
  have m : ((selected Middle N H).card:ℝ) =
      ((selected (· = 1) N H).card:ℝ) + ((selected (· = 2) N H).card:ℝ) := by
    rw [flagged_count,flagged_count,flagged_count,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [Middle,flag]
    split_ifs <;> first | norm_num; done | omega
  rw [combined,m,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

end CollatzConjecture.Ceiling.Frontier

/-!
# One sample, one column, two local tests

For the displayed diagonal test take just the first third of the original
interval. We need an upper bound only. A reverse implication even permits
choosing the ceiling and the shape of the region along a cofinal family.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {F : ℕ → ℕ → Finset ℕ → ℝ} {P : ℕ → Prop}

/-- Regions with arbitrarily large inradius in the natural order.
Both the sample and the region may depend on the tolerance. -/
def Sometimes (F : ℕ → ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ H ≥ N, ∃ S : Finset ℕ,
    range (A+1) ⊆ S ∧ S ⊆ range (H+1) ∧ F N H S < ε*(N:ℝ)^2

def SmallEverywhere (F : ℕ → ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ N ≥ A, ∀ H ≥ N, ∀ S : Finset ℕ,
    range (A+1) ⊆ S → S ⊆ range (H+1) → |F N H S| < ε*(N:ℝ)^2

def Third (F : ℕ → ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ N ≥ A, F N N (range (N/3+1)) < ε*(N:ℝ)^2

theorem Approximation.sometimes (r : Approximation F P) (h : Sometimes F) : Cofinal P := by
  intro ε he A
  obtain ⟨B,g⟩ := r _ (half_pos he)
  obtain ⟨N,hn,H,hh,S,s,t,u⟩ := h _ (half_pos he) (max A B)
  have a : range (B+1) ⊆ S :=
    (range_mono (Nat.succ_le_succ (le_max_right A B))).trans s
  have v := (abs_le.mp (g N (by omega) H hh S a t)).1
  exact ⟨N,by omega,H,hh,by linarith⟩

theorem Approximation.everywhere (r : Approximation F P) (h : Uniform P) :
    SmallEverywhere F := by
  intro ε he
  obtain ⟨B,g⟩ := r _ (half_pos he)
  obtain ⟨A,u⟩ := h _ (half_pos he)
  refine ⟨max A B,fun N hn H hh S s t => ?_⟩
  have a : range (B+1) ⊆ S :=
    (range_mono (Nat.succ_le_succ (le_max_right A B))).trans s
  have v := abs_le.mp (g N (by omega) H hh S a t)
  have w := u N (by omega) H hh
  have z : 0 ≤ ((selected P N H).card:ℝ) := Nat.cast_nonneg _
  rw [abs_lt]
  constructor <;> linarith [v.1,v.2]

theorem SmallEverywhere.third (h : SmallEverywhere F) : Third F := by
  intro ε he
  obtain ⟨A,g⟩ := h ε he
  refine ⟨3*A,fun N hn => ?_⟩
  exact lt_of_le_of_lt (le_abs_self _) (g N (by omega) N le_rfl _
    (range_mono (by omega)) (range_mono (by omega)))

theorem Third.sometimes (h : Third F) : Sometimes F := by
  intro ε he A
  obtain ⟨B,g⟩ := h ε he
  exact ⟨max (3*A) B,by omega,_,le_rfl,_,range_mono (by omega),range_mono (by omega),
    g _ (le_max_right ..)⟩

theorem flow_everywhere (h : NoDivergentOrbit) : SmallEverywhere flow :=
  flow_approx.everywhere (middle_small (by decide) (by decide) (fun _ => h) (by simp))

theorem split_everywhere (h : NoNontrivialCycle) : SmallEverywhere splitMass :=
  split_approx.everywhere (middle_small (by decide) (by decide) (by simp) (fun _ => h))

theorem third_flow : Third flow ↔ NoDivergentOrbit :=
  ⟨fun h => (flow_approx.sometimes h.sometimes).bounded rfl,
    fun h => (flow_everywhere h).third⟩

theorem third_split : Third splitMass ↔ NoNontrivialCycle :=
  ⟨fun h => (split_approx.sometimes h.sometimes).cycles rfl,
    fun h => (split_everywhere h).third⟩

theorem collatz_of_some_region (h : Sometimes combined) :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1 :=
  collatz_of_cofinal_middle (combined_approx.sometimes h)

theorem every_region_of_collatz (h : ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1) :
    SmallEverywhere combined := combined_approx.everywhere (uniform_middle h)

theorem third_combined : Third combined ↔
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1 :=
  ⟨fun h => collatz_of_some_region h.sometimes,fun h => (every_region_of_collatz h).third⟩

end CollatzConjecture.Ceiling.Frontier

/-!
# The exceptional negative contribution at the ordinary vertex 4

Subtract the squared visits at all parents from the squared visits at
a vertex. Any negative result requires a retained cycle. On the usual
cycle the only possible negative result is exactly minus the square of
the count at 8. A different cycle forces another large negative value.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {N H u v z : ℕ}

noncomputable def balanceAt (N H z : ℕ) : ℝ :=
  visits N H z ^ 2 - ∑ u ∈ parents H z, visits N H u ^ 2

theorem visits_nonneg (N H z : ℕ) : 0 ≤ visits N H z := by
  refine sum_nonneg fun x _ => ?_
  unfold mark flag
  split <;> norm_num

theorem visits_mono (N : ℕ) (h : Inside H u v) : visits N H u ≤ visits N H v := by
  refine sum_le_sum fun x _ => ?_
  by_cases t : u ∈ path H x
  · rw [marked t,marked (mem_path.mpr ((mem_path.mp t).trans h))]
  rw [unmarked t]
  unfold mark flag
  split <;> norm_num

theorem visits_of_group {U : Finset ℕ} (a : U ⊆ Icc 1 N) (b : ∀ x ∈ U, Inside H x z) :
    (U.card:ℝ) ≤ visits N H z := by
  have t : ∑ x ∈ U, mark (path H x) z = (U.card:ℝ) := by
    rw [sum_congr rfl (fun x hx => marked (mem_path.mpr (b x hx)))]
    simp
  rw [← t]
  refine sum_le_sum_of_subset_of_nonneg a fun _ _ _ => ?_
  unfold mark flag
  split <;> norm_num

theorem same_successor_cycle (p : Inside H u v) (d : u ≠ v)
    (a : collatzStep u = z) (b : collatzStep v = z) : Cyclic z := by
  obtain ⟨i,rfl,_⟩ := p
  have t : 0 < i := Nat.pos_of_ne_zero (fun e => d (by rw [e];rfl))
  refine ⟨i,t,?_⟩
  rw [← a,← Function.iterate_succ_apply,Function.iterate_succ_apply',b,a]

theorem same_low_parent (p : z ≤ 2) (a : collatzStep u = z) (b : collatzStep v = z) :
    u = v := by
  have e {w} (h : collatzStep w = z) : w = 2*z := by
    simp only [collatzStep,Nat.even_iff] at h
    split at h <;> omega
  exact (e a).trans (e b).symm

theorem nonnegative_off_four (h : NoNontrivialCycle) (N : ℕ) (k : z ≤ H) (q : z ≠ 4) :
    0 ≤ balanceAt N H z := by
  have e : balanceAt N H z = ∑ t ∈ square N, net H t.1 t.2 z := by
    simpa only [flow,balanceAt,sum_singleton] using flow_pairs N H {z}
  rw [e]
  refine sum_nonneg fun t _ => ?_
  by_cases m : z ∈ core H t.1 t.2
  case neg => exact (net_out k m).ge
  have l : (incoming (core H t.1 t.2) z).card ≤ 1 := by
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨r,a⟩ := mem_filter.mp hu
    obtain ⟨s,b⟩ := mem_filter.mp hv
    by_cases w : z ≤ 2
    · exact same_low_parent w a b
    by_contra d
    have c : Cyclic z := by
      rcases inside_order (mem_core.mp r).1 (mem_core.mp s).1 with g|g
      · exact same_successor_cycle g d a b
      exact same_successor_cycle g (Ne.symm d) b a
    obtain ⟨p,hp,f⟩ := c
    have := h z p (by omega) hp f
    omega
  rw [net,marked m,sub_nonneg]
  exact_mod_cast l

theorem four_exact (N : ℕ) (k : 8 ≤ H) :
    balanceAt N H 4 = -(visits N H 8 ^ 2) := by
  have v : Inside H 1 4 := Inside.step (by omega) (by change 4 ≤ H;omega)
  have w : Inside H 4 2 := Inside.step (by omega) (by change 2 ≤ H;omega)
  have t : Inside H 2 1 := Inside.step (by omega) (by change 1 ≤ H;omega)
  have e := le_antisymm (visits_mono N v) (visits_mono N (w.trans t))
  have p : parents H 4 = {1,8} := by
    ext x
    simp only [parents,mem_filter,mem_range,mem_insert,mem_singleton,collatzStep,Nat.even_iff]
    split <;> omega
  rw [balanceAt,p,sum_insert (by decide : 1 ∉ ({8} : Finset ℕ)),sum_singleton,e]
  ring

theorem cycle_loss (q : Odd u) (k : entrance u ≤ H) (p : Inside H (collatzStep u) u)
    (N : ℕ) :
    balanceAt N H (collatzStep u) ≤ -(visits N H (entrance u) ^ 2) := by
  have r : {u,entrance u} ⊆ parents H (collatzStep u) := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (inside_end p)),rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le k),entrance_step q⟩
  have a : u ∉ ({entrance u} : Finset ℕ) := by simp only [mem_singleton,entrance];omega
  have l := sum_le_sum_of_subset_of_nonneg (f:=fun i => visits N H i ^ 2) r
    (fun _ _ _ => sq_nonneg _)
  rw [sum_insert a,sum_singleton] at l
  have b := pow_le_pow_left₀ (visits_nonneg ..) (visits_mono N p) 2
  unfold balanceAt
  linarith

theorem wrong_cycle_loss (h : ¬NoNontrivialCycle) :
    ∃ z : ℕ, z ≠ 4 ∧ ∃ c : ℝ, 0 < c ∧ ∃ B, ∀ N ≥ B, ∀ H ≥ N,
      z ≤ H ∧ balanceAt N H z ≤ -c*(N:ℝ)^2 := by
  obtain ⟨m,_,l,_,o,_,p,_,_⟩ := two_cycle_odds h
  have a : 0 < entrance m := by unfold entrance;omega
  have b : ¬ 3 ∣ entrance m := by unfold entrance;omega
  obtain ⟨c,hc,B,r⟩ := anchor_group a b
  obtain ⟨K,s⟩ := p.bounded
  have i : Inside K (collatzStep m) m := by
    obtain ⟨j,hj,t⟩ := p
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    refine ⟨d,(Function.iterate_succ_apply ..).symm.trans t,fun v _ => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact s _
  have f : collatzStep m = 3*m+1 := ite_eq_right (Nat.not_even_iff_odd.mpr o)
  refine ⟨collatzStep m,by omega,c^2,by positivity,max (max B K) (entrance m),
    fun N hn H hh => ⟨by unfold entrance at hn;omega,?_⟩⟩
  obtain ⟨U,hu,u,v⟩ := r N (by omega)
  have le : c*N ≤ visits N H (entrance m) :=
    hu.trans (visits_of_group u (fun x hx => (v x hx).mono hh))
  have d := pow_le_pow_left₀ (by positivity) le 2
  rw [mul_pow] at d
  exact (cycle_loss o (by omega) (i.mono (by omega)) N).trans (by rw [neg_mul];linarith)

end CollatzConjecture.Ceiling.Frontier

/-!
# The mass at 8 versus all absolute balances outside 4

This is a one-sided test from a single visit-count column. The difference
is exactly a sum of two nonnegative terms at every finite height at least
eight. The two open steps are the two separate smallness assertions.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {N H : ℕ}

noncomputable def outsideFour (N H : ℕ) : ℝ :=
  ∑ z ∈ (range (H+1)).erase 4, |balanceAt N H z|

noncomputable def extraLoss (N H : ℕ) : ℝ :=
  ∑ z ∈ (range (H+1)).erase 4, (|balanceAt N H z| - balanceAt N H z)

theorem flow_nonneg (N H : ℕ) : 0 ≤ flow N H (range (H+1)) := by
  rw [flow_pairs]
  refine sum_nonneg fun p _ => ?_
  rw [net_total,sub_nonneg]
  exact Nat.cast_le.mpr (card_le_card (filter_subset ..))

theorem loss_nonneg (N H : ℕ) : 0 ≤ extraLoss N H :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (le_abs_self _)

theorem exactly_two (N : ℕ) (k : 8 ≤ H) :
    outsideFour N H - visits N H 8 ^ 2 = flow N H (range (H+1)) + extraLoss N H := by
  have t : 4 ∈ range (H+1) := mem_range.mpr (by omega)
  change _ = (∑ z ∈ range (H+1), balanceAt N H z) + _
  rw [← add_sum_erase _ _ t,four_exact N k,extraLoss,sum_sub_distrib,outsideFour]
  ring

theorem always_lower (N : ℕ) (k : 8 ≤ H) : visits N H 8 ^ 2 ≤ outsideFour N H := by
  rw [← sub_nonneg,exactly_two N k]
  exact add_nonneg (flow_nonneg ..) (loss_nonneg ..)

theorem no_loss (h : NoNontrivialCycle) (N H : ℕ) : extraLoss N H = 0 := by
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨q,g⟩ := mem_erase.mp hz
  rw [abs_of_nonneg (nonnegative_off_four h N (Nat.le_of_lt_succ (mem_range.mp g)) q),sub_self]

theorem loss_lower (h : ¬NoNontrivialCycle) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N, c*(N:ℝ)^2 ≤ extraLoss N H := by
  obtain ⟨z,q,c,hc,B,r⟩ := wrong_cycle_loss h
  refine ⟨c,hc,B,fun N hn H hh => ?_⟩
  obtain ⟨a,b⟩ := r N hn H hh
  have g : z ∈ (range (H+1)).erase 4 :=
    mem_erase.mpr ⟨q,mem_range.mpr (Nat.lt_succ_of_le a)⟩
  refine le_trans ?_ (single_le_sum (f:=fun u => |balanceAt N H u| - balanceAt N H u)
    (fun _ _ => sub_nonneg.mpr (le_abs_self _)) g)
  linarith [abs_nonneg (balanceAt N H z)]

theorem loss_test :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ H ≥ N, extraLoss N H < ε*(N:ℝ)^2) ↔
      NoNontrivialCycle := by
  constructor
  · intro h
    by_contra v
    obtain ⟨c,hc,B,t⟩ := loss_lower v
    obtain ⟨N,hn,H,hh,k⟩ := h c hc B
    exact k.not_ge (t N hn H hh)
  intro h ε he A
  refine ⟨A+1,by omega,_,le_rfl,?_⟩
  rw [no_loss h]
  positivity

theorem collatz_of_square_budget
    (h : ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ H ≥ N,
      outsideFour N H < visits N H 8 ^ 2 + ε*(N:ℝ)^2) :
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  apply collatz_of_open_steps
  · apply loss_test.mp
    intro ε he A
    obtain ⟨N,hn,H,hh,k⟩ := h ε he (max A 8)
    have q := exactly_two N (show 8 ≤ H by omega)
    exact ⟨N,by omega,H,hh,by linarith [flow_nonneg N H]⟩
  refine (flow_approx.sometimes ?_).bounded rfl
  intro ε he A
  obtain ⟨N,hn,H,hh,k⟩ := h ε he (max A 8)
  have q := exactly_two N (show 8 ≤ H by omega)
  exact ⟨N,by omega,H,hh,range (H+1),range_mono (by omega),Subset.rfl,
    by linarith [loss_nonneg N H]⟩

theorem square_budget_of_collatz (h : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, ∀ H ≥ N,
      outsideFour N H < visits N H 8 ^ 2 + ε*(N:ℝ)^2 := by
  obtain ⟨c,b⟩ := open_steps_of_collatz h
  intro ε he
  obtain ⟨A,t⟩ := flow_everywhere b ε he
  refine ⟨max A 8,fun N hn H hh => ?_⟩
  have p := t N (by omega) H hh (range (H+1)) (range_mono (by omega)) Subset.rfl
  have q := exactly_two N (show 8 ≤ H by omega)
  rw [no_loss c,add_zero] at q
  linarith [le_abs_self (flow N H (range (H+1)))]

theorem square_budget :
    (∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ N ≥ B, outsideFour N N < visits N N 8 ^ 2 + ε*(N:ℝ)^2) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    apply collatz_of_square_budget
    intro ε he A
    obtain ⟨B,t⟩ := h ε he
    exact ⟨max A B,le_max_left ..,_,le_rfl,t _ (le_max_right ..)⟩
  intro h ε he
  obtain ⟨B,t⟩ := square_budget_of_collatz h ε he
  exact ⟨B,fun N hn => t N hn N le_rfl⟩

open Filter Topology

theorem eight_mass : ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ N ≥ B,
    0 < (visits N N 8)^2 ∧ c*(N:ℝ)^2 ≤ (visits N N 8)^2 ∧ (visits N N 8)^2 ≤ (N:ℝ)^2 := by
  obtain ⟨c,hc,B,r⟩ := anchor_group (by decide : 0 < 8) (by decide)
  refine ⟨c^2,by positivity,max B 1,fun N hn => ?_⟩
  have n : 0 < N := by omega
  obtain ⟨U,hu,u,v⟩ := r N (by omega)
  have lower : c*N ≤ visits N N 8 := hu.trans (visits_of_group u v)
  have pos : 0 < visits N N 8 := lt_of_lt_of_le (by positivity) lower
  have upper : visits N N 8 ≤ (N:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq ?_
    · intro x _
      unfold mark flag
      split <;> norm_num
    simp [Nat.card_Icc]
  refine ⟨by positivity,?_,pow_le_pow_left₀ pos.le upper 2⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) lower 2

noncomputable def ratio (N : ℕ) : ℝ := outsideFour N N / visits N N 8 ^ 2

theorem ratio_test : Tendsto ratio atTop (𝓝 1) ↔
    ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨c,hc,B,r⟩ := eight_mass
  rw [Metric.tendsto_atTop,← square_budget]
  constructor
  · intro h ε he
    obtain ⟨A,t⟩ := h ε he
    refine ⟨max A B,fun N hn => ?_⟩
    obtain ⟨p,_,u⟩ := r N (by omega)
    have w := t N (by omega)
    rw [Real.dist_eq,abs_lt] at w
    have d : ratio N < 1+ε := by linarith [w.2]
    have a := (div_lt_iff₀ p).mp d
    linarith [mul_le_mul_of_nonneg_left u he.le]
  intro h ε he
  obtain ⟨A,t⟩ := h (ε*c) (mul_pos he hc)
  refine ⟨max (max A B) 8,fun N hn => ?_⟩
  obtain ⟨p,u,_⟩ := r N (by omega)
  have a : 1 ≤ ratio N := (le_div_iff₀ p).mpr (by rw [one_mul];exact always_lower N (by omega))
  have b : ratio N < 1+ε := (div_lt_iff₀ p).mpr (by
    linarith [t N (by omega),mul_le_mul_of_nonneg_left u he.le])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end CollatzConjecture.Ceiling.Frontier

/-!
# A fixed list of targets detects failure at every sufficiently large sample

The test need not keep all the balances from a moving interval. If either open
step fails, one fixed initial interval already gives a positive excess of order
N squared for every large sample, simultaneously at all ceilings H at least N.
This uses the uniform region theorem. It needs no limiting visibility factor.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset
open scoped Classical

variable {N H R K : ℕ}

noncomputable def excess (K N H : ℕ) : ℝ :=
  (∑ z ∈ (range (K+1)).erase 4, |balanceAt N H z|) - visits N H 8 ^ 2

theorem excess_mono (N H : ℕ) (d : K ≤ R) : excess K N H ≤ excess R N H := by
  unfold excess
  refine sub_le_sub ?_ le_rfl
  exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase 4 (range_mono (by omega)))
    (fun _ _ _ => abs_nonneg _)

theorem excess_split (N : ℕ) (p : 4 ≤ K) (q : 8 ≤ H) :
    excess K N H = flow N H (range (K+1)) +
      ∑ z ∈ (range (K+1)).erase 4, (|balanceAt N H z| - balanceAt N H z) := by
  have t : 4 ∈ range (K+1) := mem_range.mpr (by omega)
  change _ = (∑ z ∈ range (K+1), balanceAt N H z) + _
  rw [← add_sum_erase _ _ t,four_exact N q,excess,sum_sub_distrib]
  ring

theorem flow_le_excess (N : ℕ) (p : 4 ≤ K) (q : 8 ≤ H) :
    flow N H (range (K+1)) ≤ excess K N H := by
  rw [excess_split N p q]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sub_nonneg.mpr (le_abs_self _))

theorem fixed_excess_upper (h : ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)
    (ε : ℝ) (he : 0 < ε) : ∃ A : ℕ, ∀ N ≥ A, ∀ H ≥ N, ∀ K ≤ H,
      excess K N H < ε*(N:ℝ)^2 := by
  obtain ⟨A,t⟩ := square_budget_of_collatz h ε he
  refine ⟨A, fun N hn H hh K hk => lt_of_le_of_lt (excess_mono N H hk) ?_⟩
  change outsideFour N H - visits N H 8 ^ 2 < _
  linarith [t N hn H hh]

theorem fixed_escape_gap (h : ¬ NoDivergentOrbit) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ N ≥ A, ∀ H ≥ N,
      c*(N:ℝ)^2 ≤ excess K N H := by
  have r : ¬ Sometimes flow := fun f => h ((flow_approx.sometimes f).bounded rfl)
  unfold Sometimes at r
  push Not at r
  obtain ⟨c,hc,A,u⟩ := r
  refine ⟨max A 8,c,hc,max A 8,fun N hn H hh => ?_⟩
  exact (u N (by omega) H hh _ (range_mono (by omega)) (range_mono (by omega))).trans
    (flow_le_excess N (by omega) (by omega))

theorem fixed_cycle_gap (h : ¬ NoNontrivialCycle) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ N ≥ A, ∀ H ≥ N,
      c*(N:ℝ)^2 ≤ excess K N H := by
  obtain ⟨z,d,c,hc,B,r⟩ := wrong_cycle_loss h
  obtain ⟨U,t⟩ := flow_approx c hc
  let K := max (max U z) 8
  refine ⟨K,c,hc,max K B,fun N hn H hh => ?_⟩
  have p : 8 ≤ K := le_max_right ..
  have f := (abs_le.mp (t N (by unfold K at hn; omega) H hh (range (K+1))
    (range_mono (by unfold K; omega)) (range_mono (by omega)))).1
  have l : -(c*(N:ℝ)^2) ≤ flow N H (range (K+1)) :=
    f.trans (sub_le_self _ (Nat.cast_nonneg _))
  have g : z ∈ (range (K+1)).erase 4 :=
    mem_erase.mpr ⟨d,mem_range.mpr (by unfold K; omega)⟩
  have a := single_le_sum (f:=fun i => |balanceAt N H i| - balanceAt N H i)
    (fun _ _ => sub_nonneg.mpr (le_abs_self _)) g
  have b := (r N (by omega) H hh).2
  rw [excess_split N (by omega) (by omega)]
  linarith [neg_le_abs (balanceAt N H z)]

theorem fixed_gap (h : ¬ (∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1)) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ N ≥ A, ∀ H ≥ N,
      c*(N:ℝ)^2 ≤ excess K N H := by
  by_cases q : NoNontrivialCycle
  · exact fixed_escape_gap (fun b => h (collatz_of_open_steps q b))
  exact fixed_cycle_gap q

/-- At each fixed K, one may select arbitrarily large samples and the heights
at will. The threshold K never needs to grow with N in any single estimate. -/
theorem fixed_budget :
    (∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ N ≥ A, ∃ H ≥ N,
       excess K N H < ε*(N:ℝ)^2) ↔
       ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro p
    by_contra h
    obtain ⟨K,c,hc,A,t⟩ := fixed_gap h
    obtain ⟨N,hn,H,hh,s⟩ := p K c hc A
    exact s.not_ge (t N hn H hh)
  intro h K ε he A
  obtain ⟨B,t⟩ := fixed_excess_upper h ε he
  exact ⟨max (max K A) B,by omega,_,le_rfl,t _ (by omega) _ le_rfl _ (by omega)⟩

end CollatzConjecture.Ceiling.Frontier

/-!
# A fixed finite list of unrestricted predecessor densities at a time

The density of visits to a given z is the square root of the limiting
probability of a common visit. For any one sample, the ordinary finite graph
captures every actual hit on any given finite list at all sufficiently high
ceilings. No assertion about a rate of convergence is needed.
-/

namespace CollatzConjecture.Ceiling.Frontier
open Fork FirstExitPredecessors Finset Filter Topology
open scoped Classical

variable {N H R K x z : ℕ}

def DensityList (b : ℕ → ℝ) : Prop :=
  ∀ z, Tendsto (predecessorFraction z) atTop (𝓝 (b z))

theorem density_list : ∃ b, DensityList b := by
  obtain ⟨μ,p⟩ := common_law
  refine ⟨fun z => Real.sqrt (μ (fun s => z ∈ s)), fun z => ?_⟩
  refine ((p.at_event (fun s => z ∈ s)).sqrt).congr (fun N => ?_)
  change Real.sqrt (pairFraction (fun x y => reachesTarget z x ∧ reachesTarget z y) N) =
    positiveStartsFraction (reachesTarget z) N
  rw [pairFraction_rect,← sq,Real.sqrt_sq]
  unfold positiveStartsFraction
  positivity

theorem reach_eventually (x z : ℕ) :
    ∀ᶠ H : ℕ in atTop, z ∈ path H x ↔ reachesTarget z x := by
  by_cases h : reachesTarget z x
  · obtain ⟨j,r⟩ := h
    let f := fun i : ℕ => collatzStep^[i] x
    filter_upwards [eventually_ge_atTop ((range (j+1)).sup f)] with H hh
    exact ⟨fun _ => ⟨j,r⟩,fun _ => mem_path.mpr ⟨j,r,fun i hi =>
      (le_sup (s:=range (j+1)) (f:=f) (mem_range.mpr (by omega : i < j+1))).trans hh⟩⟩
  exact Eventually.of_forall fun _ =>
    ⟨fun t => path_hit (mem_path.mp t),fun q => (h q).elim⟩

theorem visit_eventually (N z : ℕ) :
    ∀ᶠ H in atTop, visits N H z / N = predecessorFraction z N := by
  have a : ∀ᶠ H in atTop, ∀ x ∈ Icc 1 N, z ∈ path H x ↔ reachesTarget z x :=
    (eventually_all_finset _).mpr fun x _ => reach_eventually x z
  filter_upwards [a] with H h
  have b : visits N H z = ∑ x ∈ Icc 1 N, flag (reachesTarget z x) := by
    refine sum_congr rfl fun x hx => ?_
    exact congrArg flag (propext (h x hx))
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [b,d,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [flag,sum_boole,predecessorFraction,positiveStartsFraction,add_comm 1]

lemma parents_full (h : 2*z ≤ H) : parents H z = parents (2*z) z := by
  ext u
  simp only [parents,mem_filter,mem_range]
  have a : collatzStep u = z → u ≤ 2*z := by
    simp only [collatzStep,Nat.even_iff]
    split <;> omega
  omega

noncomputable def targetBalance (b : ℕ → ℝ) (z : ℕ) : ℝ :=
  b z ^ 2 - ∑ u ∈ parents (2*z) z, b u ^ 2

noncomputable def targetExcess (K : ℕ) (b : ℕ → ℝ) : ℝ :=
  (∑ z ∈ (range (K+1)).erase 4, |targetBalance b z|) - b 8 ^ 2

noncomputable def densitiesAt (N z : ℕ) : ℝ := predecessorFraction z N

theorem balance_eventually (N z : ℕ) :
    ∀ᶠ H in atTop, balanceAt N H z / (N:ℝ)^2 = targetBalance (densitiesAt N) z := by
  have a : ∀ᶠ H in atTop, ∀ u ∈ parents (2*z) z, visits N H u / N = predecessorFraction u N :=
    (eventually_all_finset _).mpr fun u _ => visit_eventually N u
  filter_upwards [eventually_ge_atTop (2*z),visit_eventually N z,a] with H hh t s
  rw [balanceAt,parents_full hh,sub_div,sum_div,targetBalance,← div_pow,t]
  refine congrArg (fun r : ℝ => predecessorFraction z N ^ 2 - r) (sum_congr rfl (fun u hu => ?_))
  rw [← div_pow,s u hu,densitiesAt]

theorem excess_eventually (K N : ℕ) :
    ∀ᶠ H in atTop, excess K N H / (N:ℝ)^2 = targetExcess K (densitiesAt N) := by
  have a : ∀ᶠ H in atTop, ∀ z ∈ (range (K+1)).erase 4,
      balanceAt N H z / (N:ℝ)^2 = targetBalance (densitiesAt N) z :=
    (eventually_all_finset _).mpr fun z _ => balance_eventually N z
  filter_upwards [visit_eventually N 8,a] with H t s
  rw [excess,sub_div,sum_div,targetExcess,← div_pow,t]
  refine congrArg (fun r : ℝ => r - predecessorFraction 8 N ^ 2) (sum_congr rfl fun z hz => ?_)
  rw [← s z hz,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]

theorem balance_limit {b : ℕ → ℝ} (p : DensityList b) (z : ℕ) :
    Tendsto (fun N => targetBalance (densitiesAt N) z) atTop (𝓝 (targetBalance b z)) := by
  exact ((p z).pow 2).sub (tendsto_finsetSum (f:=fun u N => predecessorFraction u N ^ 2)
    (a:=fun u => b u ^ 2) (parents (2*z) z) fun u _ => (p u).pow 2)

theorem target_limit {b : ℕ → ℝ} (p : DensityList b) (K : ℕ) :
    Tendsto (fun N => targetExcess K (densitiesAt N)) atTop (𝓝 (targetExcess K b)) := by
  exact (tendsto_finsetSum (f:=fun z N => |targetBalance (densitiesAt N) z|)
    (a:=fun z => |targetBalance b z|) ((range (K+1)).erase 4)
      (fun z _ => (balance_limit p z).abs)).sub ((p 8).pow 2)

/-- A finite collection of unrestricted limiting target densities suffices to
witness failure. The density of a fixed target still uses arbitrarily large N. -/
theorem target_test {b : ℕ → ℝ} (p : DensityList b) :
    (∀ K : ℕ, (∑ z ∈ (range (K+1)).erase 4, |targetBalance b z|) ≤ b 8 ^ 2) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  constructor
  · intro h
    apply fixed_budget.mp
    intro K ε he A
    have d : targetExcess K b < ε := (sub_nonpos.mpr (h K)).trans_lt he
    obtain ⟨N,hn,v⟩ := ((eventually_ge_atTop (max A 1)).and
      ((tendsto_order.mp (target_limit p K)).2 ε d)).exists
    obtain ⟨H,hh,q⟩ := ((eventually_ge_atTop N).and (excess_eventually K N)).exists
    have n : 0 < N := by omega
    rw [← q,div_lt_iff₀ (by positivity)] at v
    exact ⟨N,by omega,H,hh,v⟩
  intro h K
  by_contra g
  have a : 0 < targetExcess K b := sub_pos.mpr (lt_of_not_ge g)
  obtain ⟨A,t⟩ := fixed_excess_upper h _ (half_pos a)
  obtain ⟨N,hn,v⟩ := ((eventually_ge_atTop (max A 1)).and
    ((tendsto_order.mp (target_limit p K)).1 _ (half_lt_self a))).exists
  obtain ⟨H,hh,q⟩ := ((eventually_ge_atTop (max N K)).and (excess_eventually K N)).exists
  have n : 0 < N := by omega
  rw [← q,lt_div_iff₀ (by positivity)] at v
  exact v.not_ge (t N (by omega) H (by omega) K (by omega)).le

end CollatzConjecture.Ceiling.Frontier
