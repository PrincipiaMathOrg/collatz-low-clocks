import Collatz.Community.Ledger.FirstExitClockCapture
import Collatz.Community.Ledger.CommonOrbitTests
import Collatz.Community.Ledger.FiniteCeilingMeetings
import Collatz.Community.Ledger.SharedOrbitTails

/-
Four integer scores from one finite graph, and the two interior frequencies.

Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Built on Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
in the relevant sections. No assertion of either open step.
-/

/-!
# The first edge from each exclusive arm into the shared states

Use ordinary arrows only. The two dates of a first common value can
differ. A path that crosses the height cutoff is stopped at its last
vertex before the first crossing.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset
open scoped Classical

variable {H x y u v z : ℕ}

noncomputable def path (H x : ℕ) := (range (H+1)).filter (Inside H x)
noncomputable def core (H x y : ℕ) := path H x ∩ path H y
noncomputable def incoming (A : Finset ℕ) (z : ℕ) := A.filter (fun u => collatzStep u = z)
noncomputable def feed (A C : Finset ℕ) := A.filter (fun u => collatzStep u ∈ C)

@[simp] theorem mem_path : z ∈ path H x ↔ Inside H x z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (inside_end h)),h⟩⟩

@[simp] theorem mem_core : z ∈ core H x y ↔ Inside H x z ∧ Inside H y z := by
  simp [core]

theorem core_swap (H x y) : core H x y = core H y x := inter_comm ..

theorem feed_sum (A C : Finset ℕ) :
    ∑ z ∈ C, (incoming A z).card = (feed A C).card := by
  simp only [incoming,feed,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => by simp

theorem mem_feed : u ∈ feed (core H x y) (core H x y) ↔
    u ∈ core H x y ∧ collatzStep u ≤ H := by
  rw [feed,mem_filter]
  refine ⟨fun h => ⟨h.1,inside_end (mem_core.mp h.2).1⟩,fun h => ⟨h.1,?_⟩⟩
  obtain ⟨a,b⟩ := mem_core.mp h.1
  have t := Inside.step (inside_end a) h.2
  exact mem_core.mpr ⟨a.trans t,b.trans t⟩

def Entry (H x y u : ℕ) := Inside H x u ∧ ¬ Inside H y u ∧ collatzStep u ∈ core H x y

theorem Entry.last (p : Entry H x y u) (v0 : ¬ Inside H y v) (q : Inside H u v) : u = v := by
  obtain ⟨j,rfl,h⟩ := q
  cases j with
  | zero => rfl
  | succ j =>
    have t : Inside H (collatzStep u) (collatzStep^[j+1] u) := by
      refine ⟨j,(Function.iterate_succ_apply ..).symm,fun i hi => ?_⟩
      rw [← Function.iterate_succ_apply]
      exact h (i+1) (by omega)
    exact (v0 ((mem_core.mp p.2.2).2.trans t)).elim

theorem Entry.unique (p : Entry H x y u) (q : Entry H x y v) : u = v := by
  rcases inside_order p.1 q.1 with h | h
  · exact p.last q.2.1 h
  exact (q.last p.2.1 h).symm

theorem entry_exists (g : Join H x y) (n : ¬reachesTarget x y) : ∃ u, Entry H x y u := by
  obtain ⟨z,⟨j,rfl,h⟩,v⟩ := g
  have a : ∃ i, Inside H y (collatzStep^[i] x) := ⟨j,v⟩
  have b := Nat.find_min' a v
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find a ≠ 0 from by
    intro eq
    have d := Nat.find_spec a
    rw [eq] at d
    obtain ⟨k,ek,_⟩ := d
    exact n ⟨k,ek⟩)
  have f := Nat.find_spec a
  rw [e] at f
  refine ⟨collatzStep^[i] x,⟨i,rfl,fun k hk => h k (by omega)⟩,
    Nat.find_min a (show i < Nat.find a by omega),?_⟩
  rw [← Function.iterate_succ_apply' collatzStep]
  exact mem_core.mpr ⟨⟨i+1,rfl,fun k hk => h k (by omega)⟩,f⟩

theorem incoming_arm (g : Join H x y) (n : ¬reachesTarget x y) :
    ∑ z ∈ core H x y, (incoming (path H x) z).card =
      (feed (core H x y) (core H x y)).card + 1 := by
  obtain ⟨u,p⟩ := entry_exists g n
  let C := core H x y
  have e : feed (path H x) C = insert u (feed C C) := by
    ext z
    simp only [feed,mem_filter,mem_path,mem_insert]
    constructor
    · rintro ⟨v,f⟩
      by_cases q : Inside H y z
      · exact Or.inr ⟨mem_core.mpr ⟨v,q⟩,f⟩
      exact Or.inl (p.unique ⟨v,q,f⟩).symm
    rintro (rfl | ⟨v,f⟩)
    · exact ⟨p.1,p.2.2⟩
    exact ⟨(mem_core.mp v).1,f⟩
  have m : u ∉ feed C C := fun k => p.2.1 (mem_core.mp (mem_filter.mp k).1).2
  rw [feed_sum,e,card_insert_of_notMem m]

theorem incoming_positive (n : ¬reachesTarget x y) (p : z ∈ core H x y) :
    0 < (incoming (path H x) z).card := by
  obtain ⟨⟨i,rfl,h⟩,q⟩ := mem_core.mp p
  cases i with
  | zero =>
    obtain ⟨j,e,_⟩ := q
    exact (n ⟨j,e⟩).elim
  | succ i =>
    exact card_pos.mpr ⟨collatzStep^[i] x,mem_filter.mpr ⟨mem_path.mpr
      ⟨i,rfl,fun k hk => h k (by omega)⟩,(Function.iterate_succ_apply' ..).symm⟩⟩

theorem feed_closed (h : Stays H x) :
    feed (core H x y) (core H x y) = core H x y := by
  ext u
  rw [mem_feed]
  refine ⟨And.left,fun p => ⟨p,?_⟩⟩
  obtain ⟨i,rfl,_⟩ := (mem_core.mp p).1
  rw [← Function.iterate_succ_apply' collatzStep]
  exact h _

theorem feed_open (g : Join H x y) (p : ¬Stays H x) :
    (feed (core H x y) (core H x y)).card + 1 = (core H x y).card := by
  have a : x ≤ H := by
    obtain ⟨_,⟨_,_,u⟩,_⟩ := g
    exact u 0 (Nat.zero_le _)
  obtain ⟨z,e⟩ := not_stays_exit a p
  have f : z ∈ core H x y := mem_core.mpr ⟨e.1,(e.transport g).1⟩
  have w : feed (core H x y) (core H x y) = (core H x y).erase z := by
    ext u
    rw [mem_feed,mem_erase]
    constructor
    · rintro ⟨t,k⟩
      exact ⟨fun eq => e.2.not_ge (eq ▸ k),t⟩
    exact fun ⟨q,t⟩ => ⟨t,le_of_not_gt fun k => q (e.unique ⟨(mem_core.mp t).1,k⟩).symm⟩
  rw [w,card_erase_add_one f]

end CollatzConjecture.Ceiling.Fork

/-!
# Count ordered pairs of distinct parents, one on each arm

The score is an entry of R(P Pᵀ - D)Rᵀ, with R the finite reachability
matrix, P the retained transition matrix and D the diagonal of P Pᵀ.
The arithmetic constraint used here is that F has at most two parents.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset
open scoped Classical

variable {H x y u v z : ℕ}

theorem incoming_le (A : Finset ℕ) (z : ℕ) : (incoming A z).card ≤ 2 := by
  have t : incoming A z ⊆ {2*z,(z-1)/3} := by
    intro w h
    obtain ⟨_,rfl⟩ := mem_filter.mp h
    simp only [mem_insert,mem_singleton,collatzStep]
    split
    · rename_i d
      obtain ⟨k,e⟩ := d
      omega
    omega
  exact (card_le_card t).trans ((card_insert_le ..).trans (by simp))

theorem incoming_mono {A B : Finset ℕ} (h : A ⊆ B) (z : ℕ) :
    incoming A z ⊆ incoming B z := filter_subset_filter _ h

theorem incoming_eq_two {A B : Finset ℕ} {z : ℕ}
    (a : (incoming A z).card = 2) (b : (incoming B z).card = 2) :
    (incoming (A ∩ B) z).card = 2 := by
  have u := incoming_le (A ∪ B) z
  have p := eq_of_subset_of_card_le (incoming_mono (show A ⊆ A ∪ B from subset_union_left) z)
    (u.trans_eq a.symm)
  have q := eq_of_subset_of_card_le (incoming_mono (show B ⊆ A ∪ B from subset_union_right) z)
    (u.trans_eq b.symm)
  have j : incoming (A ∩ B) z = incoming A z ∩ incoming B z := by
    ext; simp [incoming]; tauto
  rw [j,← show incoming A z = incoming B z from p.trans q.symm,inter_self]
  exact a

noncomputable def links (A B : Finset ℕ) (z : ℕ) :=
  (incoming A z).card * (incoming B z).card - (incoming (A ∩ B) z).card

noncomputable def double (C : Finset ℕ) (z : ℕ) :=
  if (incoming C z).card = 2 then 1 else 0

/-- All four possibilities for the two nonzero incoming counts.
The common fibre is double exactly when both arm fibres are double. -/
theorem local_count {A B : Finset ℕ} {z : ℕ}
    (a : 0 < (incoming A z).card) (b : 0 < (incoming B z).card) :
    links A B z + (incoming (A ∩ B) z).card + 1 =
        (incoming A z).card + (incoming B z).card + double (A ∩ B) z ∧
    double (A ∩ B) z + 1 ≤ (incoming A z).card := by
  have ta := incoming_le A z
  have tb := incoming_le B z
  have ua : (incoming (A ∩ B) z).card ≤ (incoming A z).card :=
    card_le_card (incoming_mono inter_subset_left z)
  have ub : (incoming (A ∩ B) z).card ≤ (incoming B z).card :=
    card_le_card (incoming_mono inter_subset_right z)
  have e := incoming_eq_two (A:=A) (B:=B) (z:=z)
  have x : (incoming A z).card = 1 ∨ (incoming A z).card = 2 := by omega
  have y : (incoming B z).card = 1 ∨ (incoming B z).card = 2 := by omega
  unfold links double
  rcases x with x | x <;> rcases y with y | y
  · rw [x,y,ite_eq_right (by omega)];omega
  · rw [x,y,ite_eq_right (by omega)];omega
  · rw [x,y,ite_eq_right (by omega)];omega
  rw [x,y,e x y];decide

noncomputable def score (H x y : ℕ) : ℕ :=
  ∑ z ∈ core H x y, links (path H x) (path H y) z

noncomputable def doubles (C : Finset ℕ) := ∑ z ∈ C, double C z

theorem zero_score (h : ¬ Join H x y) : score H x y = 0 := by
  have t : core H x y = ∅ := by
    refine eq_empty_of_forall_notMem fun z p => h ⟨z,mem_core.mp p⟩
  rw [score,t,sum_empty]

theorem balance (g : Join H x y) (m : ¬reachesTarget x y) (n : ¬reachesTarget y x) :
    score H x y + (core H x y).card =
      (feed (core H x y) (core H x y)).card + 2 + doubles (core H x y) ∧
    doubles (core H x y) + (core H x y).card ≤
      (feed (core H x y) (core H x y)).card + 1 := by
  let A := path H x
  let B := path H y
  let C := core H x y
  have each (z) (hz : z ∈ C) := local_count (incoming_positive m hz)
    (incoming_positive n (show z ∈ core H y x from by rw [core_swap];exact hz))
  have a : ∑ z ∈ C, (incoming A z).card = (feed C C).card + 1 := incoming_arm g m
  have b : ∑ z ∈ core H x y, (incoming (path H y) z).card =
      (feed (core H x y) (core H x y)).card + 1 := by
    rw [core_swap]
    exact incoming_arm g.symm n
  have eq := sum_congr (rfl : C = C) (fun z hz => (each z hz).1)
  have lt := sum_le_sum (s:=C) (fun z hz => (each z hz).2)
  change ∑ z ∈ C, (links A B z + (incoming C z).card + 1) =
    ∑ z ∈ C, ((incoming A z).card + (incoming B z).card + double C z) at eq
  change ∑ z ∈ C, (double C z + 1) ≤ ∑ z ∈ C, (incoming A z).card at lt
  change ∑ z ∈ C, (incoming B z).card = (feed C C).card + 1 at b
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one,a,b] at eq lt
  rw [feed_sum] at eq
  change (∑ z ∈ C, links A B z) + C.card = (feed C C).card + 2 + doubles C ∧
    doubles C + C.card ≤ (feed C C).card + 1
  unfold doubles
  omega

theorem open_score (g : Join H x y) (m : ¬reachesTarget x y) (n : ¬reachesTarget y x)
    (h : ¬Stays H x) : score H x y = 1 := by
  obtain ⟨a,b⟩ := balance g m n
  have t := feed_open g h
  omega

theorem closed_score (g : Join H x y) (m : ¬reachesTarget x y) (n : ¬reachesTarget y x)
    (h : Stays H x) :
    score H x y = 2 + doubles (core H x y) ∧ doubles (core H x y) ≤ 1 := by
  obtain ⟨a,b⟩ := balance g m n
  rw [feed_closed h] at a b
  omega

end CollatzConjecture.Ceiling.Fork

/-!
# Four readings of the finite parent count

Once meetings and boundedness are resolved by the ceiling, the single
entry can be read from the entire intersection of the unrestricted paths.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset
open scoped Classical

variable {x y H : ℕ}

theorem doubles_zero {C : Finset ℕ} (a : ∀ u ∈ C, collatzStep u ∈ C) :
    doubles C = 0 ↔ NoFork (C : Set ℕ) := by
  constructor
  · intro z u hu v hv e
    have d : double C (collatzStep u) ≤ doubles C :=
      single_le_sum (f:=double C) (fun _ _ => Nat.zero_le _) (a _ hu)
    have t := incoming_le C (collatzStep u)
    have b : (incoming C (collatzStep u)).card ≤ 1 := by
      unfold double at d
      split at d <;> omega
    exact card_le_one.mp b u (mem_filter.mpr ⟨hu,rfl⟩) v (mem_filter.mpr ⟨hv,e.symm⟩)
  intro g
  refine sum_eq_zero fun z _ => ?_
  have b : (incoming C z).card ≤ 1 := by
    refine card_le_one.mpr fun u hu v hv => ?_
    obtain ⟨i,p⟩ := mem_filter.mp hu
    obtain ⟨j,q⟩ := mem_filter.mp hv
    exact g i j (p.trans q.symm)
  exact ite_eq_right (by omega)

theorem path_stays (p : Stays H x) (q : reachesTarget y x) : Inside H x y := by
  obtain ⟨i,e⟩ := q
  exact ⟨i,e,fun k _ => p k⟩

theorem full_core (p : Stays H x) (q : Stays H y) :
    (↑(core H x y) : Set ℕ) = Common x y := by
  ext z
  rw [mem_coe,mem_core]
  constructor
  · rintro ⟨⟨i,e,_⟩,j,f,_⟩
    exact ⟨⟨i,e⟩,j,f⟩
  exact fun h => ⟨path_stays p h.1,path_stays q h.2⟩

theorem closed_double (p : Stays H x) (q : Stays H y) :
    doubles (core H x y) = 0 ↔ NoFork (Common x y) := by
  rw [← full_core p q]
  refine doubles_zero fun z hz => ?_
  have b := (mem_feed.mp (show z ∈ feed (core H x y) (core H x y) by
    rw [feed_closed p];exact hz)).2
  obtain ⟨u,v⟩ := mem_core.mp hz
  have t := Inside.step (inside_end u) b
  exact mem_core.mpr ⟨u.trans t,v.trans t⟩

noncomputable def colour (s : Set ℕ) : ℕ :=
  if s = ∅ then 0 else if s.Infinite then 1 else if NoFork s then 2 else 3

theorem colour_zero (s : Set ℕ) : colour s = 0 ↔ s = ∅ := by
  unfold colour
  split_ifs <;> simp_all

theorem colour_one (s : Set ℕ) : colour s = 1 ↔ s.Infinite := by
  by_cases a : s = ∅
  · simp [a,colour]
  unfold colour
  rw [ite_eq_right a]
  split_ifs <;> simp_all

theorem colour_two (s : Set ℕ) : colour s = 2 ↔ BareCycle s := by
  rw [BareCycle,Set.nonempty_iff_ne_empty,← Set.not_infinite]
  unfold colour
  split_ifs <;> simp_all

theorem score_eq (m : ¬reachesTarget x y) (n : ¬reachesTarget y x)
    (j : Join H x y ↔ Same x y) (p : Stays H x ↔ Bounded x) (q : Stays H y ↔ Bounded y) :
    score H x y = colour (Common x y) := by
  by_cases g : Join H x y
  case neg =>
    have e : Common x y = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt common_nonempty.mp (mt j.mpr g))
    exact (zero_score g).trans ((colour_zero _).mpr e).symm
  have s := j.mp g
  by_cases b : Stays H x
  case neg =>
    have f : (Common x y).Infinite := common_infinite.mpr ⟨s,mt p.mpr b⟩
    exact (open_score g m n b).trans ((colour_one _).mpr f).symm
  obtain ⟨z,u,v⟩ := common_nonempty.mpr s
  have by' := q.mpr ((ancestor_bounded v).mpr ((ancestor_bounded u).mp (p.mp b)))
  have f : ¬(Common x y).Infinite := fun a => (common_infinite.mp a).2 (p.mp b)
  have e := Set.nonempty_iff_ne_empty.mp (common_nonempty.mpr s)
  obtain ⟨a,d⟩ := closed_score g m n b
  have k := closed_double b by'
  rw [colour,ite_eq_right e,ite_eq_right f,← k]
  split <;> omega

end CollatzConjecture.Ceiling.Fork

/-!
# Four limiting frequencies from one finite matrix

The ceiling H may grow arbitrarily with H/N tending to infinity. A
single exceptional set also permits any larger ceiling for each pair.
In particular H=N² gives concrete finite tests of both open steps.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset Filter Topology
open scoped Classical

variable {μ : (Set ℕ → Prop) → ℝ} {x y N H J : ℕ}

theorem visible_large (p : x ∈ Icc 1 N) (b : 4^J*N ≤ H) : Visible J H x := by
  obtain ⟨px,nx⟩ := mem_Icc.mp p
  have grow (i : ℕ) : collatzStep^[i] x ≤ 4^i*N := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have t := iterate_collatzStep_pos px i
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc,collatzStep]
      split <;> omega
  intro i hi
  exact (grow i).trans ((Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by decide) hi)).trans b)

/-- Joint coupling. One exceptional set of pairs covers all such H. -/
theorem finite_scores (ε : ℝ) (he : 0 < ε) : ∃ A B : ℕ, ∀ N ≥ B,
    ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(N:ℝ)^2 ∧
      ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, (x,y) ∉ E → ∀ H ≥ A*N,
        score H x y = colour (Common x y) := by
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨B,h⟩ := common_tails δ hd
  obtain ⟨J,D,d⟩ := uniform_visible_rows δ hd
  refine ⟨4^J,max B D,fun N hn => ?_⟩
  obtain ⟨U,u,f⟩ := h N ((le_max_left ..).trans hn)
  obtain ⟨E,e,q⟩ := d N ((le_max_right ..).trans hn)
  let I := Icc 1 N
  refine ⟨U ∪ (E ×ˢ I) ∪ (I ×ˢ E),?_,fun x hx y hy k H hH => ?_⟩
  · have c := (card_union_le U (E ×ˢ I))
    have v := (card_union_le (U ∪ (E ×ˢ I)) (I ×ˢ E)).trans (Nat.add_le_add_right c _)
    rw [card_product,card_product,show I.card = N by simp [I,Nat.card_Icc]] at v
    have a : ((U ∪ (E ×ˢ I) ∪ (I ×ˢ E)).card:ℝ) ≤
        (U.card:ℝ)+E.card*(N:ℝ)+N*(E.card:ℝ) := by exact_mod_cast v
    dsimp [δ] at u e
    linarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg N)]
  have xr : x ∉ E := fun g => k (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨g,hy⟩)))
  have yr : y ∉ E := fun g => k (mem_union_right _ (mem_product.mpr ⟨hx,g⟩))
  obtain ⟨m,n⟩ := (f x hx y hy (fun a => k (mem_union_left _ (mem_union_left _ a)))
    B le_rfl B le_rfl).unrelated
  have l : N ≤ H := (Nat.le_mul_of_pos_left N (by positivity : 0 < 4^J)).trans hH
  obtain ⟨p,_,r⟩ := q H l J le_rfl x hx xr (visible_large hx hH)
  have s := q H l J le_rfl y hy yr (visible_large hy hH)
  exact score_eq m n (r y hy yr (visible_large hy hH)) p s.1

theorem score_law (g : CommonLaw μ) (ε : ℝ) (he : 0 < ε) :
    ∃ A B : ℕ, ∀ N ≥ B, ∀ H ≥ A*N, ∀ Q : ℕ → Prop,
      |pairFraction (fun x y => Q (score H x y)) N - μ (fun s => Q (colour s))| ≤ ε := by
  obtain ⟨A,B,h⟩ := finite_scores (ε/2) (half_pos he)
  obtain ⟨D,d⟩ := g (ε/2) (half_pos he)
  refine ⟨A,max B D,fun N hn H hh Q => ?_⟩
  obtain ⟨E,e,r⟩ := h N ((le_max_left ..).trans hn)
  let T := fun s => Q (colour s)
  have a : |pairFraction (fun x y => Q (score H x y)) N - observation N T| ≤ ε/2 := by
    apply pair_error (Q:=fun x y => T (Common x y)) (half_pos he).le e
    intro x hx y hy k
    rw [r x hx y hy k H hh]
  exact (abs_sub_le _ (observation N T) _).trans
    ((add_le_add a (d N ((le_max_right ..).trans hn) T)).trans_eq (add_halves ε))

noncomputable def frequency (k N : ℕ) : ℝ :=
  pairFraction (fun x y => score (N^2) x y = k) N

theorem frequency_limit (h : CommonLaw μ) (k : ℕ) :
    Tendsto (frequency k) atTop (𝓝 (μ (fun s => colour s = k))) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨A,B,u⟩ := score_law h (ε/2) (half_pos he)
  refine ⟨max A B,fun N hn => ?_⟩
  have t : A*N ≤ N^2 := by rw [sq];exact Nat.mul_le_mul_right _ ((le_max_left ..).trans hn)
  rw [Real.dist_eq]
  exact (u N ((le_max_right ..).trans hn) (N^2) t (· = k)).trans_lt (half_lt_self he)

theorem frequency_test {k : ℕ} {P : Set ℕ → Prop} (h : CommonLaw μ)
    (e : ∀ s, colour s = k ↔ P s) :
    Tendsto (frequency k) atTop (𝓝 0) ↔ μ P = 0 := by
  have a := frequency_limit h k
  rw [show (fun s => colour s = k) = P from funext fun s => propext (e s)] at a
  exact ⟨fun b => tendsto_nhds_unique a b,fun z => z ▸ a⟩

theorem zero_test : Tendsto (frequency 0) atTop (𝓝 0) ↔
    ∀ x : ℕ, 0 < x → ∃ k : ℕ, collatzStep^[k] x = 1 := by
  obtain ⟨μ,h⟩ := common_law
  exact (frequency_test (k:=0) (P:=(· = ∅)) h colour_zero).trans h.empty_zero

theorem one_test : Tendsto (frequency 1) atTop (𝓝 0) ↔ NoDivergentOrbit := by
  obtain ⟨μ,h⟩ := common_law
  exact (frequency_test (k:=1) (P:=Set.Infinite) h colour_one).trans h.infinite_zero

theorem two_test : Tendsto (frequency 2) atTop (𝓝 0) ↔ NoNontrivialCycle := by
  obtain ⟨μ,h⟩ := common_law
  exact (frequency_test (k:=2) (P:=BareCycle) h colour_two).trans h.bare_zero

end CollatzConjecture.Ceiling.Fork

/-!
# A wrong cycle would force a positive rectangle of twos

Use the accepted simultaneous height bound at the two distinct
external parents of the cycle. The same rectangle works for all
ceilings above the sample bound.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset
open scoped Classical

variable {x y a b N H : ℕ}

theorem keep_inside (p : Inside H x a) (q : Stays H a) : Stays H x := by
  obtain ⟨i,rfl,h⟩ := p
  intro t
  rcases le_total t i with e | e
  · exact h t e
  have v := q (t-i)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel e] at v

theorem transfer_stays (p : Stays H x) (g : Join H x y) : Stays H y := by
  obtain ⟨z,⟨i,rfl,_⟩,q⟩ := g
  exact keep_inside q fun j => by rw [← Function.iterate_add_apply];apply p

theorem path_hit (p : Inside H x a) : reachesTarget a x := by
  obtain ⟨i,e,_⟩ := p
  exact ⟨i,e⟩

theorem closed_eval (m : ¬ reachesTarget x y) (n : ¬ reachesTarget y x)
    (j : Join H x y) (p : Stays H x) : score H x y = colour (Common x y) := by
  have t := transfer_stays p j
  exact score_eq m n (iff_of_true j j.same) (iff_of_true p ⟨H,p⟩) (iff_of_true t ⟨H,t⟩)

theorem no_chain (p : Door a) (q : Door b) (e : a ≠ b)
    (g : reachesTarget a x) (h : reachesTarget b y) : ¬ reachesTarget x y := by
  intro k
  rcases ordered_hits (follows k g) h with f | f
  · exact q.1 (p.next f e)
  exact p.1 (q.next f e.symm)

theorem door_two (p : Door a) (q : Door b) (e : a ≠ b) (s : Join H a b)
    (t : Stays H a) (g : Inside H x a) (h : Inside H y b) : score H x y = 2 := by
  have v := path_hit g
  have w := path_hit h
  have m := no_chain p q e v w
  have n := no_chain q p e.symm w v
  have j := (joins g).trans (s.trans (joins h).symm)
  exact (closed_eval m n j (keep_inside g t)).trans
    ((colour_two _).mpr (p.bare q e s.same v w))

theorem cycle_rectangle (bad : ¬NoNontrivialCycle) :
    ∃ c : ℝ, 0 < c ∧ ∃ B, ∀ N ≥ B, ∃ U V : Finset ℕ,
      U ⊆ Icc 1 N ∧ V ⊆ Icc 1 N ∧ c*(N:ℝ)^2 ≤ ((U ×ˢ V).card:ℝ) ∧
      ∀ H ≥ N, ∀ x ∈ U, ∀ y ∈ V, score H x y = 2 := by
  obtain ⟨a,b,ha,ua,hb,ub,p,q,e,K,s⟩ := two_doors bad
  obtain ⟨d,hD,D,h⟩ := anchor_group ha ua
  obtain ⟨r,hR,R,v⟩ := anchor_group hb ub
  obtain ⟨A,u⟩ := (ancestor_bounded (x:=a) ⟨1,rfl⟩).mpr p.2.bounded
  refine ⟨d*r,mul_pos hD hR,max (max D R) (max K A),fun N hn => ?_⟩
  obtain ⟨U,du,subu,f⟩ := h N (by omega)
  obtain ⟨V,rv,subv,g⟩ := v N (by omega)
  refine ⟨U,V,subu,subv,?_,fun H hH x hx y hy => ?_⟩
  · rw [card_product,Nat.cast_mul,show d*r*(N:ℝ)^2 = (d*N)*(r*N) by ring]
    exact mul_le_mul du rv (by positivity) (Nat.cast_nonneg _)
  exact door_two p q e (s.mono (by omega)) (fun i => (u i).trans (by omega))
    ((f x hx).mono hH) ((g y hy).mono hH)

end CollatzConjecture.Ceiling.Fork

/-!
# The two interior scores isolate the two open steps, already at H=N

At the sample height itself there may be many disconnected pairs.
Discard the outside scores 0 and 3. No calibration constant, height
optimization, size threshold or clock window occurs in the final test.
-/

namespace CollatzConjecture.Ceiling.Fork
open FirstExitPredecessors Finset
open scoped Classical

variable {N H x y : ℕ} {P : ℕ → Prop}

noncomputable def selected (P : ℕ → Prop) (N H : ℕ) :=
  (square N).filter (fun t => P (score H t.1 t.2))

def Diagonal (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B, ∀ N ≥ B, ((selected P N N).card:ℝ) < ε*(N:ℝ)^2

def Uniform (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B, ∀ N ≥ B, ∀ H ≥ N, ((selected P N H).card:ℝ) < ε*(N:ℝ)^2

def Cofinal (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B, ∃ N ≥ B, ∃ H ≥ N, ((selected P N H).card:ℝ) < ε*(N:ℝ)^2

theorem Uniform.diagonal (h : Uniform P) : Diagonal P := by
  intro ε he
  obtain ⟨B,t⟩ := h ε he
  exact ⟨B,fun N hn => t N hn N le_rfl⟩

theorem Diagonal.cofinal (h : Diagonal P) : Cofinal P := by
  intro ε he B
  obtain ⟨A,t⟩ := h ε he
  exact ⟨max A B,le_max_right ..,_,le_rfl,t _ (le_max_left ..)⟩

theorem middle_pending (p0 : ¬P 0) (p3 : ¬P 3) (f : P 1 → NoDivergentOrbit)
    (g : P 2 → NoNontrivialCycle) (hx : 0 < x)
    (m : ¬reachesTarget x y) (n : ¬reachesTarget y x) (t : P (score H x y)) :
    Join H y x ∧ Pending H x := by
  have j : Join H x y := by
    by_contra v
    exact p0 ((zero_score v) ▸ t)
  refine ⟨j.symm,?_⟩
  by_cases b : Stays H x
  · have c := closed_eval m n j b
    have d := closed_score j m n b
    have e : score H x y = 2 := by
      by_contra h
      exact p3 ((show score H x y = 3 by omega) ▸ t)
    have o : One x := Classical.byContradiction fun v =>
      no_other_iff.mpr (g (e ▸ t)) x hx ⟨⟨H,b⟩,v⟩
    have a := (colour_two _).mp (c.symm.trans e)
    exact (target_fork o ((same_one j.same).mp o) m n a.2.2).elim
  exact Or.inl ⟨f ((open_score j m n b) ▸ t) x hx,b⟩

theorem middle_small (p0 : ¬P 0) (p3 : ¬P 3) (f : P 1 → NoDivergentOrbit)
    (g : P 2 → NoNontrivialCycle) : Uniform P := by
  intro ε he
  obtain ⟨B,v⟩ := pending_small _ (half_pos he)
  obtain ⟨D,r⟩ := common_tails _ (half_pos he)
  refine ⟨max B D,fun N hN H hH => ?_⟩
  obtain ⟨E,e,u⟩ := r N ((le_max_right ..).trans hN)
  have s : selected P N H ⊆ pendingPairs N H ∪ E := by
    rintro ⟨x,y⟩ h
    obtain ⟨a,t⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp a
    by_cases q : (x,y) ∈ E
    · exact mem_union_right _ q
    obtain ⟨m,n⟩ := (u _ hx _ hy q D le_rfl D le_rfl).unrelated
    exact mem_union_left _ (mem_filter.mpr
      ⟨a,middle_pending p0 p3 f g (mem_Icc.mp hx).1 m n t⟩)
  have z : ((selected P N H).card:ℝ) ≤ (pendingPairs N H).card+(E.card:ℝ) := by
    exact_mod_cast (card_le_card s).trans (card_union_le ..)
  linarith [v N ((le_max_left ..).trans hN) H hH]

/-- Pull a small value of the score count back into the published theorem. -/
theorem Cofinal.bounded (w : Cofinal P) (h : P 1) : NoDivergentOrbit := by
  apply noDivergentOrbit_iff_short_first_exits.mpr
  intro ε he A
  obtain ⟨D,r⟩ := common_tails _ (half_pos he)
  obtain ⟨N,hn,H,hH,t⟩ := w _ (half_pos he) (max A D)
  refine ⟨N,(le_max_left ..).trans hn,H,hH,?_⟩
  obtain ⟨E,e,u⟩ := r N ((le_max_right ..).trans hn)
  have s : shortExitPairs N H ⊆ selected P N H ∪ E := by
    rintro ⟨x,y⟩ k
    by_cases q : (x,y) ∈ E
    · exact mem_union_right _ q
    obtain ⟨a,j,b⟩ := short_open k
    have hx := sample_bounds a.1
    have hy := sample_bounds a.2.1
    obtain ⟨m,n⟩ := (u _ hx _ hy q D le_rfl D le_rfl).unrelated
    have c := open_score j m n b
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,c.symm ▸ h⟩)
  have z : ((shortExitPairs N H).card:ℝ) ≤ (selected P N H).card+(E.card:ℝ) := by
    exact_mod_cast (card_le_card s).trans (card_union_le ..)
  linarith

theorem Cofinal.cycles (w : Cofinal P) (h : P 2) : NoNontrivialCycle := by
  by_contra bad
  obtain ⟨c,hc,B,r⟩ := cycle_rectangle bad
  obtain ⟨N,hn,H,hH,t⟩ := w c hc B
  obtain ⟨U,V,a,b,k,u⟩ := r N hn
  have sub : U ×ˢ V ⊆ selected P N H := by
    rintro ⟨x,y⟩ p
    obtain ⟨hx,hy⟩ := mem_product.mp p
    have z := u H hH x hx y hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a hx,b hy⟩,z.symm ▸ h⟩
  exact t.not_ge (k.trans (Nat.cast_le.mpr (card_le_card sub)))

theorem diagonal_one : Diagonal (· = 1) ↔ NoDivergentOrbit :=
  ⟨fun h => h.cofinal.bounded rfl,fun f =>
    (middle_small (P:=(· = 1)) (by decide) (by decide) (fun _ => f) (by simp)).diagonal⟩

theorem diagonal_two : Diagonal (· = 2) ↔ NoNontrivialCycle :=
  ⟨fun h => h.cofinal.cycles rfl,fun f =>
    (middle_small (P:=(· = 2)) (by decide) (by decide) (by simp) (fun _ => f)).diagonal⟩

def Middle (j : ℕ) := j = 1 ∨ j = 2

theorem uniform_middle (h : ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1) :
    Uniform Middle := by
  obtain ⟨a,b⟩ := open_steps_of_collatz h
  exact middle_small (by simp [Middle]) (by simp [Middle]) (fun _ => b) (fun _ => a)

theorem collatz_of_cofinal_middle (h : Cofinal Middle) :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1 :=
  collatz_of_open_steps (h.cycles (Or.inr rfl)) (h.bounded (Or.inl rfl))

theorem diagonal_middle : Diagonal Middle ↔
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, collatzStep^[m] n = 1 :=
  ⟨fun w => collatz_of_cofinal_middle w.cofinal,fun h => (uniform_middle h).diagonal⟩

end CollatzConjecture.Ceiling.Fork

/-!
# One relation behind the shared-exit tests

For the odd starts used by FirstExitPredecessors, the differences
between a first crossing inside a finite graph and an eventual shared
candidate are exactly the two initial height restrictions, apart from
an arbitrarily small set of ordered pairs. The relation being measured
is agreement on an unbounded forward orbit.
-/

namespace CollatzConjecture.Ceiling
open FirstExitPredecessors Finset
open scoped Classical

/-- All comparisons hold simultaneously in R, H, X and L.
One exceptional set is chosen for each (J,N). -/
theorem exit_bridge (ε : ℝ) (he : 0 < ε) : ∃ J₀ A : ℕ, ∀ J ≥ J₀, ∃ M : ℕ,
    ∀ N ≥ M, ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(N:ℝ)^2 ∧
    ∀ x y, Sample N x y → (x,y) ∉ E → ∀ R ≥ A, ∀ H ≥ N, ∀ X ≥ A, ∀ L,
      (sharesExitAfterLow R X L x y ↔ sharesExitCandidate X L x y) ∧
      (sharesExitCandidate X L x y ↔ ShareRay x y) ∧
      ((x,y) ∈ shortExitPairs N H ↔ OpenMatch H x y) ∧
      (OpenMatch H x y ↔ sharesExitAfterLow R X L x y ∧
        peak N J x ≤ H ∧ peak N J y ≤ H) := by
  let δ := ε/3
  have hd : 0 < δ := by dsimp [δ];positivity
  obtain ⟨B,h⟩ := common_tails δ hd
  obtain ⟨C,c⟩ := last_exit_matrix δ hd
  obtain ⟨J₀,g⟩ := simultaneous_capture δ hd
  refine ⟨J₀,max B C,fun J hJ => ?_⟩
  obtain ⟨M,q⟩ := g J hJ
  refine ⟨max M B,fun N hN => ?_⟩
  obtain ⟨U,u,f⟩ := h N ((le_max_right ..).trans hN)
  obtain ⟨V,v,e⟩ := q N ((le_max_left ..).trans hN)
  let W := last_errors N C
  have w : (W.card:ℝ) ≤ δ*(N:ℝ)^2 := c N
  refine ⟨U ∪ V ∪ W,?_,fun x y m o R hR H hH X hX L => ?_⟩
  · have a : ((U ∪ V ∪ W).card:ℝ) ≤ (U.card:ℝ)+V.card+W.card := by
      exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    dsimp [δ] at u v w
    linarith
  have mx := sample_bounds m.1
  have my := sample_bounds m.2.1
  have cut := f x mx y my (fun i => o (mem_union_left _ (mem_union_left _ i)))
    R ((le_max_left ..).trans hR) R ((le_max_left ..).trans hR)
  obtain ⟨r,t⟩ := e x y m (fun i => o (mem_union_left _ (mem_union_right _ i))) H hH
  have l : sharesExitCandidate X L x y ↔ ShareRay x y := by
    by_contra z
    exact o (mem_union_right _ (mem_filter.mpr
      ⟨mem_product.mpr ⟨mx,my⟩,X,(le_max_right ..).trans hX,L,z⟩))
  have s : sharesExitAfterLow R X L x y ↔ sharesExitCandidate X L x y :=
    cut.exit
  refine ⟨s,l,t,r.trans ?_⟩
  rw [s,l,Predicted,ShareRay,max_le_iff,and_assoc]

end CollatzConjecture.Ceiling
