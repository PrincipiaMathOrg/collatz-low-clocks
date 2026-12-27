import Collatz.Community.Ledger.ProgressionGate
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
# The fixed-region signed inequality through 2250003

Let b_z be the natural density of starts whose ordinary orbit visits z.
Theorem through_2250003 gives, for every K <= 2250003,

   249614 * targetExcess K b + (b 8)^2 <= 0.

As the density at 8 is strictly positive, this proves the required
strict sign on this finite range, with all heights and all future
dates allowed in the definition of each density.

* diagonal_bound: K <= 3R+3. Pay a low positive balance only with
  two different odd landing labels or a miss. A negative balance
  away from 4 costs a landing for each start. The diagonal yields
  a strict margin when all active labels are certified to reach 1.
* linked_bound: increase the diagonal to a graph of meetings
  through different parents above K, on any certified subset.
* direct_certified: if that graph on the active labels has
  independence number at most L then L*T_K + b_8^2 <= 0.
* reduced_width: disjoint high meetings from the explicit family
  (144t+107,128t+95) meeting at 486t+364 save K/5832 + O(1).
* first_750k: use the kernel certificate in ProgressionGate.
  Matching removes 386 from 250000 on the displayed range.

The family of all fixed lists is equivalent to Collatz by
LocalVisitTests.target_test. The unbounded family is open.
-/

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

def Ready (R H x : ℕ) : Prop :=
  ∀ z ≤ R, reachesTarget z x → Inside H x z

lemma ready_eventually (N R : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ x ∈ Icc 1 N, Ready R H x := by
  refine (eventually_all_finset _).mpr fun x _ => ?_
  have t : ∀ᶠ H : ℕ in atTop, ∀ z ∈ range (R+1), z ∈ path H x ↔ reachesTarget z x :=
    (eventually_all_finset _).mpr fun z _ => reach_eventually x z
  filter_upwards [t] with H h z l p
  exact mem_path.mp ((h z (mem_range.mpr (Nat.lt_succ_of_le l))).mpr p)

def Lands (R x : ℕ) : Prop := ∃ a, Land R a x

def Together (R x y : ℕ) : Prop := ∃ a, Land R a x ∧ Land R a y

lemma lands_hit (l : z ≤ R) (o : Odd z) (p : reachesTarget z x) :
    Lands R x := by
  obtain ⟨a,t,_⟩ := land_before l o p
  exact ⟨a,t⟩

lemma land_one (l : 1 ≤ R) (p : One x) : Lands R x :=
  lands_hit l (by decide) p

lemma landed_one (p : Land R a x) : One x ↔ One a :=
  same_one (same_ancestor (firstOddLanding_some_spec p).2.2)

lemma together_one (p : Together R x y) : One x ↔ One y := by
  obtain ⟨_,h,g⟩ := p
  exact (landed_one h).trans (landed_one g).symm

lemma core_one (p : z ∈ core H x y) : One x ↔ One y :=
  same_one ⟨H,z,mem_core.mp p⟩

lemma odd_shared (c : Ready R H y) (l : u ≤ R) (o : Odd u)
    (p : Inside H x u) (t : Together R x y) : u ∈ core H x y := by
  obtain ⟨a,r,q⟩ := t
  obtain ⟨b,h,g⟩ := land_before l o (path_hit p)
  have f : reachesTarget u a := (h.unique r) ▸ g
  exact mem_core.mpr ⟨p,c u l (follows (firstOddLanding_some_spec q).2.2 f)⟩

lemma before_target (p : Inside H x z) (l : z < x) :
    ∃ u, Inside H x u ∧ collatzStep u = z := by
  obtain ⟨i,rfl,h⟩ := p
  cases i with
  | zero => exact (lt_irrefl x l).elim
  | succ i =>
    exact ⟨_,⟨i,rfl,fun _ hj => h _ (by omega)⟩,(Function.iterate_succ_apply' ..).symm⟩

lemma odd_parent (k : z ≤ 3*R+3) (e : u ≠ v)
    (p : collatzStep u = z) (q : collatzStep v = z) :
    (u ≤ R ∧ Odd u) ∨ (v ≤ R ∧ Odd v) := by
  simp only [collatzStep,Nat.even_iff,Nat.odd_iff] at *
  split at p <;> split at q <;> omega

/-- A positive contribution needs different parents, one of them a small odd.
The two first odd landings cannot be the same. -/
theorem positive_fork (px : Ready R H x) (py : Ready R H y)
    (k : z ≤ 3*R+3) (h : z ≤ H) (lx : z < x) (ly : z < y)
    (g : 0 < net H x y z) :
    (One x ↔ One y) ∧ (Lands R x ∨ Lands R y) ∧ ¬ Together R x y := by
  obtain ⟨m,c⟩ := net_pos h g
  obtain ⟨u,i,p⟩ := before_target (mem_core.mp m).1 lx
  obtain ⟨v,j,q⟩ := before_target (mem_core.mp m).2 ly
  have empty {w} (r : collatzStep w = z) (a : w ∈ core H x y) : False :=
    (card_pos.mpr ⟨w,mem_filter.mpr ⟨a,r⟩⟩).ne' c
  have d : u ≠ v := fun f => empty p (mem_core.mpr ⟨i,f.symm ▸ j⟩)
  refine ⟨core_one m,?_⟩
  rcases odd_parent k d p q with ⟨l,o⟩|⟨l,o⟩
  · exact ⟨Or.inl (lands_hit l o (path_hit i)),fun t => empty p (odd_shared py l o i t)⟩
  refine ⟨Or.inr (lands_hit l o (path_hit j)),fun t => empty q ?_⟩
  rw [core_swap]
  obtain ⟨a,r,s⟩ := t
  exact odd_shared px l o j ⟨a,s,r⟩

lemma normal_vertex (c : Cyclic z) (s : One z) : z = 1 ∨ z = 2 ∨ z = 4 := by
  obtain ⟨p,hp,e⟩ := c
  obtain ⟨i,hi⟩ := s
  have period : Function.IsPeriodicPt collatzStep p z := e
  have hpt : collatzStep^[p*i] z = z := (period.mul_const i).eq
  have hle : i ≤ p*i := Nat.le_mul_of_pos_left i hp
  have a : collatzStep^[p*i] z = collatzStep^[p*i-i] 1 := by
    rw [← hi,← Function.iterate_add_apply,Nat.sub_add_cancel hle]
  rw [hpt] at a
  rw [a]
  exact iterate_one_mem _

lemma missing_one (e : z ≠ 4) (m : z ∈ core H x y)
    (a : u ∈ core H x y) (b : v ∈ core H x y) (d : u ≠ v)
    (p : collatzStep u = z) (q : collatzStep v = z) : ¬ One x := by
  have c : Cyclic z := by
    rcases inside_order (mem_core.mp a).1 (mem_core.mp b).1 with r|r
    · exact same_successor_cycle r d p q
    exact same_successor_cycle r d.symm q p
  intro g
  have t := normal_vertex c ((same_one (same_ancestor (path_hit (mem_core.mp m).1))).mp g)
  exact d (same_low_parent (by omega) p q)

/-- A negative contribution away from 4 means both paths reach another
cycle. Both have a landing because they both visit the small odd parent. -/
theorem negative_fork (k : z ≤ 3*R+3) (h : z ≤ H) (e : z ≠ 4)
    (g : net H x y z < 0) :
    ¬ One x ∧ ¬ One y ∧ Lands R x ∧ Lands R y := by
  have m : z ∈ core H x y := by
    by_contra v
    exact g.ne (net_out h v)
  rw [net,marked m,sub_neg] at g
  have b : 1 < (incoming (core H x y) z).card := by exact_mod_cast g
  obtain ⟨u,hu,v,hv,d⟩ := one_lt_card.mp b
  obtain ⟨i,p⟩ := mem_filter.mp hu
  obtain ⟨j,q⟩ := mem_filter.mp hv
  have t := missing_one e m i j d p q
  refine ⟨t,mt (core_one m).mpr t,?_⟩
  have f {w} (a : w ∈ core H x y) (l : w ≤ R) (o : Odd w) : Lands R x ∧ Lands R y :=
    ⟨lands_hit l o (path_hit (mem_core.mp a).1),lands_hit l o (path_hit (mem_core.mp a).2)⟩
  rcases odd_parent k d p q with ⟨l,o⟩|⟨l,o⟩
  · exact f i l o
  exact f j l o

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

def Miss (x : ℕ) := ¬ One x

def Stray (R x : ℕ) := Miss x ∧ Lands R x

lemma flag_bounds (p : Prop) : 0 ≤ flag p ∧ flag p ≤ 1 := by
  unfold flag
  split <;> norm_num

lemma flag_yes {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
lemma flag_no {p : Prop} (h : ¬p) : flag p = 0 := ite_eq_right h

lemma at_eight (hx : 4 < x) (p : One x) : reachesTarget 8 x := by
  rcases path_eight p with ⟨i,rfl⟩|q
  · have := iterate_one_mem i
    omega
  exact q

def FirstCharge (R x y : ℕ) : Prop :=
  (One x ∧ One y) ∨ (Miss x ∧ Miss y ∧ (Lands R x ∨ Lands R y))

lemma first_charge (h : One x ↔ One y) (a : Lands R x ∨ Lands R y) :
    FirstCharge R x y := by
  by_cases t : One x
  · exact Or.inl ⟨t,h.mp t⟩
  exact Or.inr ⟨t,mt h.mpr t,a⟩

lemma upper_with_diagonal (px : Ready R H x) (py : Ready R H y)
    (k : K ≤ 3*R+3) (h : K ≤ H) (lx : K < x) (ly : K < y)
    {P : Finset ℕ} (p : P ⊆ range (K+1)) :
    (∑ z ∈ P, net H x y z) + flag (Together R x y) ≤ flag (FirstCharge R x y) := by
  have t {z} (m : z ∈ P) : z ≤ K := Nat.le_of_lt_succ (mem_range.mp (p m))
  by_cases a : ∃ z ∈ P, 0 < net H x y z
  · obtain ⟨z,m,g⟩ := a
    have r := t m
    obtain ⟨o,l,d⟩ := positive_fork px py (r.trans k) (r.trans h)
      (r.trans_lt lx) (r.trans_lt ly) g
    rw [flag_no d,add_zero,flag_yes (first_charge o l)]
    exact net_upper _ _ (p.trans (range_mono (Nat.succ_le_succ h)))
  push Not at a
  refine (add_le_of_nonpos_left (sum_nonpos a)).trans ?_
  by_cases d : Together R x y
  · have o := together_one d
    obtain ⟨u,i,_⟩ := d
    rw [flag_yes (first_charge o (Or.inl (show Lands R x from ⟨u,i⟩)))]
    exact (flag_bounds _).2
  rw [flag_no d]
  exact (flag_bounds _).1

lemma lower_charge (k : K ≤ 3*R+3) (h : K ≤ H)
    {Q : Finset ℕ} (q : Q ⊆ (range (K+1)).erase 4) :
    -(∑ z ∈ Q, net H x y z) ≤ flag (Stray R x ∧ Stray R y) := by
  by_cases a : ∃ z ∈ Q, net H x y z < 0
  · obtain ⟨z,m,g⟩ := a
    obtain ⟨e,b⟩ := mem_erase.mp (q m)
    have r := Nat.le_of_lt_succ (mem_range.mp b)
    obtain ⟨o,t,l,u⟩ := negative_fork (r.trans k) (r.trans h) e g
    rw [flag_yes (show Stray R x ∧ Stray R y from ⟨⟨o,l⟩,t,u⟩)]
    exact neg_le.mpr (net_bound x y ((q.trans (erase_subset ..)).trans
      (range_mono (Nat.succ_le_succ h)))).1
  push Not at a
  exact (neg_nonpos.mpr (sum_nonneg a)).trans (flag_bounds _).1

noncomputable def charge (R x y : ℕ) :=
  flag (Stray R x) * flag (Miss y) + flag (Miss x) * flag (Stray R y)

lemma charge_nonneg (R x y : ℕ) : 0 ≤ charge R x y :=
  add_nonneg (mul_nonneg (flag_bounds _).1 (flag_bounds _).1)
    (mul_nonneg (flag_bounds _).1 (flag_bounds _).1)

lemma charge_split (R x y : ℕ) :
    flag (FirstCharge R x y) + flag (Stray R x ∧ Stray R y) =
      flag (One x ∧ One y) + charge R x y := by
  by_cases a : One x <;> by_cases b : One y <;> by_cases c : Lands R x <;>
    by_cases d : Lands R y <;> norm_num [charge,FirstCharge,Stray,Miss,flag,a,b,c,d]

lemma read_eight (px : Ready (R+8) H x) (py : Ready (R+8) H y)
    (lx : 4 < x) (ly : 4 < y) : flag (One x ∧ One y) ≤ mark (core H x y) 8 := by
  by_cases a : One x ∧ One y
  · have c := mem_core.mpr
      ⟨px 8 (by omega) (at_eight lx a.1),py 8 (by omega) (at_eight ly a.2)⟩
    rw [marked c,flag_yes a]
  rw [flag_no a]
  exact (flag_bounds _).1

/-- Two arbitrary subsets of the target list. Later we choose them by
the signs of the *aggregate* visit balances. -/
theorem pair_charge (px : Ready (R+8) H x) (py : Ready (R+8) H y)
    (k : K ≤ 3*R+3) (h : K ≤ H)
    {P Q : Finset ℕ} (p : P ⊆ (range (K+1)).erase 4) (q : Q ⊆ (range (K+1)).erase 4) :
    (∑ z ∈ P, net H x y z) - (∑ z ∈ Q, net H x y z) - mark (core H x y) 8 +
      flag (Together R x y) ≤ charge R x y + 3*(flag (x ≤ K+4) + flag (y ≤ K+4)) := by
  have up : P ⊆ range (K+1) := p.trans (erase_subset ..)
  have dn := lower_charge (x:=x) (y:=y) k h q
  by_cases a : x ≤ K+4 ∨ y ≤ K+4
  · have u := net_upper x y (up.trans (range_mono (Nat.succ_le_succ h)))
    have v := dn.trans (flag_bounds _).2
    have r : 1 ≤ flag (x ≤ K+4) + flag (y ≤ K+4) := by
      rcases a with t|t
      · rw [flag_yes t];exact le_add_of_nonneg_right (flag_bounds _).1
      rw [flag_yes t];exact le_add_of_nonneg_left (flag_bounds _).1
    have m : 0 ≤ mark (core H x y) 8 := (flag_bounds _).1
    linarith [(flag_bounds (Together R x y)).2,charge_nonneg R x y]
  push Not at a
  have r : Ready R H x := fun z l => px z (by omega)
  have s : Ready R H y := fun z l => py z (by omega)
  have u := upper_with_diagonal r s k h (by omega) (by omega) up
  have g := add_le_add u dn
  rw [charge_split] at g
  rw [flag_no (not_le.mpr a.1),flag_no (not_le.mpr a.2)]
  linarith [read_eight px py (by omega) (by omega)]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-- The diagonal of the first-landing square, with missing landings excluded. -/
noncomputable def diagonal (R : ℕ) (w : ℕ → ℝ) : ℝ := ∑ a ∈ range (R+1), w a ^ 2

noncomputable def total (N : ℕ) (P : ℕ → Prop) : ℝ := ∑ x ∈ Icc 1 N, flag (P x)

lemma total_all (N : ℕ) : (∑ _x ∈ Icc 1 N, (1:ℝ)) = N := by simp

lemma total_norm (N : ℕ) (P : ℕ → Prop) : total N P / N = positiveStartsFraction P N := by
  have d : Icc 1 N = Ico 1 (N+1) := by
    ext x
    simp only [mem_Icc,mem_Ico]
    omega
  rw [total,d,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [flag,sum_boole,positiveStartsFraction,add_comm 1]

lemma together_sum (R x y : ℕ) :
    flag (Together R x y) = ∑ a ∈ range (R+1), flag (Land R a x) * flag (Land R a y) := by
  by_cases g : Together R x y
  · rw [flag_yes g]
    obtain ⟨a,p,q⟩ := g
    have m := mem_range.mpr (Nat.lt_succ_of_le (firstOddLanding_some_spec p).1)
    rw [sum_eq_single_of_mem a m,flag_yes p,flag_yes q,one_mul]
    intro b _ h
    rw [flag_no (show ¬Land R b x from fun r => h (r.unique p)),zero_mul]
  rw [flag_no g]
  symm
  refine sum_eq_zero fun a _ => ?_
  by_cases p : Land R a x
  · rw [flag_no (show ¬Land R a y from fun q => g ⟨a,p,q⟩),mul_zero]
  rw [flag_no p,zero_mul]

lemma diagonal_sample (N R : ℕ) :
    (∑ t ∈ square N, flag (Together R t.1 t.2))/(N:ℝ)^2 = diagonal R (cell R N) := by
  simp only [together_sum]
  rw [sum_comm,sum_div,diagonal]
  refine sum_congr rfl fun a _ => ?_
  rw [← square_product (fun x => flag (Land R a x)) (fun x => flag (Land R a x)),
    ← sq,← div_pow]
  exact congrArg (fun r : ℝ => r^2) (total_norm N (Land R a))

lemma total_card (N : ℕ) (P : ℕ → Prop) :
    total N P = ((Icc 1 N).filter P).card := by simp only [total,flag,sum_boole]

lemma total_supported (N K : ℕ) (P : ℕ → Prop) (s : ∀ x, P x → x ≤ K) :
    total N P ≤ K := by
  rw [total_card,Nat.cast_le]
  refine le_trans (b:=(Icc 1 K).card) (card_le_card ?_) (by simp)
  exact fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,s x (mem_filter.mp hx).2⟩

lemma charge_sum (N R : ℕ) :
    (∑ t ∈ square N, charge R t.1 t.2) = 2 * total N (Stray R) * total N Miss := by
  unfold charge total
  rw [sum_add_distrib,← square_product (fun x => flag (Stray R x)) (fun x => flag (Miss x)),
    ← square_product (fun x => flag (Miss x)) (fun x => flag (Stray R x))]
  ring

lemma small_sum (N K : ℕ) :
    (∑ t ∈ square N, 3 * (flag (t.1 ≤ K) + flag (t.2 ≤ K))) ≤ 6 * K * N := by
  let f := fun x => flag (x ≤ K)
  have a := square_product f (fun _ => 1) N
  have b := square_product (fun _ => 1) f N
  simp only [total_all,mul_one,one_mul] at a b
  rw [← mul_sum,sum_add_distrib,← a,← b]
  have h : (∑ i ∈ Icc 1 N, f i) ≤ K := total_supported N K (fun x => x ≤ K) (fun _ h => h)
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)]

lemma signs (S : Finset ℕ) (N H : ℕ) :
    ∃ P ⊆ S, ∃ Q ⊆ S, (∑ z ∈ S, |balanceAt N H z|) = flow N H P - flow N H Q := by
  let p := fun z => 0 ≤ balanceAt N H z
  refine ⟨S.filter p,filter_subset ..,S.filter (fun z => ¬p z),filter_subset ..,?_⟩
  change _ = (∑ z ∈ S.filter p, balanceAt N H z) -
    ∑ z ∈ S.filter (fun z => ¬p z), balanceAt N H z
  rw [← sum_filter_add_sum_filter_not S p,sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun _ h => abs_of_nonneg (mem_filter.mp h).2))
    (sum_congr rfl (fun _ h => abs_of_neg (not_le.mp (mem_filter.mp h).2)))

theorem charge_sample (k : K ≤ 3*R+3) (h : K ≤ H)
    (r : ∀ x ∈ Icc 1 N, Ready (R+8) H x) :
    excess K N H + (∑ t ∈ square N, flag (Together R t.1 t.2)) ≤
      2 * total N (Stray R) * total N Miss + 6 * (K+4:ℕ) * N := by
  obtain ⟨P,p,Q,q,s⟩ := signs ((range (K+1)).erase 4) N H
  rw [excess,s,flow_pairs,flow_pairs,visits_square,← charge_sum]
  refine le_trans ?_ (add_le_add le_rfl (small_sum N (K+4)))
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨a,b⟩ := mem_product.mp ht
  exact pair_charge (r _ a) (r _ b) k h p q

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

noncomputable def weight (R : ℕ) (v : ℕ → ℝ) : ℝ := ∑ a ∈ range (R+1), v a

lemma lands_sum (R x : ℕ) :
    flag (Lands R x) = ∑ a ∈ range (R+1), flag (Land R a x) := by
  by_cases g : Lands R x
  · rw [flag_yes g]
    obtain ⟨a,p⟩ := g
    have m := mem_range.mpr (Nat.lt_succ_of_le (firstOddLanding_some_spec p).1)
    rw [sum_eq_single_of_mem a m,flag_yes p]
    exact fun b _ d => flag_no (fun r => d (r.unique p))
  rw [flag_no g]
  exact (sum_eq_zero (fun a _ => flag_no fun p => g ⟨a,p⟩)).symm

lemma weight_sample (R N : ℕ) : total N (Lands R) / N = weight R (cell R N) := by
  simp only [total,lands_sum]
  rw [sum_comm,sum_div,weight]
  exact sum_congr rfl fun a _ => total_norm N (Land R a)

lemma miss_sample (hn : 0 < N) : total N Miss / N = 1 - densitiesAt N 1 := by
  have t : total N Miss = (N:ℝ) - total N One := by
    conv => rhs; lhs; rw [← total_all N]
    rw [total,total,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : One x <;> simp [Miss,flag,h]
  rw [t,sub_div,div_self (by positivity : (N:ℝ) ≠ 0),total_norm]
  rfl

lemma stray_sample (hr : 1 ≤ R) (N : ℕ) :
    total N (Stray R) / N = weight R (cell R N) - densitiesAt N 1 := by
  have t : total N (Stray R) = total N (Lands R) - total N One := by
    rw [total,total,total,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : One x
    · simp [Stray,Miss,flag,h,land_one hr h]
    simp [Stray,Miss,flag,h]
  rw [t,sub_div,weight_sample,total_norm]
  rfl

theorem finite_diagonal_bound (hr : 1 ≤ R) (k : K ≤ 3*R+3) (hn : 0 < N) :
    targetExcess K (densitiesAt N) + diagonal R (cell R N) ≤
      2 * (weight R (cell R N) - densitiesAt N 1) * (1 - densitiesAt N 1) +
        6 * (K+4:ℕ) / (N:ℝ) := by
  obtain ⟨H,⟨t,r⟩,h⟩ := (((excess_eventually K N).and (ready_eventually N (R+8))).and
    (eventually_ge_atTop K)).exists
  rw [← t,← diagonal_sample,← stray_sample hr N,← miss_sample hn,← add_div]
  refine (div_le_div_of_nonneg_right (charge_sample k h r) (sq_nonneg (N:ℝ))).trans ?_
  apply le_of_eq
  have g : (N:ℝ) ≠ 0 := by positivity
  field_simp

lemma diagonal_limit (c : CellLaw w) (R : ℕ) :
    Tendsto (fun N => diagonal R (cell R N)) atTop (𝓝 (diagonal R (w R))) :=
  tendsto_finsetSum (f:=fun a N => cell R N a ^ 2) (a:=fun a => w R a ^ 2) _
    fun a _ => (c R a).pow 2

lemma weight_limit (c : CellLaw w) (R : ℕ) :
    Tendsto (fun N => weight R (cell R N)) atTop (𝓝 (weight R (w R))) :=
  tendsto_finsetSum (f:=fun a N => cell R N a) (a:=w R) _ fun a _ => c R a

/-- An upper bound for the magnet excess, unconditional in both open steps.
The diagonal term counts coincident first odd landings, not all visits. -/
theorem diagonal_bound (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R) (k : K ≤ 3*R+3) :
    targetExcess K b + diagonal R (w R) ≤
      2 * (weight R (w R) - b 1) * (1 - b 1) := by
  have g : Tendsto (fun N : ℕ => 6 * ((K+4:ℕ):ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := ((((weight_limit c R).sub (p 1)).const_mul 2).mul
    ((p 1).const_sub 1)).add g
  rw [add_zero] at t
  refine le_of_tendsto_of_tendsto ((target_limit p K).add (diagonal_limit c R)) t ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact finite_diagonal_bound hr k hn

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

lemma unit_anchor (p : DensityList b) (ha : 0 < a) (hu : ¬3 ∣ a) : 0 < b a := by
  obtain ⟨c,u,B,r⟩ := anchor_group ha hu
  refine lt_of_lt_of_le u (ge_of_tendsto (p a) ?_)
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with N h g
  obtain ⟨S,hs,t,f⟩ := r N h
  change c ≤ positiveStartsFraction (reachesTarget a) N
  rw [← total_norm,le_div_iff₀ (by positivity : (0:ℝ) < N),total_card]
  exact hs.trans (Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨t hx,path_hit (f x hx)⟩))

lemma same_density (p : DensityList b) : b 8 = b 1 := by
  have cmp (N : ℕ) :
      0 ≤ total N One - total N (reachesTarget 8) ∧
      total N One - total N (reachesTarget 8) ≤ 4 := by
    have low (x : ℕ) : reachesTarget 8 x → One x := fun t => follows t ⟨3,by decide⟩
    constructor
    · refine sub_nonneg.mpr (sum_le_sum fun x _ => ?_)
      by_cases h : reachesTarget 8 x
      · rw [flag_yes h,flag_yes (low x h)]
      rw [flag_no h]
      exact (flag_bounds _).1
    refine le_trans ?_ (total_supported N 4 (fun x => x ≤ 4) (fun _ q => q))
    rw [total,total,← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases h : x ≤ 4
    · rw [flag_yes h]
      exact (sub_le_self _ (flag_bounds _).1).trans (flag_bounds _).2
    rw [flag_no h,sub_nonpos]
    by_cases g : One x
    · rw [flag_yes g,flag_yes (at_eight (by omega) g)]
    rw [flag_no g]
    exact (flag_bounds _).1
  have t := (p 1).sub (p 8)
  have f : Tendsto (fun N : ℕ => (4:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have q : ∀ N : ℕ, 0 ≤ predecessorFraction 1 N - predecessorFraction 8 N ∧
      predecessorFraction 1 N - predecessorFraction 8 N ≤ 4 / N := by
    intro N
    change 0 ≤ positiveStartsFraction One N - positiveStartsFraction (reachesTarget 8) N ∧
      positiveStartsFraction One N - positiveStartsFraction (reachesTarget 8) N ≤ 4 / N
    rw [← total_norm,← total_norm,← sub_div]
    exact ⟨div_nonneg (cmp N).1 (by positivity),div_le_div_of_nonneg_right (cmp N).2 (by positivity)⟩
  have lo : 0 ≤ b 1 - b 8 := ge_of_tendsto t (Eventually.of_forall fun N => (q N).1)
  have hi : b 1 - b 8 ≤ 0 := le_of_tendsto_of_tendsto t f (Eventually.of_forall fun N => (q N).2)
  linarith

lemma one_pos (p : DensityList b) : 0 < b 1 := unit_anchor p (by decide) (by decide)

lemma total_le (N : ℕ) (P : ℕ → Prop) : total N P ≤ N := by
  rw [total_card,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans (by simp)

lemma prob_le (N : ℕ) (P : ℕ → Prop) : positiveStartsFraction P N ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl|h
  · simp [positiveStartsFraction]
  rw [← total_norm,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
  exact total_le N P

lemma mass_bounds (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R) :
    b 1 ≤ weight R (w R) ∧ weight R (w R) ≤ 1 := by
  constructor
  · refine le_of_tendsto_of_tendsto (p 1) (weight_limit c R) ?_
    filter_upwards with N
    exact sub_nonneg.mp ((stray_sample hr N) ▸
      (show 0 ≤ total N (Stray R) / N by rw [total_card];positivity))
  refine le_of_tendsto (weight_limit c R) ?_
  filter_upwards with N
  rw [← weight_sample,total_norm]
  exact prob_le ..

lemma no_odd_ancestor (ox : Odd x) (q : 3 ∣ a) (f : reachesTarget a x) : x = a := by
  obtain ⟨i,rfl⟩ := f
  have back (u : ℕ) (p : 3 ∣ collatzStep u) : 3 ∣ u ∧ Even u := by
    simp only [collatzStep,Nat.even_iff] at *
    split at p <;> omega
  have all : ∀ i : ℕ, 3 ∣ collatzStep^[i] x → i = 0 := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      intro t
      obtain ⟨g,h⟩ := back _ t
      rw [ih g,Function.iterate_zero_apply] at h
      exact (Nat.not_even_iff_odd.mpr ox h).elim
  rw [all i q,Function.iterate_zero_apply]

lemma off_unit (c : CellLaw w) (d : 3 ∣ a) (R : ℕ) : w R a = 0 := by
  obtain ⟨t,h,g⟩ := odd_limit (P:=Land R a) cell_double R (fun _ l => cell_late l)
  have e : w R a = t := tendsto_nhds_unique (c R a) h
  have f : Tendsto (fun N : ℕ => (a:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u : t/2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto g f ?_
    filter_upwards with N
    rw [← total_norm]
    refine div_le_div_of_nonneg_right (total_supported N a _ ?_) (by positivity)
    exact fun _ p => (no_odd_ancestor p.1 d (firstOddLanding_some_spec p.2).2.2).le
  have l : 0 ≤ t := by
    refine ge_of_tendsto h ?_
    filter_upwards with N
    unfold positiveStartsFraction
    positivity
  linarith

def active (R : ℕ) : Finset ℕ :=
  (range (R+1)).filter fun a => a % 2 = 1 ∧ ¬3 ∣ a

lemma off_support (c : CellLaw w) (l : a ∈ range (R+1)) (h : a ∉ active R) :
    w R a = 0 := by
  by_cases d : 3 ∣ a
  · exact off_unit c d R
  have n : ∀ x, ¬Land R a x := fun _ p => h (mem_filter.mpr
    ⟨l,Nat.odd_iff.mp (firstOddLanding_some_spec p).2.1,d⟩)
  have empty (N : ℕ) : cell R N a = 0 := by
    rw [cell,← total_norm,total,sum_eq_zero (fun x _ => flag_no (n x)),zero_div]
  exact tendsto_nhds_unique (c R a) (tendsto_const_nhds.congr fun N => (empty N).symm)

lemma weight_active (c : CellLaw w) (R : ℕ) :
    weight R (w R) = ∑ a ∈ active R, w R a :=
  (sum_subset (filter_subset ..) fun _ l h => off_support c l h).symm

lemma diagonal_active (c : CellLaw w) (R : ℕ) :
    diagonal R (w R) = ∑ a ∈ active R, w R a ^ 2 := by
  symm
  exact sum_subset (filter_subset ..) fun _ l h => by rw [off_support c l h]; norm_num

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {G : Finset ℕ}

lemma cell_nonneg (c : CellLaw w) (R a : ℕ) : 0 ≤ w R a := by
  refine ge_of_tendsto (c R a) ?_
  filter_upwards with N
  unfold cell positiveStartsFraction
  positivity

lemma good_sample (hr : 1 ≤ R) (N : ℕ) :
    (∑ a ∈ (range (R+1)).filter One, cell R N a) = densitiesAt N 1 := by
  have f (x : ℕ) : flag (One x) =
      ∑ a ∈ (range (R+1)).filter One, flag (Land R a x) := by
    by_cases h : One x
    · obtain ⟨a,p⟩ := land_one hr h
      have m : a ∈ (range (R+1)).filter One :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (firstOddLanding_some_spec p).1),
          (landed_one p).mp h⟩
      rw [sum_eq_single_of_mem a m,flag_yes h,flag_yes p]
      exact fun _ _ g => flag_no fun t => g (t.unique p)
    rw [flag_no h]
    symm
    exact sum_eq_zero fun _ m => flag_no fun t => h ((landed_one t).mpr (mem_filter.mp m).2)
  change _ = positiveStartsFraction One N
  rw [← total_norm,total]
  simp only [f]
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun a _ => (total_norm N (Land R a)).symm

lemma good_weight (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R) :
    (∑ a ∈ (active R).filter One, w R a) = b 1 := by
  have s : (active R).filter One ⊆ (range (R+1)).filter One :=
    filter_subset_filter _ (filter_subset ..)
  rw [sum_subset s (fun a l h => off_support c (mem_filter.mp l).1
    (fun t => h (mem_filter.mpr ⟨t,(mem_filter.mp l).2⟩)))]
  exact tendsto_nhds_unique
    (tendsto_finsetSum (f:=fun a N => cell R N a) _ fun a _ => c R a)
    ((p 1).congr fun N => (good_sample hr N).symm)

lemma credit (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R)
    (s : G ⊆ active R) (g : ∀ a ∈ G, One a) :
    ∑ a ∈ G, w R a ≤ b 1 := by
  rw [← good_weight p c hr]
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_filter.mpr ⟨s hx,g x hx⟩) (fun _ _ _ => cell_nonneg c ..)

theorem partial_certificate (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R)
    (k : K ≤ 3*R+3) (s : G ⊆ active R) (g : ∀ a ∈ G, One a) :
    targetExcess K b + diagonal R (w R) ≤
      2 * (weight R (w R) - ∑ a ∈ G, w R a) * (1 - ∑ a ∈ G, w R a) := by
  have q := credit p c hr s g
  obtain ⟨l,r⟩ := mass_bounds p c hr
  refine (diagonal_bound p c hr k).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left q _) (by norm_num))
    (sub_le_sub_left q _) (sub_nonneg.mpr (l.trans r))
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (q.trans l)))

/-- Only the odd units can receive nonzero limiting weight. -/
lemma margin (c : CellLaw w) (R : ℕ) :
    weight R (w R) ^ 2 ≤ ((active R).card:ℝ) * diagonal R (w R) := by
  rw [weight_active c, diagonal_active c]
  simpa using sum_mul_sq_le_sq_mul_sq (active R) (fun _ => (1:ℝ)) (w R)

lemma diagonal_pos (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R) :
    0 < diagonal R (w R) := by
  have h := (one_pos p).trans_le (mass_bounds p c hr).1
  by_contra! a
  exact (not_lt.mpr ((margin c R).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) a))) (sq_pos_of_pos h)

def Certified (R : ℕ) : Prop := ∀ a ∈ active R, One a

lemma full_weight (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R)
    (g : Certified R) : weight R (w R) = b 1 :=
  le_antisymm ((weight_active c R).le.trans (credit p c hr (Subset.refl _) g))
    (mass_bounds p c hr).1

theorem certified_strict (p : DensityList b) (hr : 1 ≤ R) (k : K ≤ 3*R+3)
    (g : Certified R) : targetExcess K b < 0 := by
  obtain ⟨w,c⟩ := has_cell_law
  have e := diagonal_bound p c hr k
  rw [full_weight p c hr g,sub_self,mul_zero,zero_mul] at e
  linarith [diagonal_pos p c hr]

/-- A relative upper bound involving only a finite unit count and the
reference density. It needs no knowledge of the numerical cell weights. -/
theorem certified_margin (p : DensityList b) (hr : 1 ≤ R) (k : K ≤ 3*R+3)
    (g : Certified R) :
    ((active R).card:ℝ) * targetExcess K b + b 8 ^ 2 ≤ 0 := by
  obtain ⟨w,c⟩ := has_cell_law
  have e := diagonal_bound p c hr k
  have m := margin c R
  rw [full_weight p c hr g,sub_self,mul_zero,zero_mul] at e
  rw [full_weight p c hr g] at m
  rw [same_density p]
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (active R).card)]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

lemma with_extra {W α D m : ℝ} (l : 0 < m) (q : W^2 ≤ m*D) :
    (W+α)^2 ≤ (m+1)*(D+α^2) := by
  apply le_of_mul_le_mul_left _ l
  linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ m+1 by positivity),
    sq_nonneg (W-m*α)]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

def raised (x : ℕ) := 4*x+1

lemma raised_odd (x : ℕ) : Odd (raised x) := ⟨2*x,by unfold raised;omega⟩

lemma raised_path (x : ℕ) : collatzStep^[2] (raised x) = entrance x := by
  have b : collatzStep (raised x) = 3*raised x+1 := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr (raised_odd x))]
  rw [Function.iterate_succ_apply',Function.iterate_one,b]
  have t : 3*raised x+1 = 2*entrance x := by unfold raised entrance;omega
  rw [t]
  simp [collatzStep]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A cross term between distinct landing labels

The paths go to different parents of a common vertex above the
target list. If a positive contribution occurs on the list, both
parents must belong to both paths. The negative contribution is
then already spent above the list, even if a label is cyclic.
-/

def HighBridge (K a b : ℕ) : Prop :=
  ∃ m u v, K < m ∧ u ≠ v ∧ collatzStep u = m ∧ collatzStep v = m ∧
    reachesTarget u a ∧ reachesTarget v b

def Linked (K a b : ℕ) : Prop := a=b ∨ HighBridge K a b

variable {b : ℕ}

lemma bridge_flip (g : HighBridge K a b) : HighBridge K b a := by
  obtain ⟨m,u,v,l,d,h,q,i,j⟩ := g
  exact ⟨m,v,u,l,d.symm,q,h,j,i⟩

lemma linked_comm (K a b : ℕ) : Linked K a b ↔ Linked K b a :=
  or_congr eq_comm ⟨bridge_flip,bridge_flip⟩

lemma step_skip (p : Inside H u z) : u=z ∨ Inside H (collatzStep u) z := by
  obtain ⟨i,rfl,h⟩ := p
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    right
    refine ⟨i,Function.iterate_succ_apply .. |>.symm,fun j l => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact h _ (by omega)

lemma parent_in_common (c : m ∈ core H x y) (r : Inside H x u) (f : collatzStep u = m)
    (l : z ≤ H) (h : z ≠ m) (t : 0 < net H x y z) :
    u ∈ core H x y := by
  obtain ⟨a,d⟩ := Frontier.net_pos l t
  rcases inside_order (mem_core.mp a).1 r with q|q
  · exact core_next a q
  rcases step_skip q with rfl|e
  · exact a
  rw [f] at e
  exact ((from_earlier c e h.symm).ne' d).elim

lemma negate_bridge (l : z ≤ H) (d : z ≠ m) (p : m ≤ H) (g : 0 < net H x y z)
    (e : u ≠ v) (f : collatzStep u = m) (t : collatzStep v = m)
    (a : Inside H x u) (b : Inside H y v) :
    net H x y m = -1 := by
  have c : m ∈ core H x y := mem_core.mpr
    ⟨a.trans (f ▸ Inside.step (inside_end a) (f.symm ▸ p)),
     b.trans (t ▸ Inside.step (inside_end b) (t.symm ▸ p))⟩
  have i := parent_in_common c a f l d g
  have j : v ∈ core H x y := by
    rw [core_swap] at c ⊢
    exact parent_in_common c b t l d (by simpa only [net,core_swap H y x] using g)
  have w : 1 < (incoming (core H x y) m).card :=
    one_lt_card.mpr ⟨u,mem_filter.mpr ⟨i,f⟩,v,mem_filter.mpr ⟨j,t⟩,e⟩
  have q : (incoming (core H x y) m).card = 2 := le_antisymm (incoming_le ..) w
  rw [net,marked c,q]
  norm_num

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {b : ℕ}

lemma lifted_bridge (l : Land R a x) (r : Land R b y) (g : HighBridge K a b) :
    ∀ᶠ H : ℕ in atTop, ∃ m u v, K < m ∧ m ≤ H ∧ u ≠ v ∧
      collatzStep u = m ∧ collatzStep v = m ∧ Inside H x u ∧ Inside H y v := by
  obtain ⟨m,u,v,f,t,i,j,a',b'⟩ := g
  filter_upwards [reach_eventually x u,reach_eventually y v,eventually_ge_atTop m] with H xu yv c
  exact ⟨m,u,v,f,c,t,i,j,mem_path.mp (xu.mpr
    (follows (firstOddLanding_some_spec l).2.2 a')),mem_path.mp (yv.mpr
    (follows (firstOddLanding_some_spec r).2.2 b'))⟩

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A graph on the actual first landing labels
-/

variable {S : Finset ℕ}

noncomputable def linkRow (K : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) :=
  ∑ b ∈ S, flag (Linked K a b)*w b

noncomputable def linkSum (K : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ a ∈ S, w a*linkRow K S w a

def JoinedLabels (K R : ℕ) (S : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, Land R a x ∧ Land R b y ∧ Linked K a b

lemma joined_sum (K R : ℕ) (S : Finset ℕ) (x y : ℕ) :
    flag (JoinedLabels K R S x y) =
      ∑ a ∈ S, ∑ b ∈ S, flag (Linked K a b)*(flag (Land R a x)*flag (Land R b y)) := by
  by_cases g : JoinedLabels K R S x y
  · rw [flag_yes g]
    obtain ⟨a,ma,b,mb,f,t,v⟩ := g
    rw [sum_eq_single_of_mem a ma,sum_eq_single_of_mem b mb,flag_yes f,flag_yes t,
      flag_yes v,one_mul,one_mul]
    · intro c _ h
      rw [flag_no (show ¬Land R c y from fun r => h (r.unique t)),mul_zero,mul_zero]
    intro c _ h
    simp [flag_no (show ¬Land R c x from fun r => h (r.unique f))]
  rw [flag_no g]
  symm
  refine sum_eq_zero fun a ma => sum_eq_zero fun b mb => ?_
  by_cases f : Land R a x
  · by_cases t : Land R b y
    · rw [flag_no (show ¬ Linked K a b from fun v => g ⟨a,ma,b,mb,f,t,v⟩),zero_mul]
    rw [flag_no t,mul_zero,mul_zero]
  rw [flag_no f,zero_mul,mul_zero]

lemma joined_sample (K R N : ℕ) (S : Finset ℕ) :
    (∑ t ∈ square N, flag (JoinedLabels K R S t.1 t.2))/(N:ℝ)^2 = linkSum K S (cell R N) := by
  simp only [joined_sum]
  rw [sum_comm,sum_div,linkSum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_div,linkRow,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum,← square_product (fun x => flag (Land R a x)) (fun x => flag (Land R b x))]
  have f : cell R N a = total N (Land R a) / N := (total_norm N (Land R a)).symm
  have t : cell R N b = total N (Land R b) / N := (total_norm N (Land R b)).symm
  rw [f,t,total,total]
  ring

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A weighted independence bound on the landing graph

Choose a label of minimum neighbourhood mass. Pay for that
whole neighbourhood, discard it, and induct. This is the
looped complement form of the Motzkin-Straus bound.
-/

def FreeSet (K : ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, Linked K a b → a=b

def Width (K : ℕ) (S : Finset ℕ) (L : ℕ) :=
  ∀ U ⊆ S, FreeSet K U → U.card ≤ L

variable {S U : Finset ℕ} {w : ℕ → ℝ}

lemma width_next (g : Width K S (L+1)) (h : a ∈ S) :
    Width K (S.filter fun i => ¬Linked K a i) L := by
  intro V p v
  have b (x) (l : x ∈ V) := mem_filter.mp (p l)
  have f : a ∉ V := fun t => (b _ t).2 (Or.inl rfl)
  have r : FreeSet K (insert a V) := by
    intro x hx y hy d
    rcases mem_insert.mp hx with rfl|e <;> rcases mem_insert.mp hy with rfl|z
    · rfl
    · exact ((b _ z).2 d).elim
    · exact ((b _ e).2 ((linked_comm ..).mp d)).elim
    exact v _ e _ z d
  have c := g _ (insert_subset h (p.trans (filter_subset ..))) r
  rwa [card_insert_of_notMem f,Nat.succ_le_succ_iff] at c

lemma row_mono (z : ∀ i, 0 ≤ w i) (h : U ⊆ S) (K a : ℕ) :
    linkRow K U w a ≤ linkRow K S w a :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => mul_nonneg (flag_bounds _).1 (z i))

lemma link_nonneg (z : ∀ i, 0 ≤ w i) (K : ℕ) (S : Finset ℕ) :
    0 ≤ linkSum K S w :=
  sum_nonneg fun i _ => mul_nonneg (z i)
    (sum_nonneg fun j _ => mul_nonneg (flag_bounds _).1 (z j))

lemma row_weight (K : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) :
    linkRow K S w a = ∑ i ∈ S.filter (Linked K a), w i := by
  rw [linkRow,sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : Linked K a i <;> simp [h,flag]

lemma neighbourhood_cost (z : ∀ i, 0 ≤ w i)
    (h : ∀ i ∈ S, linkRow K S w a ≤ linkRow K S w i) :
    (linkRow K S w a)^2 + linkSum K (S.filter fun i => ¬Linked K a i) w ≤ linkSum K S w := by
  rw [linkSum,linkSum,← sum_filter_add_sum_filter_not S (Linked K a)]
  refine add_le_add ?_ (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (row_mono z (filter_subset ..) K i) (z i))
  refine le_trans ?_ (sum_le_sum fun i (m : i ∈ S.filter (Linked K a)) =>
    mul_le_mul_of_nonneg_left (h i (mem_filter.mp m).1) (z i))
  rw [← sum_mul,← row_weight,sq]

theorem width_bound (z : ∀ i, 0 ≤ w i) (g : Width K S L) :
    (∑ i ∈ S, w i)^2 ≤ (L:ℝ) * linkSum K S w := by
  induction L generalizing S with
  | zero =>
    have t : S = ∅ := by
      by_contra v
      obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr v
      have c : FreeSet K {i} := by
        intro a ha b hb _
        exact (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm
      simpa using g {i} (singleton_subset_iff.mpr m) c
    simp [t]
  | succ L ih =>
    rcases S.eq_empty_or_nonempty with rfl|u
    · simp [linkSum]
    obtain ⟨a,h,v⟩ := exists_min_image S (linkRow K S w) u
    have d := ih (width_next g h)
    have r := neighbourhood_cost z v
    have t := mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ L+1 by positivity)
    rw [← sum_filter_add_sum_filter_not S (Linked K a) w,← row_weight,Nat.cast_succ]
    refine le_trans ?_ t
    rw [add_comm (linkRow K S w a),add_comm ((linkRow K S w a)^2)]
    rcases Nat.eq_zero_or_pos L with rfl|e
    · rw [Nat.cast_zero,zero_mul] at d
      have u' := sq_eq_zero_iff.mp (le_antisymm d (sq_nonneg _))
      rw [u',zero_add,Nat.cast_zero,zero_add,one_mul]
      exact le_add_of_nonneg_left (link_nonneg z ..)
    exact with_extra (by positivity) d

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {w : ℕ → ℕ → ℝ}

theorem link_limit (c : CellLaw w) (K R : ℕ) (S : Finset ℕ) :
    Tendsto (fun n => linkSum K S (cell R n)) atTop (𝓝 (linkSum K S (w R))) := by
  unfold linkSum linkRow
  refine tendsto_finsetSum _ fun a _ => (c R a).mul ?_
  exact tendsto_finsetSum _ fun i _ => (c R i).const_mul _

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A smaller denominator from the graph of labelled high meetings
-/

variable {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

theorem graph_square (c : CellLaw w) (g : Width K (active R) L) :
    weight R (w R)^2 ≤ (L:ℝ) * linkSum K (active R) (w R) := by
  rw [weight_active c]
  exact width_bound (cell_nonneg c R) g

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

/-- Only put labels with a proof of return in the meeting graph.
This direct argument does not require the remote-escape law. -/
theorem linked_charge (k4 : 4 ≤ K) (k : K ≤ 3*R+3)
    (o : ∀ a ∈ S, One a) (x y : ℕ) :
    ∀ᶠ H : ℕ in atTop, Ready (R+8) H x → Ready (R+8) H y → K ≤ H →
      ∀ P ⊆ (range (K+1)).erase 4, ∀ Q ⊆ (range (K+1)).erase 4,
      (∑ z ∈ P, net H x y z) - (∑ z ∈ Q, net H x y z) - mark (core H x y) 8 +
        flag (JoinedLabels K R S x y) ≤
        charge R x y + 3*(flag (x ≤ K+4) + flag (y ≤ K+4)) := by
  by_cases a : flag (JoinedLabels K R S x y) ≤ flag (Together R x y)
  · filter_upwards with H px py h P p Q q
    linarith only [a,pair_charge px py k h p q]
  have z : JoinedLabels K R S x y := by
    by_contra v
    exact a ((flag_no v).trans_le (flag_bounds _).1)
  have f : ¬Together R x y :=
    fun v => a ((flag_bounds _).2.trans_eq (flag_yes v).symm)
  rw [flag_yes z]
  obtain ⟨i,u,j,v,b,d,l⟩ := z
  have g : HighBridge K i j := l.resolve_left (by rintro rfl;exact f ⟨i,b,d⟩)
  have ox := (landed_one b).mpr (o _ u)
  have oy := (landed_one d).mpr (o _ v)
  filter_upwards [lifted_bridge b d g] with H w px py h P p Q q
  obtain ⟨m,u,v,mk,mh,e,i',j',ui,vi⟩ := w
  have t : ∑ z ∈ P, net H x y z ≤ 0 := by
    refine sum_nonpos fun z r => not_lt.mp fun y => ?_
    have lz := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp (p r)).2)
    have s := negate_bridge (lz.trans h) (by omega : z≠m) mh y e i' j' ui vi
    exact (negative_fork (R:=m) (by omega) mh (by omega) (by rw [s];norm_num :
      net H x _ m < 0)).1 ox
  have n := lower_charge (x:=x) (y:=y) k h q
  rw [flag_no (show ¬(Stray R x ∧ Stray R y) from fun r => r.1.1 ox)] at n
  have r : 1 ≤ mark (core H x y) 8 + (flag (x ≤ K+4) + flag (y ≤ K+4)) := by
    have d : 0 ≤ mark (core H x y) 8 := (flag_bounds _).1
    have c := (flag_bounds (x ≤ K+4)).1
    have b := (flag_bounds (y ≤ K+4)).1
    by_cases small : x ≤ K+4 ∨ y ≤ K+4
    · rcases small with s|s <;> linarith [flag_yes s]
    push Not at small
    have s := read_eight px py (by omega) (by omega)
    rw [flag_yes (And.intro ox oy)] at s
    linarith only [c,b,s]
  linarith only [r,n,t,charge_nonneg R x y,(flag_bounds (x ≤ K+4)).1,(flag_bounds (y ≤ K+4)).1]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {b : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

lemma linked_total (k4 : 4 ≤ K) (k : K ≤ 3*R+3)
    (o : ∀ a ∈ S, One a) (N : ℕ) :
    ∀ᶠ H : ℕ in atTop,
    excess K N H + (∑ t ∈ square N, flag (JoinedLabels K R S t.1 t.2)) ≤
      2 * total N (Stray R) * total N Miss + 6 * (K+4:ℕ) * N := by
  have v := (eventually_all_finset (square N)).mpr fun t _ => linked_charge k4 k o t.1 t.2
  filter_upwards [ready_eventually N (R+8),eventually_ge_atTop K,v] with H a h g
  obtain ⟨P,p,Q,q,s⟩ := signs ((range (K+1)).erase 4) N H
  rw [excess,s,flow_pairs,flow_pairs,visits_square,← charge_sum]
  refine le_trans ?_ (add_le_add le_rfl (small_sum N (K+4)))
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨f,b⟩ := mem_product.mp ht
  exact g t ht (a _ f) (a _ b) h P p Q q

theorem finite_linked (hr : 1 ≤ R) (k4 : 4 ≤ K) (k : K ≤ 3*R+3)
    (o : ∀ a ∈ S, One a) (hn : 0 < N) :
    targetExcess K (densitiesAt N) + linkSum K S (cell R N) ≤
      2 * (weight R (cell R N) - densitiesAt N 1) * (1 - densitiesAt N 1) +
        6 * (K+4:ℕ) / (N:ℝ) := by
  obtain ⟨H,t,z⟩ := ((excess_eventually K N).and (linked_total k4 k o N)).exists
  rw [← t,← joined_sample K R N S,← stray_sample hr N,← miss_sample hn,← add_div]
  refine (div_le_div_of_nonneg_right z (sq_nonneg (N:ℝ))).trans ?_
  apply le_of_eq
  have g : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem linked_bound (p : DensityList b) (c : CellLaw w) (hr : 1 ≤ R)
    (k4 : 4 ≤ K) (k : K ≤ 3*R+3) (o : ∀ a ∈ S, One a) :
    targetExcess K b + linkSum K S (w R) ≤
      2 * (weight R (w R) - b 1) * (1 - b 1) := by
  have g : Tendsto (fun N : ℕ => 6 * ((K+4:ℕ):ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := ((((weight_limit c R).sub (p 1)).const_mul 2).mul
    ((p 1).const_sub 1)).add g
  rw [add_zero] at t
  refine le_of_tendsto_of_tendsto ((target_limit p K).add (link_limit c K R S)) t ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact finite_linked hr k4 k o hn

theorem direct_certified (p : DensityList b) (k4 : 4 ≤ K) (r : 1 ≤ R) (k : K ≤ 3*R+3)
    (o : Certified R) (g : Width K (active R) L) :
    (L:ℝ) * targetExcess K b + (b 8)^2 ≤ 0 := by
  obtain ⟨w,c⟩ := has_cell_law
  have t := linked_bound p c r k4 k o
  have q := graph_square c g
  rw [full_weight p c r o,sub_self,mul_zero,zero_mul] at t
  rw [full_weight p c r o] at q
  rw [same_density p]
  linarith only [q,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) L)]

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

lemma active_count (R : ℕ) : (active R).card ≤ ((R+5)/6+(R+1)/6) := by
  have sup {a : ℕ} (h : a ∈ active R) : a ≤ R ∧ (a % 6 = 1 ∨ a % 6 = 5) := by
    obtain ⟨l,u,v⟩ := mem_filter.mp h
    rw [mem_range] at l
    omega
  rw [← card_range (((R+5)/6+(R+1)/6))]
  refine card_le_card_of_injOn (fun a => a/3) (fun a ha => ?_) ?_
  · have := sup ha
    apply mem_range.mpr
    dsimp
    omega
  intro a ha b hb e
  have := sup ha
  have := sup hb
  dsimp at e
  omega

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

def branches (K : ℕ) := (K+14)/18 + (K+2)/18

lemma parents_count (K : ℕ) : (active ((K-1)/3)).card ≤ branches K := by
  refine (active_count _).trans ?_
  unfold branches
  omega

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## A family of disjoint edges

For t=0 the endpoints are 107 and 95. At the higher end of the
two arms, 121 and 728 have common ordinary successor 364.
The proof of the edge reads only the displayed finite paths.
-/

def leftLabel (t : ℕ) := 144*t+107
def rightLabel (t : ℕ) := 128*t+95
def upperOdd (t : ℕ) := 162*t+121
def upperTarget (t : ℕ) := 486*t+364

lemma label_left_path (t : ℕ) : reachesTarget (upperOdd t) (leftLabel t) := by
  refine ⟨3 + odds 3 (leftLabel t),?_⟩
  have a : T (144*t+107) = 216*t+161 := by
    have := T_odd (show Odd (144*t+107) by rw [Nat.odd_iff];omega)
    omega
  have b : T (216*t+161) = 2*upperOdd t := by
    have := T_odd (show Odd (216*t+161) by rw [Nat.odd_iff];omega)
    unfold upperOdd
    omega
  rw [actual_time]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,leftLabel,a,b,T_even]

lemma label_right_path (t : ℕ) : reachesTarget (entrance (upperOdd t)) (rightLabel t) := by
  refine follows (show reachesTarget (raised (upperOdd t)) (rightLabel t) from ?_)
    ⟨2,raised_path _⟩
  refine ⟨4 + odds 4 (rightLabel t),?_⟩
  have a : T (128*t+95) = 192*t+143 := by
    have := T_odd (show Odd (128*t+95) by rw [Nat.odd_iff];omega)
    omega
  have b : T (192*t+143) = 288*t+215 := by
    have := T_odd (show Odd (192*t+143) by rw [Nat.odd_iff];omega)
    omega
  have c : T (288*t+215) = 432*t+323 := by
    have := T_odd (show Odd (288*t+215) by rw [Nat.odd_iff];omega)
    omega
  have d : T (432*t+323) = raised (upperOdd t) := by
    have := T_odd (show Odd (432*t+323) by rw [Nat.odd_iff];omega)
    unfold raised upperOdd
    omega
  rw [actual_time]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,rightLabel,a,b,c,d]

theorem family_bridge (h : K < upperTarget t) :
    HighBridge K (leftLabel t) (rightLabel t) := by
  have o : Odd (upperOdd t) := by rw [Nat.odd_iff];unfold upperOdd;omega
  have a : collatzStep (upperOdd t) = upperTarget t := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o)]
    unfold upperTarget upperOdd
    omega
  exact ⟨_,_,_,h,by unfold entrance upperOdd;omega,a,(entrance_step o).trans a,
    label_left_path t,label_right_path t⟩

def rowIndex (j : ℕ) := j + j/2
def rowCount (n : ℕ) := n - n/3
def rowSet (K R : ℕ) :=
  Ico (rowCount ((K+122)/486)) (rowCount ((R+37)/144))

lemma row_condition : j ∈ rowSet K R ↔
    K < upperTarget (rowIndex j) ∧ leftLabel (rowIndex j) ≤ R := by
  rw [rowSet,mem_Ico]
  unfold upperTarget leftLabel rowCount rowIndex
  omega

lemma label_active (m : j ∈ rowSet K R) :
    leftLabel (rowIndex j) ∈ active R ∧ rightLabel (rowIndex j) ∈ active R := by
  have v := (row_condition.mp m).2
  simp only [active,mem_filter,mem_range]
  unfold leftLabel rightLabel rowIndex at *
  omega

theorem row_edge (m : j ∈ rowSet K R) :
    Linked K (leftLabel (rowIndex j)) (rightLabel (rowIndex j)) :=
  Or.inr (family_bridge (row_condition.mp m).1)

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

/-!
## Count the matching without a graph search

Each independent set omits a separate endpoint of each edge.
The resulting denominator is smaller for all large K.
-/

def lostEndpoint (U : Finset ℕ) (j : ℕ) :=
  if leftLabel (rowIndex j) ∈ U then rightLabel (rowIndex j) else leftLabel (rowIndex j)

lemma endpoint_injective (U : Finset ℕ) : Function.Injective (lostEndpoint U) := by
  intro i j h
  unfold lostEndpoint at h
  split_ifs at h <;> simp only [leftLabel,rightLabel,rowIndex] at h <;> omega

lemma deleted_edges {U : Finset ℕ} (p : U ⊆ active R) (v : FreeSet K U) :
    (rowSet K R).card ≤ (active R).card - U.card := by
  rw [← card_sdiff_of_subset p]
  refine card_le_card_of_injOn (lostEndpoint U) ?_ (endpoint_injective U).injOn
  intro j hj
  obtain ⟨l,r⟩ := label_active hj
  have g : leftLabel (rowIndex j) ≠ rightLabel (rowIndex j) := by
    unfold leftLabel rightLabel
    omega
  unfold lostEndpoint
  split
  · rename_i h
    exact mem_sdiff.mpr ⟨r,fun x => g (v _ h _ x (row_edge hj))⟩
  rename_i h
  exact mem_sdiff.mpr ⟨l,h⟩

def saving (K : ℕ) :=
  rowCount (((K-1)/3+37)/144) - rowCount ((K+122)/486)

def reduced (K : ℕ) := branches K - saving K

lemma saving_count (K : ℕ) : (rowSet K ((K-1)/3)).card = saving K := by
  rw [rowSet,Nat.card_Ico,saving]

theorem reduced_width (K : ℕ) : Width K (active ((K-1)/3)) (reduced K) := by
  intro U p v
  have t := deleted_edges p v
  rw [saving_count] at t
  have h := parents_count K
  have q := card_le_card p
  unfold reduced
  omega

theorem saving_error (k : 4 ≤ K) :
    K ≤ 5832*saving K + 11664 ∧ 5832*saving K ≤ K + 11664 := by
  unfold saving rowCount
  omega

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

lemma excess_mono_list (b : ℕ → ℝ) : Monotone fun K => targetExcess K b := by
  intro i j l
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg
    (erase_subset_erase 4 (range_mono (Nat.succ_le_succ l))) (fun _ _ _ => abs_nonneg _)) le_rfl

end CollatzConjecture.Ceiling.CertifiedTargetMargin

namespace CollatzConjecture.Ceiling.CertifiedTargetMargin
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier NeighbourSlopeWalk ProgressionGate
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r d p : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {U k V W : ℕ}

variable {F A : ℝ} {w : ℕ → ℕ} {Y : Finset ℕ}

variable {f : ℕ → ℕ} {a₁ a₂ : ℕ}

open Fork Frontier

variable {b : ℕ → ℝ}

theorem first_750k : Certified 750000 := by
  intro x h
  obtain ⟨m,o,_⟩ := mem_filter.mp h
  rw [mem_range] at m
  exact batch_home x (by omega) (by omega)

theorem through_2250003 (p : DensityList b) (l : K ≤ 2250003) :
    249614*targetExcess K b + b 8 ^ 2 ≤ 0 := by
  have g : Width 2250003 (active 750000) 249614 := by
    have r := reduced_width 2250003
    rw [show reduced 2250003=249614 by decide] at r
    exact r
  have h := direct_certified p (by decide : 4 ≤ 2250003) (by decide : 1 ≤ 750000)
    (by decide) first_750k g
  have a : (249614:ℝ)*targetExcess 2250003 b + b 8 ^ 2 ≤ 0 := by exact_mod_cast h
  have v : targetExcess K b ≤ targetExcess 2250003 b := excess_mono_list b l
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 249614)) _) a

theorem checked_negative (p : DensityList b) (l : K ≤ 2250003) :
    targetExcess K b < 0 :=
  certified_strict p (by decide : 1 ≤ 750000) (by omega) first_750k

end CollatzConjecture.Ceiling.CertifiedTargetMargin
