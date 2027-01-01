import Collatz.Community.Ledger.HarmonicParity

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
# First arrivals by shortcut date and the bounded contribution after hitting 1

For Jack Richardson n-b80508297e and Anton Shakov n-fe070cfb23.
Uses the project's trit oscillation and invariant-density proof
by jtsonis based on work of Lech Mazur, FourthLevelFlux and the
endpoint comparison of ProgressionErasure and HarmonicParity.

* lakeLevel t: sum of 1/x on T^t x = 4, precisely first hits of 1
  at shortcut date t+2. The difference from fourthLevel t is
  absolutely summable in t (lake_absolute). As a result lakeLevel
  has summable successive differences and converges to
  (log(4/3)/2) times the density of visits to 1 (lake_limit).
* lake_uniform_paid and lake_survivor_bound: the contribution of
  starts already at 1 at least once is O(1), uniformly at EVERY
  cutoff in starting height and EVERY positive date.
* lake_phases: on the full range the odd and even contributions
  of such starts converge separately. Their limits add up to the
  same level limit. lakeLoop r reads date r+1.
* parity_survivor_test: the single-date one-sided test can discard
  every start already through 1.

The remaining sublinear upper bound on the survivors is open.
-/

namespace CollatzConjecture.Ceiling.ParitySurvivors
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

/-- Only the endpoint at the stated date is needed for high inputs. -/
def LakeTest (f : ℕ → ℝ) :=
  ∀ t : ℕ, 0 < t → ∃ q : ℕ → ℝ, (∀ y, |q y| ≤ 1) ∧
    ∀ x ≥ 16^t, f x = q (T^[t] x)

theorem lake_shell : ∃ R w, 0 < R ∧ Summable w ∧ (∀ i, 0 ≤ w i) ∧
    ∀ k ≥ R, ∀ L N, 3^k ≤ L → L ≤ N → N ≤ 3^(k+1) →
    ∀ f, LakeTest f → |∑ x ∈ Ico L N, pondErr f x| ≤ w k := by
  obtain ⟨D,C,d,hc,a⟩ := pond_estimate
  obtain ⟨η,hη,o⟩ := h_osc
  obtain ⟨s,v⟩ := pond_rate d hc hη
  have m : 0 < 4*D := by omega
  refine ⟨4*D,_,m,pond_groups s v m,fun _ => v _,?_⟩
  intro k y L N u q l f g
  let p := k/(4*D)
  have e : 1 ≤ p := (Nat.le_div_iff_mul_le m).mpr (by simpa using y)
  have h : p ≤ k := Nat.div_le_self _ _
  have j : p ≤ D*p := Nat.le_mul_of_pos_left _ (by omega)
  have z : 16^(D*p) ≤ 3^k := by
    have c : 4*(D*p) ≤ k := by rw [← Nat.mul_assoc];exact Nat.mul_div_le ..
    refine (Nat.pow_le_pow_left (by decide : 16 ≤ 3^4) (D*p)).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) c
  obtain ⟨b,hb,hf⟩ := g (D*p) (by omega)
  let v := fun x => b (T^[D*p] x)
  have r : PondRead (D*p) v := Or.inr ⟨fun _ => b,fun _ => hb,rfl⟩
  have w : (∑ x ∈ Ico L N, pondErr f x) = ∑ x ∈ Ico L N, pondErr v x := by
    refine sum_congr rfl fun x h => ?_
    rw [pondErr,pondErr,hf _ ((z.trans u).trans (mem_Ico.mp h).1)]
  rw [w]
  exact pond_shell o hc a e h (by omega : 0 < D*p) le_rfl z u q l
    (fun _ => hb _) r

end CollatzConjecture.Ceiling.ParitySurvivors

namespace CollatzConjecture.Ceiling.ParitySurvivors
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

lemma lake_pack (v : ∀ i, 0 ≤ w i) (a : ∀ k ≥ R, ∀ L N, 3^k ≤ L → L ≤ N → N ≤ 3^(k+1) →
      ∀ f, LakeTest f → |∑ x ∈ Ico L N, pondErr f x| ≤ w k)
    (g : LakeTest f)
    (N : ℕ) (u : R ≤ m) :
    |pondTotal f (min N (3^m))| ≤ |pondTotal f (min N (3^R))|+∑ k ∈ Ico R m, w k := by
  induction m, u using Nat.le_induction with
  | base => simp
  | succ m p ih =>
    rw [sum_Ico_succ_top p,← add_assoc]
    have h : |pondTotal f (min N (3^(m+1))) - pondTotal f (min N (3^m))| ≤ w m := by
      have l : 3^m ≤ (3:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rcases le_total N (3^m) with t|t
      · rw [min_eq_left t,min_eq_left (t.trans l),sub_self,abs_zero]
        exact v _
      rw [min_eq_right t,pond_diff _ (le_min t l)]
      exact a m p _ _ le_rfl (le_min t l) (min_le_right ..) f g
    exact (abs_le.mpr (by rw [abs_le] at h ih; constructor <;> linarith only [h.1,h.2,ih.1,ih.2]))

theorem lake_uniform : ∃ C : ℝ, ∀ f, (∀ x, |f x| ≤ 1) → LakeTest f → ∀ N, |pondTotal f N| ≤ C := by
  obtain ⟨R,w,_,s,v,a⟩ := lake_shell
  refine ⟨(∑ x ∈ range (3^R), (TaoDensity.H x + 1/(x:ℝ)))+∑' i, w i,fun f b g N => ?_⟩
  let m := max R (Nat.log 3 N + 1)
  have l := lake_pack v a g N (show R ≤ m from le_max_left ..)
  have z : N ≤ 3^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 3) N).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  rw [min_eq_left z] at l
  exact l.trans (add_le_add (pond_head b (min_le_right ..))
    (s.sum_le_tsum _ (fun i _ => v i)))

/-- A start belongs to at most one shortcut level at 4. -/
lemma lake_single (x m : ℕ) :
    ∑ i ∈ range m, flag (InLevel i x) ≤ 1 := by
  simp_rw [← settled_jump]
  rw [sum_range_sub (fun i => flag (Settled i x)) m]
  exact (sub_le_self _ (flag_bounds _).1).trans (flag_bounds _).2

lemma lake_small (u : InLevel i x) : x ≤ 2^i*4 := by
  have e := lower_clock x i
  rw [show T^[i] x = 4 from u] at e
  exact e

lemma lake_none (u : 16^t ≤ x) (v : i < t) : ¬ InLevel i x := by
  intro l
  have a : 16^(i+1) ≤ 16^t := Nat.pow_le_pow_right (by decide) v
  have b : 2^i ≤ (16:ℕ)^i := Nat.pow_le_pow_left (by decide) _
  have c : 0 < (16:ℕ)^i := by positivity
  rw [pow_succ] at a
  have := lake_small l
  omega

noncomputable def lakeMark (w : ℕ → ℝ) (m x : ℕ) :=
  ∑ i ∈ range m, w i * flag (InLevel i x)

lemma lake_mark_bound (d : ∀ i, |w i| ≤ 1) (m x : ℕ) : |lakeMark w m x| ≤ 1 := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (lake_single x m))
  intro i _
  rw [abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact mul_le_of_le_one_left (flag_bounds _).1 (d i)

lemma lake_mark_test (d : ∀ i, |w i| ≤ 1) (m : ℕ) : LakeTest (lakeMark w m) := by
  intro t _
  refine ⟨lakeMark (fun i => w (t+i)) (m-t),lake_mark_bound (fun _ => d _) _,?_⟩
  intro x u
  unfold lakeMark
  rcases le_total m t with e|e
  · rw [Nat.sub_eq_zero_of_le e,range_zero,sum_empty]
    refine sum_eq_zero fun i v => ?_
    rw [flag_no (lake_none u ((mem_range.mp v).trans_le e)),mul_zero]
  have z : ∑ i ∈ range t, w i * flag (InLevel i x) = 0 := by
    refine sum_eq_zero fun i v => ?_
    rw [flag_no (lake_none u (mem_range.mp v)),mul_zero]
  have q := sum_range_add (fun i => w i * flag (InLevel i x)) t (m-t)
  rw [Nat.add_sub_of_le e,z,zero_add] at q
  rw [q]
  refine sum_congr rfl fun i _ => ?_
  have eq : InLevel (t+i) x ↔ InLevel i (T^[t] x) := by
    unfold InLevel
    rw [Nat.add_comm,Function.iterate_add_apply]
  rw [eq]

/-- Reciprocal mass of starts first reaching 1 at shortcut time t+2. -/
noncomputable def lakeLevel (t : ℕ) :=
  ∑ x ∈ range (2*(2^t*2+1)), flag (InLevel t x) / (x:ℝ)

lemma lake_extend (u : 2*(2^t*2+1) ≤ N) (f : ℕ → ℝ) :
    ∑ x ∈ range N, flag (InLevel t x) * f x =
      ∑ x ∈ range (2*(2^t*2+1)), flag (InLevel t x) * f x := by
  refine finite_defect (fun x l => ?_) u
  rw [flag_no (fun p => by have := lake_small p;omega),zero_mul]

lemma lake_extend_div (u : 2*(2^t*2+1) ≤ N) :
    ∑ x ∈ range N, flag (InLevel t x) / (x:ℝ) = lakeLevel t := by
  refine finite_defect (fun x l => ?_) u
  rw [flag_no (fun p => by have := lake_small p;omega),zero_div]

lemma lake_dual (w : ℕ → ℝ) (m : ℕ) :
    pondTotal (lakeMark w m) (2*(2^m*2+1)) =
    ∑ i ∈ range m, w i * (fourthLevel i - lakeLevel i) := by
  unfold pondTotal pondErr lakeMark
  simp only [sum_mul,sum_div,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i h => ?_
  have e : 2^i ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide) (mem_range.mp h).le
  have v : 2*(2^i*2+1) ≤ 2*(2^m*2+1) := by omega
  rw [fourthLevel,← lake_extend v,← lake_extend_div v,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Change trit weights to plain reciprocals at every date at once. -/
theorem lake_absolute : Summable fun i => fourthLevel i - lakeLevel i := by
  obtain ⟨C,c⟩ := lake_uniform
  let w := fun i => if 0 ≤ fourthLevel i - lakeLevel i then (1:ℝ) else -1
  have b : ∀ i, |w i| ≤ 1 := by intro i; unfold w; split <;> norm_num
  apply Summable.of_norm
  refine summable_of_sum_range_le (c:=C) (fun _ => norm_nonneg _) fun m => ?_
  have v := c _ (lake_mark_bound b m) (lake_mark_test b m) (2*(2^m*2+1))
  rw [lake_dual] at v
  refine le_trans ?_ ((le_abs_self _).trans v)
  exact sum_le_sum fun i _ => by
    rw [Real.norm_eq_abs]
    unfold w
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    rename_i h; rw [abs_of_neg (not_le.mp h),neg_one_mul]

theorem lake_variation : Summable fun i => lakeLevel (i+1) - lakeLevel i := by
  have h := lake_absolute.comp_injective (i:=fun i => i+1) (by intro a b h;exact Nat.succ.inj h)
  apply (summable_jumps.sub (h.sub lake_absolute)).congr
  intro i
  simp only [Function.comp_apply]
  ring

theorem lake_limit (p : BasinLaw ρ) :
    Tendsto lakeLevel atTop (𝓝 (scale*ρ)) := by
  have h := (level_limit p).sub lake_absolute.tendsto_atTop_zero
  simpa only [sub_zero,sub_sub_cancel] using h

noncomputable def lakeH (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, f x * TaoDensity.H x

noncomputable def lakeR (f : ℕ → ℝ) (N : ℕ) :=
  ∑ x ∈ range N, f x / (x:ℝ)

lemma lake_budget : ∃ C : ℝ, ∀ L N : ℕ, L ≤ N → N ≤ 4*L →
    ∑ x ∈ Ico L N, TaoDensity.H x ≤ C := by
  obtain ⟨C,c⟩ := lake_uniform
  have g : LakeTest (fun _ => 1) :=
    fun _ _ => ⟨fun _ => 1,fun _ => by norm_num,fun _ _ => rfl⟩
  have h := c _ (fun _ => by norm_num) g
  refine ⟨C+C+4,fun L N e l => ?_⟩
  have u := abs_sub _ _ |>.trans (add_le_add (h N) (h L))
  rw [pond_diff _ e] at u
  simp only [pondErr,one_mul,sum_sub_distrib] at u
  have z : ∑ x ∈ Ico L N, 1/(x:ℝ) ≤ 4 := by
    rcases Nat.eq_zero_or_pos L with r|r
    · simp [show N = 0 by omega]
    refine (sum_le_sum (g:=fun _ => 1/(L:ℝ)) fun x h => ?_).trans ?_
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp h).1)
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (show N-L ≤ 4*L by omega)
  linarith only [(abs_le.mp u).2,z]

noncomputable def lakeCut (N : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  if x < N then f x else 0

lemma lake_restrict (N : ℕ) (f : ℕ → ℝ) :
    lakeH (lakeCut N f) (2*N) = lakeH f N := by
  rw [lakeH,lakeH,finite_defect (g:=fun x => lakeCut N f x*TaoDensity.H x)
    (fun x (l : N ≤ x) => by rw [lakeCut,ite_eq_right l.not_gt,zero_mul])
    (by omega : N ≤ 2*N)]
  exact sum_congr rfl fun x h => by rw [lakeCut,ite_eq_left (mem_range.mp h)]

lemma lake_mismatch (b : ∀ i, |f i| ≤ 1) (N : ℕ) :
    |lakeH (lakeCut N (f ∘ T)) (2*N) - lakeH (lakeCut N f ∘ T) (2*N)| ≤
      ∑ x ∈ Ico ((N+1)/2) (2*N), TaoDensity.H x := by
  let d := fun x => (lakeCut N (f ∘ T) x - lakeCut N f (T x))*TaoDensity.H x
  have z : ∑ x ∈ range ((N+1)/2), d x = 0 := by
    refine sum_eq_zero fun x h => ?_
    have l := mem_range.mp h
    have e : T x < N := by
      rcases Nat.even_or_odd x with ⟨y,u⟩|u
      · rw [u,← two_mul,T_even];omega
      have := T_odd u
      omega
    simp [d,lakeCut,e,show x < N by omega]
  rw [lakeH,lakeH,← sum_sub_distrib]
  simp only [Function.comp_apply,← sub_mul]
  change |∑ x ∈ range (2*N), d x| ≤ _
  rw [← sum_range_add_sum_Ico d (by omega : (N+1)/2 ≤ 2*N),z,zero_add]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  unfold d
  rw [abs_mul,abs_of_nonneg (H_nonneg _)]
  refine mul_le_of_le_one_left (H_nonneg _) ?_
  simp only [lakeCut,Function.comp_apply]
  split_ifs <;> simp [show |f (T x)| ≤ 1 from b _]

/-- Transport through a variable starting cutoff loses a bounded amount. -/
theorem lake_transport : ∃ C : ℝ, ∀ f, (∀ x, |f x| ≤ 1) → ∀ N,
    |lakeH (f ∘ T) N - lakeH f N| ≤ C := by
  obtain ⟨C,c⟩ := lake_budget
  refine ⟨C+∑' x, |supply x|,fun f b N => ?_⟩
  rw [← lake_restrict N (f ∘ T),← lake_restrict N f]
  refine (abs_sub_le _ (lakeH (lakeCut N f ∘ T) (2*N)) _).trans
    (add_le_add ((lake_mismatch b N).trans (c _ _ (by omega) (by omega))) ?_)
  have u := finite_transport (f:=lakeCut N f) (R:=N)
    (fun _ v => by rw [lakeCut,ite_eq_right v.not_gt]) (le_refl _)
  simp only [sub_mul,sum_sub_distrib] at u
  rw [lakeH,lakeH,show (lakeCut N f ∘ T) = fun x => lakeCut N f (T x) from rfl,← u]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum ?_).trans (supply_summable.abs.sum_le_tsum (range N) fun _ _ => abs_nonneg _)
  intro x _
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  unfold lakeCut
  split
  · exact b _
  norm_num

end CollatzConjecture.Ceiling.ParitySurvivors

namespace CollatzConjecture.Ceiling.ParitySurvivors
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

/-- At reading date r+1 we have reached 1 iff date r is on the unit loop. -/
noncomputable def lakePaid (r x : ℕ) :=
  flag (Settled r x) * pondBit (r+1) x

lemma lake_home_iff (r x : ℕ) :
    Settled r x ↔ ∃ j ≤ r+1, T^[j] x = 1 := by
  constructor
  · rintro (e|e)
    · exact ⟨r,by omega,e⟩
    exact ⟨r+1,le_rfl,by rw [Function.iterate_succ_apply',e];decide⟩
  rintro ⟨i,u,v⟩
  rcases Nat.eq_or_lt_of_le u with l|l
  · rw [l,Function.iterate_succ_apply',to_gate] at v
    exact Or.inr (by omega)
  have e : i ≤ r := by omega
  clear l u
  induction r,e using Nat.le_induction with
  | base => exact Or.inl v
  | succ _ _ ih => exact settled_next ih

lemma lake_paid_bound (r x : ℕ) : |lakePaid r x| ≤ 1 := by
  rw [lakePaid,abs_mul,abs_of_nonneg (flag_bounds _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (flag_bounds _).2).trans (pond_bit_bound ..)

lemma lake_paid_step (r t x : ℕ) : lakePaid (r+t) x = lakePaid r (T^[t] x) := by
  unfold lakePaid Settled pondBit
  rw [Function.iterate_add_apply,show r+t+1=r+1+t by omega,Function.iterate_add_apply]

lemma lake_paid_test (r : ℕ) : LakeTest (lakePaid r) := by
  intro t _
  rcases lt_or_ge r t with e|e
  · refine ⟨fun _ => 0,fun _ => by norm_num,?_⟩
    intro x h
    have q : ¬ Settled r x := by
      intro p
      have u := settled_small p
      have v : 16^(r+1) ≤ 16^t := Nat.pow_le_pow_right (by decide) e
      rw [pow_succ] at v
      have : 2^r ≤ (16:ℕ)^r := Nat.pow_le_pow_left (by decide) _
      have : 0 < (16:ℕ)^r := by positivity
      omega
    rw [lakePaid,flag_no q,zero_mul]
  refine ⟨lakePaid (r-t),lake_paid_bound _,fun x _ => ?_⟩
  simpa only [Nat.sub_add_cancel e] using lake_paid_step (r-t) t x

lemma lake_paid_adjacent (r x : ℕ) :
    lakePaid (r+1) x + lakePaid r x = flag (InLevel r x) := by
  rw [lakePaid,lakePaid]
  by_cases p : Settled r x
  · rw [flag_yes (settled_next p),flag_yes p,flag_no (settled_disjoint p),
        pondBit,pondBit,Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases p with e|e <;>
      simp [e,show T 1 = 2 by decide,show T 2 = 1 by decide,pondSign,show ¬Odd (2:ℕ) by decide]
  rw [flag_no p,zero_mul,add_zero,settled_step,or_iff_right p]
  by_cases q : InLevel r x
  · rw [flag_yes q,one_mul,pondBit,Function.iterate_succ_apply',
        Function.iterate_succ_apply',show T^[r] x = 4 from q,show T 4 = 2 by decide,
        show T 2 = 1 by decide]
    simp [pondSign]
  rw [flag_no q,zero_mul]

lemma lake_home_add (r N : ℕ) :
    lakeR (lakePaid (r+1)) N + lakeR (lakePaid r) N =
      ∑ x ∈ range N, flag (InLevel r x)/(x:ℝ) := by
  rw [lakeR,lakeR,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← add_div,lake_paid_adjacent]

lemma lake_restrict_bound (r N : ℕ) :
    lakeR (lakePaid (r+1)) N + lakeR (lakePaid r) N ∈ Set.Icc 0 (lakeLevel r) := by
  rw [lake_home_add]
  constructor
  · exact sum_nonneg fun x _ => div_nonneg (flag_bounds _).1 (by positivity)
  rw [← lake_extend_div (le_max_left _ N : 2*(2^r*2+1) ≤ max _ N)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right ..))
    fun _ _ _ => div_nonneg (flag_bounds _).1 (by positivity)

lemma lake_home_shift : ∃ C : ℝ, ∀ r N,
    |lakeR (lakePaid (r+1)) N - lakeR (lakePaid r) N| ≤ C := by
  obtain ⟨B,h⟩ := lake_uniform
  obtain ⟨C,c⟩ := lake_transport
  have v (r N : ℕ) : |lakeH (lakePaid r) N - lakeR (lakePaid r) N| ≤ B := by
    simpa only [pondTotal,pondErr,sum_sub_distrib,lakeH,lakeR] using
      h _ (lake_paid_bound r) (lake_paid_test r) N
  refine ⟨B+(C+B),fun r N => ?_⟩
  have e : lakePaid (r+1) = lakePaid r ∘ T := funext fun x => lake_paid_step r 1 x
  refine (abs_sub_le _ (lakeH (lakePaid (r+1)) N) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm];exact v _ _
  rw [e]
  exact (abs_sub_le _ (lakeH (lakePaid r) N) _).trans
    (add_le_add (c _ (lake_paid_bound r) _) (v ..))


lemma lake_cap : ∃ C : ℝ, ∀ n, lakeLevel n ≤ C := by
  refine ⟨lakeLevel 0 + ∑' i, |lakeLevel (i+1)-lakeLevel i|,fun n => ?_⟩
  have v := lake_variation.abs.sum_le_tsum (range n) (fun _ _ => abs_nonneg _)
  have w := (sum_le_sum (fun i (_ : i ∈ range n) =>
    le_abs_self (lakeLevel (i+1)-lakeLevel i))).trans v
  rw [sum_range_sub] at w
  linarith only [w]

/-- Every date and every cutoff in height. No rate of convergence to 1 is assumed. -/
theorem lake_uniform_paid : ∃ C : ℝ, ∀ r N, |lakeR (lakePaid r) N| ≤ C := by
  obtain ⟨A,a⟩ := lake_home_shift
  obtain ⟨B,b⟩ := lake_cap
  refine ⟨(A+B)/2,fun r N => ?_⟩
  have u := abs_le.mp (a r N)
  have z := lake_restrict_bound r N
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [u.2,z.1,z.2,b r]
  linarith only [u.1,z.2,b r]

end CollatzConjecture.Ceiling.ParitySurvivors

namespace CollatzConjecture.Ceiling.ParitySurvivors
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux RayAccounting HarmonicLevels ProgressionErasure HarmonicResidues HarmonicParity
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

/-- The converged contribution at shortcut date r+1. -/
noncomputable def lakeLoop (r : ℕ) := lakeR (lakePaid r) (2^(r+1)+1)

lemma lake_loop_extend (u : 2^(r+1) < N) : lakeR (lakePaid r) N = lakeLoop r := by
  refine finite_defect (fun x l => ?_) (show 2^(r+1)+1 ≤ N from u)
  have e : ¬ Settled r x := by
    intro p
    have := settled_small p
    rw [pow_succ] at l
    omega
  rw [lakePaid,flag_no e,zero_mul,zero_div]

lemma lake_adjacent (r : ℕ) : lakeLoop (r+1)+lakeLoop r = lakeLevel r := by
  let N := 2*(2^r*2+1)
  have v : 2^(r+1) < N := by unfold N;rw [pow_succ];omega
  have t : 2^(r+1+1) < N := by unfold N;rw [pow_succ,pow_succ];omega
  rw [← lake_loop_extend t,← lake_loop_extend v,lake_home_add,lake_extend_div le_rfl]

theorem lake_two_step : Summable fun r => lakeLoop (r+2)-lakeLoop r := by
  apply lake_variation.congr
  intro i
  rw [← lake_adjacent (i+1),← lake_adjacent i]
  ring

/-- Each phase of the converged contribution has a limit. Their sum
is exactly the drift constant times the density of visits to 1. -/
theorem lake_phases (p : BasinLaw ρ) :
    ∃ c : ℝ, Tendsto (fun n => lakeLoop (2*n)) atTop (𝓝 c) ∧
      Tendsto (fun n => lakeLoop (2*n+1)) atTop (𝓝 (scale*ρ-c)) := by
  let a := fun n => lakeLoop (2*n)
  have g : Summable fun n => a (n+1)-a n := by
    have b := lake_two_step.comp_injective (i:=fun i => 2*i)
      (fun i j e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) e)
    apply b.congr
    intro n
    simp only [a,Function.comp_apply,Nat.mul_add,Nat.mul_one]
  let c := (∑' n, (a (n+1)-a n)) + a 0
  have t : Tendsto a atTop (𝓝 c) := by
    have v := g.hasSum.tendsto_sum_nat.add_const (a 0)
    simpa only [sum_range_sub,sub_add_cancel] using v
  have q : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop A] with i h
    omega
  refine ⟨c,t,(((lake_limit p).comp q).sub t).congr fun i => ?_⟩
  rw [Function.comp_apply,← lake_adjacent]
  exact add_sub_cancel_right _ _

noncomputable def lakeSurvivors (r N : ℕ) :=
  ∑ x ∈ range N, if ∃ j ≤ r, T^[j] x = 1 then 0 else pondBit r x/(x:ℝ)

theorem lake_split (r N : ℕ) :
    lakeR (pondBit (r+1)) N - lakeSurvivors (r+1) N = lakeR (lakePaid r) N := by
  rw [lakeR,lakeSurvivors,lakeR,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [lakePaid]
  by_cases h : Settled r x
  · rw [ite_eq_left ((lake_home_iff r x).mp h),flag_yes h,one_mul,sub_zero]
  rw [ite_eq_right (mt (lake_home_iff r x).mpr h),flag_no h,zero_mul,zero_div,sub_self]

theorem lake_survivor_bound : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ N,
    |lakeR (pondBit n) N - lakeSurvivors n N| ≤ C := by
  obtain ⟨C,c⟩ := lake_uniform_paid
  refine ⟨C,?_⟩
  rintro (_|n) h N
  · omega
  rw [lake_split]
  exact c .. 

theorem lake_full (r : ℕ) :
    pondP (r+1) = lakeSurvivors (r+1) (2^(r+1)+1) + lakeLoop r := by
  have v : Icc 1 (2^(r+1)) = Ico 1 (2^(r+1)+1) := by ext; simp
  have z : pondP (r+1) = lakeR (pondBit (r+1)) (2^(r+1)+1) := by
    rw [pondP,v,lakeR,← sum_range_add_sum_Ico _ (Nat.succ_pos (2^(r+1)) : 1 ≤ 2^(r+1)+1)]
    simp
  rw [z,lakeLoop,add_comm (lakeSurvivors _ _),← sub_eq_iff_eq_add]
  exact lake_split r (2^(r+1)+1)


noncomputable def lakeScore (r : ℕ) := lakeSurvivors r (2^r+1)/(r:ℝ)

theorem lake_survivor_close (e : 0 < ε) :
    ∀ᶠ n in atTop, |pondScore n - lakeScore n| < ε := by
  obtain ⟨C,c⟩ := lake_uniform_paid
  have t : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (gt_mem_nhds e),eventually_gt_atTop 0] with n b h
  rw [pondScore,lakeScore,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) b
  cases n with
  | zero => omega
  | succ n =>
    rw [lake_full,add_sub_cancel_left]
    exact c ..

theorem parity_survivor_test :
    (∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ r ≥ A, lakeScore r < ε) ↔
      ∀ x : ℕ, 0 < x → ∃ j : ℕ, collatzStep^[j] x = 1 := by
  rw [← harmonic_parity_test.1]
  constructor <;> intro h ε e A
  · obtain ⟨N,v⟩ := eventually_atTop.mp (lake_survivor_close (half_pos e))
    obtain ⟨r,l,u⟩ := h _ (half_pos e) (max A N)
    refine ⟨r,(le_max_left ..).trans l,?_⟩
    linarith only [u,(abs_lt.mp (v r ((le_max_right ..).trans l))).2]
  obtain ⟨N,v⟩ := eventually_atTop.mp (lake_survivor_close (half_pos e))
  obtain ⟨r,l,u⟩ := h _ (half_pos e) (max A N)
  refine ⟨r,(le_max_left ..).trans l,?_⟩
  linarith only [u,(abs_lt.mp (v r ((le_max_right ..).trans l))).1]

end CollatzConjecture.Ceiling.ParitySurvivors
