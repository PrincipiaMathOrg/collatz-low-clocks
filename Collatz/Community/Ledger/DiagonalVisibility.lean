import Collatz.Community.Ledger.PeakContrast
import Collatz.Community.Ledger.CommonOrbitPower
import Collatz.Community.Ledger.CertifiedTargetMargin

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
# Diagonal ceiling law and a quantitative delayed descent

Continue the ordinary first-exit proof FiniteCeilingMeetings,
CommonOrbitTests and LocalVisitTests. Uses the first-arrival
method of Eric Hou, the word moments in the community proof,
UniformPassagePower (n-ce97bb2e24), PeakContrast, the trit and
merger laws and CommonOrbitPower. Neither open step is assumed.

* timed_fall_power quantifies delayed_descent. Let N < 2^L,
  h >= 1. Except for at most a fraction
  480*(39/40)^k + B*2^(-5*floor(h/350)) of 1,...,N, there
  is a t <= 150L with shortcut T^t x < 2^h and 2*T^i x <= x
  for every k < i <= t. B is absolute.
* crestShare k is a finite rational sum. The column of x mod
  2^k is initially cut at N/D, up to two elements of error.
  D is the largest of 2^k and 2*2^(k-i)*3^(odd count to i)
  over 1 <= i <= k. Twice the shortcut value restores the
  ordinary peak at odd departures and repeats the previous
  height at even ones. crest_interval gives
  crestShare k - 240*(39/40)^k <= c <= crestShare k for the
  limiting constant c=crestConstant. Also 1/8 <= c <= 1.
* diagonal_visit. At each fixed z, visits N N z / N tends to
  c*b_z, where b_z uses full ordinary paths. The ceiling is N.
  The convergence to the true density has no effective onset.
* diagonal_list and diagonal_full. The ordinary two-parent
  excess, divided by N^2, tends respectively to c^2*T_K
  and to c^2*(mu(I)+2*mu(J)). Here I is an infinite common
  path, J is a shared stem into a cycle other than 1,2,4.
* graph_limit. For any choice of ceilings >= N, even if they
  vary irregularly, outsideFour / visits(8)^2 has the same
  limit 1+(mu(I)+2*mu(J))/b_8^2.
* The sign of the magnet inequality for unbounded K is open.

Early exits are part of the finite graph. Their effect on
each fixed visit density is accounted for by the same c.
-/

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

lemma forward_magnitude (x i : ℕ) : collatzStep^[i] x ≤ 4^i * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have g (y : ℕ) : collatzStep y ≤ 4*y := by
      unfold collatzStep
      split
      · omega
      rename_i e
      rw [Nat.even_iff] at e
      omega
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (g _).trans (Nat.mul_le_mul_left 4 ih)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

/-!
## Extend the initial-column argument in CommonOrbitTests

Following the proof there, with the fixed-shift theorem for labels
invariant only outside a finite set. This extension handles visits to
a single target, which need not be invariant at the target itself.
-/

variable {P : ℕ → Prop} {d : ℝ}

def Calm (P : ℕ → Prop) : Prop :=
  ∀ r, Tendsto (dis (fun i => flag (P i)) r) atTop (𝓝 0)

lemma calm_shift (hp : Calm P) (d : ℝ) (hm : 0 < m) (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ t ≥ B, ∀ r ≤ m,
      |line P d m r t - line P d m 0 t| ≤ ε*((m:ℝ)*t) := by
  have a : ∀ᶠ n in atTop, ∀ r ∈ range (m+1), dis (fun i => flag (P i)) r n < ε :=
    (eventually_all_finset (range (m+1))).mpr fun r _ => (hp r).eventually (gt_mem_nhds he)
  obtain ⟨B,h⟩ := eventually_atTop.mp a
  refine ⟨B+1,fun t ht r hr => ?_⟩
  have t0 : 0 < t := by omega
  have g := h (m*t) (le_trans (by omega : B ≤ t) (Nat.le_mul_of_pos_left _ hm))
    r (mem_range.mpr (by omega))
  rw [dis,div_lt_iff₀ (by positivity : 0 < ((m*t:ℕ):ℝ)),Nat.cast_mul] at g
  simp only [line,Nat.add_zero,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ g.le)
  refine sum_le_sum_of_injOn (fun i => m*i)
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hm e) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hm)
  · intro i _
    simp only [centered,flag,sub_sub_sub_cancel_right]
    exact le_rfl
  · intro x _ _
    exact abs_nonneg _

theorem calm_rows (hp : Calm P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ t ≥ B, ∀ r ≤ m, |line P d m r t| ≤ ε*t := by
  let δ := ε / (1 + 2*m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B,hB⟩ := hd.initial δ hδ
  obtain ⟨A,hA⟩ := calm_shift hp d hm δ hδ
  refine ⟨max A B,fun t ht r hr => ?_⟩
  have s := hA t ((le_max_left ..).trans ht)
  have g := hB (m*t) (((le_max_right ..).trans ht).trans (Nat.le_mul_of_pos_left _ hm))
  rw [Nat.cast_mul] at g
  have e : (∑ j ∈ range m, (line P d m 0 t - line P d m j t)) =
      (m:ℝ)*line P d m 0 t - bias P d (range (m*t)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    exact congrArg (_ - ·) (sum_grid (centered P d) m t)
  have a : |(m:ℝ)*line P d m 0 t - bias P d (range (m*t))| ≤
      m*(δ*((m:ℝ)*t)) := by
    rw [← e]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => δ*((m:ℝ)*t))
      fun j hj => by rw [abs_sub_comm]; exact s j (mem_range.mp hj).le).trans (by simp))
  have b : |line P d m 0 t| ≤ δ*t + δ*((m:ℝ)*t) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by exact_mod_cast hm)

    have q := abs_sub_le ((m:ℝ)*line P d m 0 t) (bias P d (range (m*t))) 0
    simp only [sub_zero] at q
    rw [abs_mul,abs_of_pos (show (0:ℝ) < m by exact_mod_cast hm)] at q
    linarith
  have q := abs_sub_le (line P d m r t) (line P d m 0 t) 0
  simp only [sub_zero] at q
  have w : ε*t = δ*t + δ*((m:ℝ)*t) + δ*((m:ℝ)*t) := by
    dsimp [δ]
    field_simp
    ring
  rw [w]
  linarith [s r hr]

/-- Every length at most N, including all the short prefixes. -/
theorem calm_uniform (hp : Calm P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ t ≤ N, ∀ r ≤ m, |line P d m r t| ≤ ε*N := by
  obtain ⟨C,hC⟩ := calm_rows hp hd hm ε he
  obtain ⟨B,hB⟩ := exists_nat_gt ((C:ℝ)/ε)
  refine ⟨B,fun N hN t ht r hr => ?_⟩
  rcases le_or_gt C t with l | l
  · exact (hC t l r hr).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) he.le)
  have sm : (C:ℝ) ≤ ε*N := by
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp (hB.trans_le (Nat.cast_le.mpr hN))).le
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => (1:ℝ))
    fun _ _ => hd.abs _).trans ((by simpa using l.le : (∑ _i ∈ range t, (1:ℝ)) ≤ C).trans sm))

theorem calm_bias (hp : Calm P) (hd : HasDensity P d) (hm : 0 < m)
    (ε : ℝ) (he : 0 < ε) : ∃ B, ∀ N ≥ B, ∀ S ⊆ Icc 1 N,
      Initial m S → |bias P d S| ≤ ε*N := by
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨B,h⟩ := calm_uniform hp hd hm (ε/m) (by positivity)
  refine ⟨B,fun N hN S hs hi => ?_⟩
  unfold bias
  rw [grid_sum_on hm hs]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun _ => ε/m*N) ?_).trans ?_)
  · intro r hr
    have l := mem_range.mp hr
    obtain ⟨t,ht,eq⟩ := initial_filter (fun j => m*j+r+1 ∈ S) (hi r l) N
    rw [← sum_filter, eq]
    simp only [add_assoc]
    exact h _ hN _ ht (r+1) (by omega)
  · rw [sum_const,card_range,nsmul_eq_mul]
    exact le_of_eq (by field_simp)

theorem calm_visible (hp : Calm P) (hd : HasDensity P d) (J : ℕ)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ H, |bias P d (visibleSet N H J)| ≤ ε*N := by
  obtain ⟨B,h⟩ := calm_bias hp hd (Nat.two_pow_pos J) ε he
  exact ⟨B,fun N hN H => h _ hN _ (filter_subset ..) (visible_initial N H J)⟩

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

lemma forward_hit (h : z < x) :
    reachesTarget z (collatzStep x) ↔ reachesTarget z x := by
  constructor
  · rintro ⟨i,q⟩
    exact ⟨i+1,by rwa [Function.iterate_succ_apply]⟩
  rintro ⟨i,q⟩
  cases i with
  | zero =>
    rw [Function.iterate_zero_apply] at q
    omega
  | succ i =>
    rw [Function.iterate_succ_apply] at q
    exact ⟨i,q⟩

lemma late_hit (h : z < x) :
    reachesTarget z (T x) ↔ reachesTarget z x := by
  rcases Nat.even_or_odd x with e|o
  · have g : T x = collatzStep x := by simp [T,collatzStep,e]
    rw [g,forward_hit h]
  have f : collatzStep x = 2*T x := by
    rw [collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr o),T_odd o]
  have q : z < collatzStep x := by rw [f,T_odd o];omega
  have g : collatzStep (collatzStep x) = T x := by rw [f];simp [collatzStep]
  exact g ▸ (forward_hit q).trans (forward_hit h)

lemma target_calm (z : ℕ) : Calm (reachesTarget z) :=
  late_shift (fun _ => (CertifiedTargetMargin.flag_bounds _).1) (fun _ => (CertifiedTargetMargin.flag_bounds _).2) z
    (fun _ q => congrArg flag (propext (late_hit q)))

lemma calm_density {P : ℕ → Prop} {d : ℝ} (g : Calm P)
    (q : Tendsto (positiveStartsFraction P) atTop (𝓝 d)) : HasDensity P d := by
  have l : 0 ≤ d := ge_of_tendsto q (Eventually.of_forall fun N => by
    unfold positiveStartsFraction
    positivity)
  have r : d ≤ 1 := le_of_tendsto q (Eventually.of_forall fun N => prob_le ..)
  refine ⟨l,r,?_⟩
  let f := fun x => flag (P x)
  have a : Tendsto (fun n => positiveStartsFraction P n - Av f n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (g 1)
    filter_upwards with n
    have e : positiveStartsFraction P n = (∑ x ∈ range n, f (x+1))/n := by
      simp only [positiveStartsFraction,f,flag,sum_boole]
    rw [e,Av,← sub_div,← sum_sub_distrib,Real.norm_eq_abs,abs_div,
      show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  have b := q.sub a
  simpa only [sub_sub_cancel,sub_zero,Av,f,flag,sum_boole] using b

variable {b : ℕ → ℝ}

theorem target_visible (p : DensityList b) (z J : ℕ) (ε : ℝ) (e : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ H, |bias (reachesTarget z) (b z) (visibleSet N H J)| ≤ ε*N :=
  calm_visible (target_calm z) (calm_density (target_calm z) (p z)) J ε e

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

/-!
## A genuine target hit and a visible hit differ on few starts

For a fixed prefix length J, a retained hit on z forces visibility
once the ceiling also holds the first J iterates of z. In the converse
direction only the finitely many possible low visits need resolution.
-/

theorem visible_of_hit (w : Inside H x z) (r : 4^J*z ≤ H) : Visible J H x := by
  obtain ⟨i,rfl,t⟩ := w
  intro j u
  rcases le_or_gt j i with h|h
  · exact t j h
  have v := (forward_magnitude (collatzStep^[i] x) (j-i)).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4)
      (by omega : j-i ≤ J))).trans r)
  rwa [← Function.iterate_add_apply,Nat.sub_add_cancel h.le] at v

lemma low_hit (w : Low H R x)
    (r : ∀ a ≤ R, reachesTarget z a → Inside H a z)
    (u : reachesTarget z x) : Inside H x z := by
  obtain ⟨a,q,i,rfl,b⟩ := w
  obtain ⟨j,rfl⟩ := u
  rcases le_or_gt j i with h|h
  · exact ⟨j,rfl,fun k l => b k (l.trans h)⟩
  exact Inside.trans ⟨i,rfl,b⟩ (r _ q ⟨j-i,by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le]⟩)

lemma all_low_hits (R z : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ a ≤ R, reachesTarget z a → Inside H a z := by
  have p : ∀ᶠ H in atTop, ∀ a ∈ range (R+1), z ∈ path H a ↔ reachesTarget z a :=
    (eventually_all_finset _).mpr fun a _ => reach_eventually a z
  filter_upwards [p] with H r a l q
  exact mem_path.mp ((r a (mem_range.mpr (by omega))).mpr q)

lemma read_target {E : Finset ℕ}
    (m : ∀ x ∈ Icc 1 N, x ∉ E → Visible J H x → Low H R x)
    (q : 4^J*z ≤ H) (r : ∀ a ≤ R, reachesTarget z a → Inside H a z) :
    |visits N H z - (((visibleSet N H J).filter (reachesTarget z)).card:ℝ)| ≤ E.card := by
  have g : (((visibleSet N H J).filter (reachesTarget z)).card:ℝ) =
      ∑ x ∈ Icc 1 N, flag (Visible J H x ∧ reachesTarget z x) := by
    have h := total_card N (fun x => Visible J H x ∧ reachesTarget z x)
    refine Eq.trans ?_ h.symm
    congr 2
    ext x
    simp [visibleSet,and_assoc]
  have v : ∑ x ∈ Icc 1 N, flag (x ∈ E) ≤ (E.card:ℝ) := by
    have aux (P : ℕ → Prop) (b : ∀ x, P x → x ∈ E) : total N P ≤ E.card := by
      rw [total_card,Nat.cast_le]
      exact card_le_card fun x h => b x (mem_filter.mp h).2
    exact aux (· ∈ E) (fun _ h => h)
  rw [g,visits,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans v)
  intro x l
  by_cases a : x ∈ E
  · rw [CertifiedTargetMargin.flag_yes a,abs_le,mark]
    constructor <;> linarith [(CertifiedTargetMargin.flag_bounds (z ∈ path H x)).1,
      (CertifiedTargetMargin.flag_bounds (z ∈ path H x)).2,(CertifiedTargetMargin.flag_bounds (Visible J H x ∧ reachesTarget z x)).1,
      (CertifiedTargetMargin.flag_bounds (Visible J H x ∧ reachesTarget z x)).2]
  have e : z ∈ path H x ↔ Visible J H x ∧ reachesTarget z x := by
    rw [mem_path]
    exact ⟨fun h => ⟨visible_of_hit h q,path_hit h⟩,fun h => low_hit (m x l a h.1) r h.2⟩
  rw [mark,e,sub_self,abs_zero,CertifiedTargetMargin.flag_no a]

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {b : ℕ → ℝ}

lemma unit_bounds (p : DensityList b) (z : ℕ) : 0 ≤ b z ∧ b z ≤ 1 :=
  ⟨(calm_density (target_calm z) (p z)).1,(calm_density (target_calm z) (p z)).2.1⟩

lemma anchor_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ H ≥ N,
      0 < visits N H 8 ∧ c*N ≤ visits N H 8 := by
  obtain ⟨c,hc,B,r⟩ := anchor_group (by decide : 0 < 8) (by decide)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with N h p H u
  obtain ⟨U,hu,l,v⟩ := r N h
  have t : c*N ≤ visits N H 8 := hu.trans (visits_of_group l (fun x hx => (v x hx).mono u))
  exact ⟨lt_of_lt_of_le (by positivity) t,t⟩

/-- A common multiplier at every fixed target. The order of ∃J and ∀z
matters. The eventual threshold may still depend on the target. -/
theorem common_visibility (p : DensityList b) (ε : ℝ) (e : 0 < ε) :
    ∃ J : ℕ, ∀ z : ℕ, ∀ᶠ N in atTop, ∀ H ≥ N,
      |visits N H z - (visibleSet N H J).card * b z| ≤ ε*N := by
  obtain ⟨J,R,B,w⟩ := uniform_core _ (half_pos e)
  refine ⟨J,fun z => ?_⟩
  obtain ⟨A,a⟩ := eventually_atTop.mp (all_low_hits R z)
  obtain ⟨C,c⟩ := target_visible p z J _ (half_pos e)
  filter_upwards [eventually_ge_atTop (4^J*z),eventually_ge_atTop B,eventually_ge_atTop A,
    eventually_ge_atTop C] with N q t v l H h
  obtain ⟨E,_,r,g⟩ := w N t
  have i := c N l H
  rw [bias_eq] at i
  have j := (read_target ((g H h).2 J le_rfl) (q.trans h) (a H (v.trans h))).trans r
  exact (abs_sub_le _ (((visibleSet N H J).filter (reachesTarget z)).card:ℝ) _).trans
    ((add_le_add j i).trans_eq (by ring))

lemma cross_estimate {A B v a b d : ℝ}
    (la : 0 ≤ a) (ha : a ≤ 1) (lb : 0 ≤ b) (hb : b ≤ 1)
    (u : |A-v*a| ≤ d) (w : |B-v*b| ≤ d) :
    |A*b-B*a| ≤ 2*d := by
  have e : A*b-B*a = (A-v*a)*b-(B-v*b)*a := by ring
  rw [e]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg la,abs_of_nonneg lb,two_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hb).trans u)
    ((mul_le_of_le_one_right (abs_nonneg _) ha).trans w)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {b : ℕ → ℝ} {h : ℕ → ℕ}

theorem relative_hit (p : DensityList b) (w : ∀ n, n ≤ h n) (z : ℕ) :
    Tendsto (fun n => visits n (h n) z / visits n (h n) 8) atTop (𝓝 (b z/b 8)) := by
  obtain ⟨c,f,g⟩ := anchor_floor
  have v : 0 < b 8 := unit_anchor p (by decide) (by decide)
  rw [Metric.tendsto_nhds]
  intro ε e
  obtain ⟨J,q⟩ := common_visibility p (ε*c*b 8/4) (by positivity)
  filter_upwards [q z,q 8,g,eventually_gt_atTop 0] with n a u t m
  have d := cross_estimate (unit_bounds p z).1 (unit_bounds p z).2 (unit_bounds p 8).1
    (unit_bounds p 8).2 (a _ (w n)) (u _ (w n))
  obtain ⟨i,o⟩ := t _ (w n)
  rw [Real.dist_eq,div_sub_div _ _ i.ne' v.ne',abs_div,abs_of_pos (mul_pos i v),
    div_lt_iff₀ (mul_pos i v)]
  refine d.trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right o v.le) e.le))
  nlinarith [show 0 < ε*c*b 8*n by positivity]

theorem normalized_balance (p : DensityList b) (w : ∀ n, n ≤ h n) (z : ℕ) :
    Tendsto (fun n => balanceAt n (h n) z / visits n (h n) 8 ^ 2)
      atTop (𝓝 (targetBalance b z / b 8 ^ 2)) := by
  have u := ((relative_hit p w z).pow 2).sub (tendsto_finsetSum
    (f:=fun a n => (visits n (h n) a / visits n (h n) 8) ^ 2)
    (a:=fun a => (b a / b 8)^2) (parents (2*z) z) fun a _ => (relative_hit p w a).pow 2)
  rw [targetBalance,sub_div,sum_div]
  simp only [div_pow] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop (2*z)] with n r
  rw [balanceAt,parents_full (r.trans (w n)),sub_div,sum_div]

theorem relative_list (p : DensityList b) (w : ∀ n, n ≤ h n) (K : ℕ) :
    Tendsto (fun n => excess K n (h n) / visits n (h n) 8 ^ 2)
      atTop (𝓝 (targetExcess K b / b 8 ^ 2)) := by
  have a := (tendsto_finsetSum
    (f:=fun z n => |balanceAt n (h n) z / visits n (h n) 8 ^ 2|)
    (a:=fun z => |targetBalance b z / b 8 ^ 2|) ((range (K+1)).erase 4)
      (fun z _ => (normalized_balance p w z).abs)).sub
        ((relative_hit p w 8).pow 2)
  have g : ∀ x : ℝ, |x^2| = x^2 := fun _ => abs_of_nonneg (sq_nonneg _)
  simp only [abs_div,g,div_pow,← sum_div,← sub_div] at a
  exact a

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

/-!
## The absolute tail needs two regions

Append the positive and negative remainders to the same initial
segment. Their signed difference is exactly the absolute tail.
The cut sets may depend on the observed graph.
-/

lemma two_regions (f : ℕ → ℝ) (S : Finset ℕ) :
    ∃ U V : Finset ℕ, U ⊆ S ∧ V ⊆ S ∧
      ∑ z ∈ S, |f z| = (∑ z ∈ U, f z) - ∑ z ∈ V, f z := by
  let P := fun z => 0 ≤ f z
  refine ⟨S.filter P,S.filter (fun z => ¬P z),filter_subset ..,filter_subset ..,?_⟩
  rw [← sum_filter_add_sum_filter_not S P,sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ m => abs_of_nonneg (mem_filter.mp m).2)
    (sum_congr rfl fun _ m => abs_of_neg (not_le.mp (mem_filter.mp m).2))

lemma two_sides {C S : Finset ℕ} {a d : ℝ} (f : ℕ → ℝ) (p : C ⊆ S)
    (g : ∀ U, C ⊆ U → U ⊆ S → |(∑ z ∈ U, f z) - a| ≤ d)
    {V : Finset ℕ} (h : V ⊆ S \ C) :
    ∑ z ∈ V, |f z| ≤ 2*d := by
  obtain ⟨U,W,u,w,e⟩ := two_regions f V
  have q (T : Finset ℕ) (l : T ⊆ V) :
      |(∑ z ∈ C, f z) + (∑ z ∈ T, f z) - a| ≤ d := by
    have r : Disjoint C T := disjoint_left.mpr fun _ m i => (mem_sdiff.mp (h (l i))).2 m
    rw [← sum_union r]
    exact g _ subset_union_left (union_subset p (l.trans (h.trans sdiff_subset)))
  rw [e]
  linarith [(abs_le.mp (q U u)).2,(abs_le.mp (q W w)).1]

theorem absolute_tail (ε : ℝ) (e : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ H ≥ N, ∀ K ≥ B, K ≤ H →
      excess H N H - excess K N H ≤ ε*(N:ℝ)^2 := by
  obtain ⟨B,h⟩ := flow_approx _ (half_pos e)
  refine ⟨B,fun N n H l K k u => ?_⟩
  let V := (range (H+1)).erase 4 \ (range (K+1)).erase 4
  have v : V ⊆ range (H+1) \ range (B+1) := by
    intro z m
    obtain ⟨i,o⟩ := mem_sdiff.mp m
    obtain ⟨r,t⟩ := mem_erase.mp i
    exact mem_sdiff.mpr ⟨t,fun d => o (mem_erase.mpr
      ⟨r,range_mono (Nat.succ_le_succ k) d⟩)⟩
  have w : (range (K+1)).erase 4 ⊆ (range (H+1)).erase 4 :=
    erase_subset_erase 4 (range_mono (Nat.succ_le_succ u))
  have a := two_sides (balanceAt N H) (range_mono (by omega)) (h N n H l) v
  rw [excess,excess,sub_sub_sub_cancel_right,← sum_sdiff w,add_sub_cancel_right]
  exact a.trans_eq (by ring)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

/-!
## A ceiling-independent limit for the original pair ratio

The two-region estimate controls all omitted balances uniformly.
The strictly positive floor at 8 is the clock input. We use it twice,
at fixed vertices and in passing to the entire graph.
-/

noncomputable def relativeExcess (K N H : ℕ) :=
  excess K N H / visits N H 8 ^ 2

noncomputable def graphRatio (N H : ℕ) :=
  outsideFour N H / visits N H 8 ^ 2

lemma tail_relative (ε : ℝ) (e : 0 < ε) :
    ∃ B, ∀ N ≥ B, ∀ H ≥ N, ∀ K ≥ B, K ≤ H →
      |relativeExcess H N H - relativeExcess K N H| ≤ ε := by
  obtain ⟨c,hc,f⟩ := anchor_floor
  obtain ⟨A,u⟩ := eventually_atTop.mp f
  obtain ⟨B,h⟩ := absolute_tail (ε*c^2) (by positivity)
  refine ⟨max A B,fun N m H r K q v => ?_⟩
  obtain ⟨a,b⟩ := u N (by omega) H r
  have t := h N (by omega) H r K (by omega) v
  rw [relativeExcess,relativeExcess,← sub_div,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr (excess_mono N H v)) (sq_nonneg _)),
    div_le_iff₀ (pow_pos a 2)]
  rw [mul_assoc,← mul_pow] at t
  exact t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2) e.le)

variable {b : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ} {h : ℕ → ℕ}

theorem graph_excess (p : DensityList b) (g : CommonLaw μ) (w : ∀ n, n ≤ h n) :
    Tendsto (fun n => relativeExcess (h n) n (h n)) atTop (𝓝 (obstruction μ / b 8 ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have d : 0 < ε/4 := by positivity
  obtain ⟨B,a⟩ := tail_relative _ d
  obtain ⟨K,k,t⟩ := ((eventually_ge_atTop B).and ((Metric.tendsto_nhds.mp
    ((excess_limit p g).div_const (b 8 ^ 2))) _ d)).exists
  filter_upwards [eventually_ge_atTop K,(Metric.tendsto_nhds.mp (relative_list p w K))
    _ d] with n q u
  have r := a n (k.trans q) _ (w n) K k (q.trans (w n))
  rw [Real.dist_eq,abs_lt] at t u ⊢
  rw [abs_le] at r
  unfold relativeExcess at r ⊢
  constructor <;> linarith

theorem graph_limit (p : DensityList b) (g : CommonLaw μ) (w : ∀ n, n ≤ h n) :
    Tendsto (fun n => graphRatio n (h n)) atTop (𝓝 (1 + obstruction μ / b 8 ^ 2)) := by
  obtain ⟨_,_,a⟩ := anchor_floor
  apply (tendsto_const_nhds.add (graph_excess p g w)).congr'
  filter_upwards [a] with n v
  have t := (v _ (w n)).1
  change 1 + (outsideFour n (h n) - visits n (h n) 8 ^ 2) / _ = _
  rw [sub_div,div_self (by positivity : visits n (h n) 8 ^ 2 ≠ 0),graphRatio]
  ring

theorem ratio_limit (p : DensityList b) (g : CommonLaw μ) :
    Tendsto ratio atTop (𝓝 (1 + obstruction μ / b 1 ^ 2)) := by
  rw [← same_density p]
  exact graph_limit p g (h:=id) fun _ => le_rfl

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A short, full-period initial segment

For L binary digits use t=320 floor(L/350) coins. Drop
below 2^(L-14 floor(L/350)-3) by that date except for
a fraction at most 2^(-5 floor(L/350)).
-/

set_option exponentiation.threshold 800 in
theorem rare_320 (a : S ⊆ range (2^(320*m)*n))
    (p : ∀ x ∈ S, 186*m < shortcutOddCount (320*m) x) :
    (S.card:ℝ) * 2^(5*m) ≤ (2:ℝ)^(320*m)*n := by
  let r : ℝ := 7/5
  have g : 1 ≤ r := by norm_num [r]
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le g) (186*m))
  have z : ((S.card:ℝ))*r^(186*m) ≤ n*(1+r)^(320*m) := by
    calc
      _ = ∑ _x ∈ S, r^(186*m) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, r^shortcutOddCount (320*m) x := sum_le_sum fun x h =>
        pow_le_pow_right₀ g (p x h).le
      _ ≤ ∑ x ∈ range (2^(320*m)*n), r^shortcutOddCount (320*m) x :=
        sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by unfold r; positivity
      _ = _ := by rw [sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
  have h : (1+r)^(320*m)*2^(5*m) ≤ 2^(320*m)*r^(186*m) := by
    simp only [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by unfold r;positivity) (by norm_num [r]) _
  linarith only [mul_le_mul_of_nonneg_right z (show (0:ℝ) ≤ 2^(5*m) by positivity),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]



def crestDepth (L : ℕ) := 320*(L/350)
def crestDrop (L : ℕ) := L-14*(L/350)-3

def crestRare (L : ℕ) :=
  (range (2^L)).filter fun x => 186*(L/350) < shortcutOddCount (crestDepth L) x

lemma crestRare_size (L : ℕ) :
    ((crestRare L).card:ℝ) * 2^(5*(L/350)) ≤ 2^L := by
  let m := L/350
  let n := 2^(L-320*m)
  have e : (2:ℕ)^(320*m)*n = 2^L := by
    unfold n
    rw [← pow_add,show 320*m+(L-320*m)=L by unfold m;omega]
  have z : crestRare L ⊆ range (2^(320*m)*n) := by
    rw [e]
    exact filter_subset ..
  exact (rare_320 z (fun _ h => (mem_filter.mp h).2)).trans_eq (by exact_mod_cast e)

lemma crest_fall (g : 350 ≤ L) (u : x < 2^L) (p : x ∉ crestRare L) :
    T^[crestDepth L] x < 2^(crestDrop L) := by
  let m := L/350
  have b : shortcutOddCount (crestDepth L) x ≤ 186*m :=
    le_of_not_gt fun h => p (mem_filter.mpr ⟨mem_range.mpr u,h⟩)
  have k : 3^shortcutOddCount (crestDepth L) x ≤ 2^(295*m) := by
    refine (Nat.pow_le_pow_right (by decide) b).trans ?_
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have f := (SquareRootClock.shortcut_affine_bounds x (crestDepth L)).2
  rw [odds_count] at f
  have z : x + 2^crestDepth L < 2^(L+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show crestDepth L ≤ L by unfold crestDepth;omega)
    rw [pow_succ];omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^crestDepth L))
  refine (f.trans_lt ((Nat.mul_lt_mul_of_pos_left z (by positivity)).trans_le
    (Nat.mul_le_mul_right _ k))).trans_le ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold crestDepth crestDrop m;omega)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A high peak after the initial drop

At a new least dyadic level, mark sites whose first j+1
steps could return to the original sample ceiling. We count
the original inputs with any such marked first entrance.
-/

noncomputable def crestSites (L j : ℕ) :=
  (range (2^(j+1))).filter fun y => ∃ i ≤ j+1, 2^(L-2) < T^[i] y

def CrestAt (L j : ℕ) :=
  HalfAbove (2^(j+1)) (SelectedBelow (2^(j+1)) (crestSites L j))

lemma crest_few (u : j < crestDrop L) :
    ((crestSites L j).card:ℝ)*2^(14*((j+1)/350)) ≤ 2^(j+1) := by
  have g : (crestSites L j).card * 2^(L-2) ≤ 2*(2^(j+1))^2 :=
    maximal_height (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have a : (crestSites L j).card * 2^(14*((j+1)/350)) ≤ 2^(j+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(L-2))
    rw [mul_right_comm]
    refine (Nat.mul_le_mul_right _ g).trans ?_
    rw [← pow_mul,← pow_succ',← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold crestDrop at u;omega)
  exact_mod_cast a

theorem crest_site_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (L j N : ℕ), 150 ≤ j → j < crestDrop L →
      ((population (CrestAt L j) N).card:ℝ)*2^(5*(j/350)) ≤ B*N := by
  obtain ⟨B,b,r⟩ := half_power
  refine ⟨B,b,fun L j N l u => ?_⟩
  have e := r (j+1) ((j+1)/350) (by omega) (by omega)
    ((show j+1 ≤ 350*((j+1)/350+1) by omega).trans (long_ge _))
    _ (selected_rule _ _) (selected_few (crest_few u)) N
  refine le_trans ?_ e
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma crest_site_hit (p : DropsBelow (2^(j+1)) i x y) (l : 2^j ≤ y)
    (e : ∃ t ≤ j+1, 2^(L-2) < T^[t] y) : CrestAt L j x := by
  have k := p.record.start
  have m : y ∈ crestSites L j := mem_filter.mpr ⟨mem_range.mpr p.2.1,e⟩
  exact ⟨by rw [pow_succ];omega,
    (UniformPassagePower.DropsBelow.carries p le_rfl (selected_rule _ _)).mp ((selected_immediate p.2.1).mpr m)⟩

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## First crossing into the lowest dyadic interval of a finite prefix
-/

theorem crest_bottom (p : ∀ i ≤ t, 2^h ≤ T^[i] x)
    (q : ∃ i ≤ t, T^[i] x < 2^R) :
    ∃ j ∈ Ico h R, (∀ i ≤ t, 2^j ≤ T^[i] x) ∧
      ∃ i ≤ t, ∃ y, DropsBelow (2^(j+1)) i x y := by
  let P (k : ℕ) := ∃ i ≤ t, T^[i] x < 2^k
  have v : ∃ k, P k := ⟨R,q⟩
  let k := Nat.find v
  have u : k ≤ R := Nat.find_min' v q
  obtain ⟨b,w,e⟩ := (show P k from Nat.find_spec v)
  have f : h < k := by
    by_contra! a
    exact e.not_ge ((Nat.pow_le_pow_right (by decide) a).trans (p b w))
  let j := k-1
  have z : j+1=k := by unfold j;omega
  have g : ∃ i, T^[i] x < 2^k := ⟨b,e⟩
  refine ⟨j,mem_Ico.mpr (by omega),fun i l => ?_,?_⟩
  · exact le_of_not_gt (fun r => Nat.find_min v (show j < k by omega) ⟨i,l,r⟩)
  rw [z]
  exact ⟨Nat.find g,(Nat.find_min' g e).trans w,_,rfl,Nat.find_spec g,
    fun _ m => le_of_not_gt (Nat.find_min g m)⟩

lemma bottom_slow (u : 150 ≤ j) (p : ∀ r ≤ t, 2^j ≤ T^[r] x)
    (v : DropsBelow (2^(j+1)) i x y) (l : i+j+1 ≤ t) : SlowAt j x := by
  let m := j/150
  have b : 2^j ≤ y := v.1 ▸ p i (by omega)
  have r : 93*m < shortcutOddCount (150*m) y := by
    by_contra! h
    obtain ⟨k,s,g⟩ := good_crossing v.2.1 (by unfold m;omega : j+1 ≤ j+m) (by omega) h
    rw [← v.1,← Function.iterate_add_apply] at g
    exact g.not_ge (p _ (by unfold m at *;omega))
  have g := SlowAt.start (j:=j) (x:=y) (mem_filter.mpr ⟨mem_Ico.mpr ⟨b,v.2.1⟩,r⟩)
  exact SlowAt.pull v (by omega) g

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}
lemma crest_total {P : ℕ → ℕ → Prop} (b : 0 < B) (e : h ≤ L)
    (p : ∀ j ∈ Ico h L, ((population (P j) N).card:ℝ)*2^(5*(j/350)) ≤ B*N) :
    (∑ j ∈ Ico h L, ((population (P j) N).card:ℝ)) ≤
      B*N * (370/2^(5*(h/350))) := by
  have v : ∑ j ∈ Ico h L, ((population (P j) N).card:ℝ) ≤
      B*N * ∑ j ∈ Ico h L, (slowRate j - slowRate (j+1)) := by
    rw [mul_sum]
    refine sum_le_sum fun j r => ?_
    have f := (le_div_iff₀ (by positivity)).mpr (p j r)
    rw [div_eq_mul_one_div] at f
    exact f.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (slowRate_step _)) (by positivity))
  rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ e,neg_sub] at v
  exact v.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (slowRate_nn _)).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))) (by positivity))


def MarkedCrest (L j x : ℕ) := SlowAt j x ∨ CrestAt L j x

theorem marked_crest_power :
    ∃ B : ℝ, 0 < B ∧ ∀ h L N : ℕ, 1050 ≤ h →
      ((∑ j ∈ Ico h (crestDrop L), ((population (MarkedCrest L j) N).card:ℝ))) *
        2^(5*(h/350)) ≤ B*N := by
  obtain ⟨A,a,p⟩ := slow_uniform
  obtain ⟨C,c,q⟩ := crest_site_bound
  refine ⟨370*(A+C),by positivity,fun h L N u => ?_⟩
  rcases le_total h (crestDrop L) with g|g
  · have w (j : ℕ) (r : j ∈ Ico h (crestDrop L)) :
        ((population (MarkedCrest L j) N).card:ℝ)*2^(5*(j/350)) ≤ (A+C)*N := by
      obtain ⟨k,s⟩ := mem_Ico.mp r
      have z : population (MarkedCrest L j) N ⊆
          population (SlowAt j) N ∪ population (CrestAt L j) N := by
        intro x m
        obtain ⟨v,e⟩ := mem_filter.mp m
        rcases e with e|e
        · exact mem_union_left _ (mem_filter.mpr ⟨v,e⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨v,e⟩)
      have t := Nat.cast_le (α:=ℝ) |>.mpr
        ((card_le_card z).trans (card_union_le _ _))
      rw [Nat.cast_add] at t
      refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
      rw [add_mul,add_mul]
      exact add_le_add (p j (by omega) N) (q L j N (by omega) s)
    have f := crest_total (show 0 < A+C by positivity) g w
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at f
    linarith only [f]
  rw [Ico_eq_empty_of_le g,sum_empty,zero_mul]
  positivity

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A uniform ceiling for every date beyond the first block

The estimate stops at first passage below 2^h. The number
of dates in between can be unbounded.
-/

def LateCrest (h L x : ℕ) :=
  ∃ t, crestDepth L ≤ t ∧ (∀ r ≤ t, 2^h ≤ T^[r] x) ∧ 2^(L-2) < T^[t] x

lemma late_crest_mark (u : 150 ≤ h) (g : 350 ≤ L) (v : x < 2^L)
    (p : LateCrest h L x) (q : x ∉ crestRare L) :
    ∃ j ∈ Ico h (crestDrop L), MarkedCrest L j x := by
  obtain ⟨t,b,e,r⟩ := p
  obtain ⟨j,l,w,i,k,y,s⟩ := crest_bottom e ⟨_,b,crest_fall g v q⟩
  have z : 2^j ≤ y := s.1 ▸ w i k
  refine ⟨j,l,?_⟩
  rcases le_or_gt (i+j+1) t with m|m
  · exact Or.inl (bottom_slow (u.trans (mem_Ico.mp l).1) w s m)
  refine Or.inr (crest_site_hit s z ⟨t-i,by omega,?_⟩)
  rwa [← s.1,← Function.iterate_add_apply,Nat.sub_add_cancel k]

theorem late_crest_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ h L N : ℕ, N < 2^L →
      ((population (LateCrest h L) N).card:ℝ) * 2^(5*(h/350)) ≤ B*2^L := by
  obtain ⟨A,b,r⟩ := marked_crest_power
  refine ⟨1024+A,by positivity,fun h L N u => ?_⟩
  have l : (N:ℝ) ≤ 2^L := by exact_mod_cast u.le
  rcases le_or_gt L h with e|e
  · have g : population (LateCrest h L) N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x m
      obtain ⟨w,t,_,p,_⟩ := mem_filter.mp m
      exact u.not_ge (((Nat.pow_le_pow_right (by decide : 0 < 2) e).trans
        (show 2^h ≤ x from p 0 (Nat.zero_le _))).trans (mem_Icc.mp w).2)
    rw [g,card_empty,Nat.cast_zero,zero_mul]
    positivity
  rcases lt_or_ge h 1050 with f|f
  · have c : (population (LateCrest h L) N).card ≤ N :=
      (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Icc];omega)
    have t : (2:ℝ)^(5*(h/350)) ≤ 1024 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show 5*(h/350) ≤ 10 by omega)).trans_eq (by norm_num)
    rw [mul_comm _ ((2:ℝ)^_)]
    exact mul_le_mul (t.trans (le_add_of_nonneg_right b.le))
      ((Nat.cast_le.mpr c).trans l) (by positivity) (by positivity)
  have a : population (LateCrest h L) N ⊆ crestRare L ∪
      (Ico h (crestDrop L)).biUnion fun j => population (MarkedCrest L j) N := by
    intro x m
    obtain ⟨g,p⟩ := mem_filter.mp m
    by_cases q : x ∈ crestRare L
    · exact mem_union_left _ q
    obtain ⟨j,t,d⟩ := late_crest_mark (by omega) (by omega) ((mem_Icc.mp g).2.trans_lt u) p q
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,t,mem_filter.mpr ⟨g,d⟩⟩)
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card a).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at w
  refine (mul_le_mul_of_nonneg_right w (by positivity)).trans ?_
  rw [add_mul,add_mul]
  have z : ((crestRare L).card:ℝ)*2^(5*(h/350)) ≤ 2^L :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)).trans (crestRare_size L)
  exact add_le_add (z.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
    ((r h L N f).trans (mul_le_mul_of_nonneg_left l b.le))

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A tail estimate on any complete period

An upward return after t dates needs slope above 1/8
throughout the present range of scales. We only use the
comparison at the date of the return.
-/

noncomputable def crestRatio : ℝ := 39/40

lemma crestRatio_pos : 0 < crestRatio := by norm_num [crestRatio]

lemma crest_tilt (q : 2^i ≤ 8*3^j) :
    (55/39:ℝ)^i ≤ 3*(7/4:ℝ)^j := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,mul_comm i,pow_mul,mul_pow,← pow_mul (7/4:ℝ),mul_comm j,pow_mul (7/4:ℝ)]
  have z : (2:ℝ)^i ≤ 3^2*3^j := by exact_mod_cast q.trans (Nat.mul_le_mul_right _ (by decide : (8:ℕ) ≤ 3^2))
  exact ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ (55/39)^2)
    (by norm_num : (55/39:ℝ)^2 ≤ 2) i).trans z).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (3:ℝ) ≤ (7/4)^2) j) (by positivity))

lemma crest_moment (a : S ⊆ range (2^i*n))
    (p : ∀ x ∈ S, 2^i ≤ 8*3^shortcutOddCount i x) :
    (S.card:ℝ) ≤ 3*crestRatio^i*(2^i*n) := by
  let r : ℝ := 7/4
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (55/39:ℝ)^i by positivity)
  calc
    _ = ∑ _x ∈ S, (55/39:ℝ)^i := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, 3*r^shortcutOddCount i x := sum_le_sum fun x h => crest_tilt (p x h)
    _ ≤ ∑ x ∈ range (2^i*n), 3*r^shortcutOddCount i x :=
      sum_le_sum_of_subset_of_nonneg a fun _ _ _ => by unfold r; positivity
    _ = _ := by
      rw [← mul_sum,sum_shortcutOddCount_pow_dyadic,nsmul_eq_mul]
      have f : 1+r=crestRatio*2*(55/39) := by norm_num [r,crestRatio]
      rw [f,mul_pow,mul_pow]
      ring

noncomputable def crestAtDate (L i : ℕ) :=
  (range (2^L)).filter fun x => 2^(L-2) < T^[i] x

lemma crest_need (g : i ≤ L) (v : x ∈ crestAtDate L i) :
    2^i ≤ 8*3^shortcutOddCount i x := by
  obtain ⟨l,r⟩ := mem_filter.mp v
  have b := mem_range.mp l
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) g
  have a : 2^L ≤ 4*2^(L-2) := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have f := (SquareRootClock.shortcut_affine_bounds x i).2
  rw [odds_count] at f
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(L-2))
  refine ((Nat.mul_le_mul_left _ r.le).trans f).trans ?_
  rw [mul_comm 8,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma crest_date_bound (g : i ≤ L) :
    ((crestAtDate L i).card:ℝ) ≤ 3*crestRatio^i*2^L := by
  have e : (2:ℕ)^i*2^(L-i)=2^L := by rw [← pow_add,Nat.add_sub_of_le g]
  have a : crestAtDate L i ⊆ range (2^i*2^(L-i)) := by rw [e];exact filter_subset ..
  refine (crest_moment a (fun _ m => crest_need g m)).trans_eq ?_
  congr 1
  exact_mod_cast e

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A tail in the clock and a separate tail at the lower cutoff

Both tails are uniform in the size of the starting sample.
-/

lemma crest_date_sum (k L : ℕ) :
    (∑ i ∈ Ico k L, ((crestAtDate L i).card:ℝ)) ≤
      120*crestRatio^k*2^L := by
  have b := crestRatio_pos
  rcases le_total k L with u|u
  · let f := fun i : ℕ => 120*crestRatio^i*2^L
    have e : (∑ i ∈ Ico k L, ((crestAtDate L i).card:ℝ)) ≤
        ∑ i ∈ Ico k L, (f i-f (i+1)) := by
      refine sum_le_sum fun i m => (crest_date_bound (mem_Ico.mp m).2.le).trans_eq ?_
      unfold f
      rw [pow_succ]
      generalize crestRatio^i = w
      unfold crestRatio
      ring
    rw [sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub _ u,neg_sub] at e
    exact e.trans (sub_le_self _ (by unfold f;positivity))
  rw [Ico_eq_empty_of_le u,sum_empty]
  positivity

def AboveAgain (h L k x : ℕ) :=
  ∃ t, k ≤ t ∧ (∀ r ≤ t, 2^h ≤ T^[r] x) ∧ 2^(L-2) < T^[t] x

lemma again_union (v : N < 2^L) :
    population (AboveAgain h L k) N ⊆
      ((Ico k L).biUnion fun i => crestAtDate L i) ∪ population (LateCrest h L) N := by
  intro x r
  obtain ⟨l,t,u,p,q⟩ := mem_filter.mp r
  rcases lt_or_ge t (crestDepth L) with f|f
  · have g : t < L := by unfold crestDepth at f;omega
    exact mem_union_left _ (mem_biUnion.mpr ⟨t,mem_Ico.mpr ⟨u,g⟩,
      mem_filter.mpr ⟨mem_range.mpr ((mem_Icc.mp l).2.trans_lt v),q⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨l,t,f,p,q⟩)

theorem above_again :
    ∃ B : ℝ, 0 < B ∧ ∀ h L k N : ℕ, N < 2^L →
      ((population (AboveAgain h L k) N).card:ℝ) ≤
        (120*crestRatio^k+B/2^(5*(h/350)))*2^L := by
  obtain ⟨B,b,r⟩ := late_crest_bound
  refine ⟨B,b,fun h L k N v => ?_⟩
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (again_union (h:=h) (k:=k) v)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at w
  rw [add_mul,div_mul_eq_mul_div]
  exact w.trans (add_le_add (crest_date_sum _ _) ((le_div_iff₀ (by positivity)).mpr (r _ _ _ v)))

lemma crest_ratio_zero : Tendsto (fun k : ℕ => crestRatio^k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one crestRatio_pos.le (by norm_num [crestRatio])

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A ceiling relative to the original input

The mark stops before the first crossing below 2^h.
-/

def Rebound (h k x : ℕ) :=
  ∃ t, k ≤ t ∧ (∀ r ≤ t, 2^h ≤ T^[r] x) ∧ x < 2*T^[t] x

lemma Rebound.octave (p : Rebound h k x) (q : 1 ≤ h) (e : 2^j ≤ x) :
    AboveAgain h (j+1) k x := by
  obtain ⟨t,u,r,b⟩ := p
  refine ⟨t,u,r,?_⟩
  rcases Nat.eq_zero_or_pos j with a|a
  · rw [a,show 0+1-2=0 by decide,pow_zero]
    exact (by decide : 1 < 2^1).trans_le
      ((Nat.pow_le_pow_right (by decide) q).trans (r t le_rfl))
  have g : 2^j = 2*2^(j+1-2) := by
    rw [← pow_succ',show j+1-2+1=j by omega]
  omega

lemma rebound_on_range (u : 1 ≤ h)
    (w : ∀ j N, N < 2^j → ((population (AboveAgain h j k) N).card:ℝ) ≤ C*2^j)
    (b : 0 ≤ C) (L N : ℕ) (g : N < 2^L) :
    ((population (Rebound h k) N).card:ℝ) ≤ 2*C*2^L := by
  induction L generalizing N with
  | zero =>
    rw [pow_zero] at g
    have e : population (Rebound h k) N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x m
      have := mem_Icc.mp (mem_filter.mp m).1
      omega
    rw [e,card_empty,Nat.cast_zero]
    positivity
  | succ j ih =>
    have a : population (Rebound h k) N ⊆
        population (Rebound h k) (min N (2^j-1)) ∪
          population (AboveAgain h (j+1) k) N := by
      intro x r
      obtain ⟨e,p⟩ := mem_filter.mp r
      rcases lt_or_ge x (2^j) with z|z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr
          ⟨(mem_Icc.mp e).1,le_min (mem_Icc.mp e).2 (by omega)⟩,p⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨e,p.octave u z⟩)
    have t := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_le_card a).trans (card_union_le _ _))
    rw [Nat.cast_add] at t
    have l : min N (2^j-1) < 2^j := by
      have : 0 < (2:ℕ)^j := by positivity
      omega
    refine t.trans ((add_le_add (ih _ l) (w _ _ g)).trans_eq ?_)
    rw [pow_succ]
    ring

theorem rebound_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ h k N : ℕ, 1 ≤ h →
      ((population (Rebound h k) N).card:ℝ) ≤
        (480*crestRatio^k+B/2^(5*(h/350)))*N := by
  obtain ⟨B,b,r⟩ := above_again
  refine ⟨4*B,by positivity,fun h k N u => ?_⟩
  rcases Nat.eq_zero_or_pos N with v|v
  · simp [v,population]
  have z := crestRatio_pos
  have t := rebound_on_range u (fun j N => r h j k N) (by positivity) (peakBits N) N (peak_bits_high N)
  have f : (2:ℝ)^peakBits N ≤ 2*N := by exact_mod_cast peak_low v
  refine t.trans ((mul_le_mul_of_nonneg_left f (by positivity)).trans_eq ?_)
  ring

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A quantitative delayed descent in the shortcut clock
-/

def TimedFall (h L k x : ℕ) :=
  ∃ t ≤ 150*L, T^[t] x < 2^h ∧ ∀ i, k < i → i ≤ t → 2*T^[i] x ≤ x

lemma timed_fall (p : ¬LateThrough h L x) (q : ¬Rebound h k x) : TimedFall h L k x := by
  unfold LateThrough at p
  push Not at p
  obtain ⟨b,u,e⟩ := p
  have z : ∃ t, T^[t] x < 2^h := ⟨b,e⟩
  let t := Nat.find z
  have f : T^[t] x < 2^h := Nat.find_spec z
  have r : ∀ i < t, 2^h ≤ T^[i] x := fun _ v => le_of_not_gt (Nat.find_min z v)
  refine ⟨t,(Nat.find_min' z e).trans u,f,fun i l g => ?_⟩
  by_contra! a
  rcases lt_or_eq_of_le g with v|v
  · exact q ⟨i,l.le,fun _ w => r _ (w.trans_lt v),a⟩
  have w := f.trans_le (r (t-1) (by omega))
  rw [v] at a
  exact q ⟨t-1,by omega,fun _ s => r _ (by omega),by omega⟩

lemma crest_pop : x ∈ population P N ↔ x ∈ Icc 1 N ∧ P x := mem_filter

theorem timed_fall_power :
    ∃ B : ℝ, 0 < B ∧ ∀ h L k N : ℕ, 1 ≤ h → N < 2^L →
      ((population (fun x => ¬TimedFall h L k x) N).card:ℝ) ≤
        (480*crestRatio^k+B/2^(5*(h/350)))*N := by
  obtain ⟨A,a,p⟩ := late_power
  obtain ⟨B,b,r⟩ := rebound_bound
  refine ⟨B+A,by positivity,fun h L k N u v => ?_⟩
  have z : population (fun x => ¬TimedFall h L k x) N ⊆
      population (Rebound h k) N ∪ population (LateThrough h L) N := by
    intro x m
    obtain ⟨f,g⟩ := crest_pop.mp m
    by_cases q : Rebound h k x
    · exact mem_union_left _ (mem_filter.mpr ⟨f,q⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨f,Classical.byContradiction fun t => g (timed_fall t q)⟩)
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card z).trans (card_union_le _ _))
  rw [Nat.cast_add] at w
  have y := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(5*(h/350)))).mpr (p _ _ _ v)
  exact w.trans ((add_le_add (r _ _ _ u) y).trans_eq (by ring))

lemma TimedFall.descent (p : TimedFall h L k x) : Descent 2 (k+1) (2^h) x := by
  obtain ⟨t,_,e,v⟩ := p
  exact ⟨t,e.le,v⟩

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A finite formula for the ordinary height restriction

At date zero test the start. At each subsequent shortcut
date test twice that state. This restores every omitted
odd peak and repeats the old height at an even step.
-/

def crestFactor (i : ℕ) := if i=0 then 1 else 2

def crestScale (k i x : ℕ) :=
  crestFactor i * 3^shortcutOddCount i x * 2^(k-i)

def crestMax (k x : ℕ) := (range (k+1)).sup (fun i => crestScale k i x)

def UnderCrest (k H x : ℕ) := ∀ i ≤ k, crestFactor i * T^[i] x ≤ H

noncomputable def crestRows (N H k : ℕ) :=
  (Icc 1 N).filter (UnderCrest k H)

lemma crestMax_low (k x : ℕ) : 2^k ≤ crestMax k x := by
  have q : crestScale k 0 x ≤ crestMax k x :=
    le_sup (f:=fun i => crestScale k i x) (mem_range.mpr (by omega : 0 < k+1))
  simpa [crestScale,crestFactor,shortcutOddCount] using q

lemma crestMax_pos (k x : ℕ) : 0 < crestMax k x :=
  lt_of_lt_of_le (by positivity) (crestMax_low k x)

lemma crestMax_period (k x u : ℕ) : crestMax k (x+2^k*u) = crestMax k x := by
  apply sup_congr rfl
  intro i h
  have q := mem_range.mp h
  have b : 2^k*u = 2^i*(2^(k-i)*u) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ k)]
  rw [crestScale,b,shortcutOddCount_add_pow]
  rfl

lemma crest_sandwich (v : i ≤ k) :
    crestScale k i x*x ≤ 2^k*(crestFactor i*T^[i] x) ∧
    2^k*(crestFactor i*T^[i] x) ≤ crestScale k i x*(x+2^k) := by
  obtain ⟨p,q⟩ := SquareRootClock.shortcut_affine_bounds x i
  rw [odds_count] at p q
  have z : 2^k*(crestFactor i*T^[i] x) =
      (crestFactor i*2^(k-i))*(2^i*T^[i] x) := by
    rw [← mul_assoc (crestFactor i*_),mul_assoc (crestFactor i),← pow_add,
      Nat.sub_add_cancel v]
    ring
  rw [z,crestScale,mul_right_comm (crestFactor i) (3^_) _,mul_assoc]
  constructor
  · exact Nat.mul_le_mul_left _ p
  rw [mul_assoc (crestFactor i*_) (3^_)]
  exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) v) _)))

lemma UnderCrest.upper (p : UnderCrest k H x) :
    crestMax k x*x ≤ 2^k*H := by
  obtain ⟨i,u,e⟩ := exists_mem_eq_sup (range (k+1))
    (nonempty_range_iff.mpr (by omega)) (fun i => crestScale k i x)
  have l := Nat.le_of_lt_succ (mem_range.mp u)
  rw [crestMax,e]
  exact (crest_sandwich l).1.trans (Nat.mul_le_mul_left _ (p i l))

lemma crest_below (p : crestMax k x*(x+2^k) ≤ 2^k*H) : UnderCrest k H x := by
  intro i l
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^k)
  have g : crestScale k i x ≤ crestMax k x :=
    le_sup (f:=fun i => crestScale k i x) (mem_range.mpr (by omega : i < k+1))
  exact ((crest_sandwich l).2.trans (Nat.mul_le_mul_right _ g)).trans p

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## Count the initial segments of the 2^k columns

If D is the largest scaled slope on a column, the actual
number through height N differs from N/D by at most two.
-/

noncomputable def crestColumn (k N r : ℕ) :=
  (range N).filter fun i => 2^k*i+r+1 ∈ crestRows N N k

lemma crestColumn_high (k N r : ℕ) :
    crestColumn k N r ⊆ range (N/crestMax k (r+1)+1) := by
  intro i h
  have b := (mem_filter.mp (mem_filter.mp h).2).2.upper
  rw [show 2^k*i+r+1=r+1+2^k*i by omega,crestMax_period] at b
  rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (crestMax_pos _ _)]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^k)
  calc
    _ = crestMax k (r+1) * (2^k*i) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_add_left _ (r+1))).trans b

lemma crestColumn_low (q : r < 2^k) (N : ℕ) :
    range (N/crestMax k (r+1)-1) ⊆ crestColumn k N r := by
  intro i m
  have p := mem_range.mp m
  have e : crestMax k (r+1)*(i+2) ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (crestMax_pos _ _)).mp (by omega)
  have f := (Nat.mul_le_mul_right _ (crestMax_low k (r+1))).trans e
  rw [Nat.mul_add] at f
  have a : i ≤ 2^k*i := Nat.le_mul_of_pos_left i (by positivity)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr
    ⟨mem_Icc.mpr (by omega),crest_below ?_⟩⟩
  rw [show 2^k*i+r+1=r+1+2^k*i by omega,crestMax_period]
  calc
    _ ≤ crestMax k (r+1)*(2^k*(i+2)) :=
      Nat.mul_le_mul_left _ (by rw [Nat.mul_add];omega)
    _ = 2^k*(crestMax k (r+1)*(i+2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e

lemma crestColumn_bound (q : r < 2^k) (N : ℕ) :
    |((crestColumn k N r).card:ℝ) - (N:ℝ)/crestMax k (r+1)| ≤ 2 := by
  let D := crestMax k (r+1)
  have z : 0 < D := crestMax_pos _ _
  have g : (0:ℝ) < D := by exact_mod_cast z
  have l := card_le_card (crestColumn_low q N)
  have u := card_le_card (crestColumn_high k N r)
  rw [card_range] at l u
  change N/D-1 ≤ _ at l
  have a : (N:ℝ) < (D:ℝ)*((crestColumn k N r).card+2) := by
    exact_mod_cast (Nat.lt_mul_div_succ N z).trans_le
      (Nat.mul_le_mul_left D (show N/D+1 ≤ (crestColumn k N r).card+2 by omega))
  have b : (↑(crestColumn k N r).card:ℝ) ≤ ((N/D:ℕ):ℝ)+1 := by exact_mod_cast u
  have v : (D:ℝ)*((N/D:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N D
  change |((crestColumn k N r).card:ℝ) - (N:ℝ)/D| ≤ 2
  rw [abs_le]
  constructor
  · have w : (N:ℝ)/D < (crestColumn k N r).card+2 :=
      (div_lt_iff₀ g).mpr (by linarith only [a])
    linarith only [w]
  have w : ((N/D:ℕ):ℝ) ≤ (N:ℝ)/D := (le_div_iff₀ g).mpr (by linarith only [v])
  linarith only [w,b]

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A finite rational approximation for the diagonal height law
-/

noncomputable def crestShare (k : ℕ) : ℝ :=
  ∑ r ∈ range (2^k), 1/(crestMax k (r+1):ℝ)

lemma crestRows_sum (N k : ℕ) :
    ((crestRows N N k).card:ℝ) =
      ∑ r ∈ range (2^k), ((crestColumn k N r).card:ℝ) := by
  have g : crestRows N N k ⊆ Icc 1 N := filter_subset ..
  have e := grid_sum_on (Nat.two_pow_pos k) g (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one,sum_boole,crestColumn] using e

lemma crestShare_err (k N : ℕ) :
    |((crestRows N N k).card:ℝ) - N*crestShare k| ≤ (2:ℝ)^(k+1) := by
  rw [crestRows_sum,crestShare,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have e := sum_le_sum (s:=range (2^k)) fun r m => crestColumn_bound (mem_range.mp m) N
  simpa only [← mul_div_assoc,mul_one,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,
    Nat.cast_ofNat,pow_succ] using e

theorem crestShare_limit (k : ℕ) :
    Tendsto (fun N : ℕ => ((crestRows N N k).card:ℝ)/N) atTop (𝓝 (crestShare k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (2:ℝ)^(k+1)/n) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with n e
  have g : (0:ℝ) < n := by exact_mod_cast e
  rw [Real.norm_eq_abs,div_sub' g.ne',abs_div,abs_of_pos g]
  exact div_le_div_of_nonneg_right (crestShare_err k n) g.le

lemma crestShare_anti : Antitone crestShare := by
  intro i j h
  refine le_of_tendsto_of_tendsto' (crestShare_limit j) (crestShare_limit i) fun n => ?_
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  exact fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,
    fun t u => (mem_filter.mp m).2 t (u.trans h)⟩

lemma crestShare_top (k : ℕ) : crestShare k ≤ 1 := by
  have q := crestShare_anti (Nat.zero_le k)
  exact q.trans (by norm_num [crestShare,crestMax,crestScale,crestFactor,shortcutOddCount])

lemma crestShare_nn (k : ℕ) : 0 ≤ crestShare k := by
  unfold crestShare
  positivity

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A closed interval for the limiting constant from any finite depth
-/

lemma crestRows_diff (q : 2 ≤ L) (v : N < 2^L) (u : 2^L ≤ 2*N) (z : j < L) :
    crestRows N N k ⊆ crestRows N N j ∪
      (Ico k L).biUnion fun i => crestAtDate L i := by
  intro x r
  by_cases a : x ∈ crestRows N N j
  · exact mem_union_left _ a
  obtain ⟨e,g⟩ := mem_filter.mp r
  have b : ¬UnderCrest j N x := fun t => a (mem_filter.mpr ⟨e,t⟩)
  unfold UnderCrest at b
  push Not at b
  obtain ⟨i,t,h⟩ := b
  have l : k < i := lt_of_not_ge (fun d => h.not_ge (g _ d))
  rw [crestFactor,ite_eq_right (by omega : i ≠ 0)] at h
  have d : 2^L = 4*2^(L-2) := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add,show 2+(L-2)=L by omega]
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨l.le,by omega⟩,
    mem_filter.mpr ⟨mem_range.mpr ((mem_Icc.mp e).2.trans_lt v),by omega⟩⟩)

lemma crest_pair_bound (k j : ℕ) :
    crestShare k ≤ crestShare j + 240*crestRatio^k := by
  refine le_of_tendsto_of_tendsto (crestShare_limit k)
    ((crestShare_limit j).add_const _) ?_
  filter_upwards [eventually_ge_atTop (max 2 (2^j))] with n p
  let L := peakBits n
  have l : 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ n by omega)
  have f : j < L := Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega))
  have g : 2^L ≤ 2*n := peak_low (by omega)
  have w := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (crestRows_diff (k:=k) (by unfold L peakBits;omega : 2 ≤ L)
      (peak_bits_high n) g f)).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
  rw [Nat.cast_add,Nat.cast_sum] at w
  have e : (2:ℝ)^L ≤ 2*n := by exact_mod_cast g
  have a := crestRatio_pos
  have t := (crest_date_sum k L).trans (mul_le_mul_of_nonneg_left e (by positivity))
  have u : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_right _ u
  rw [add_mul,div_mul_cancel₀ _ u.ne',div_mul_cancel₀ _ u.ne']
  linarith only [w,t]

noncomputable def crestConstant : ℝ := ⨅ k, crestShare k

theorem crest_converges : Tendsto crestShare atTop (𝓝 crestConstant) :=
  tendsto_atTop_ciInf crestShare_anti
    ⟨0,fun _ h => by obtain ⟨k,rfl⟩ := h;exact crestShare_nn k⟩

theorem crest_interval (k : ℕ) :
    crestShare k - 240*crestRatio^k ≤ crestConstant ∧ crestConstant ≤ crestShare k := by
  constructor
  · exact ge_of_tendsto' crest_converges (fun j => sub_le_iff_le_add.mpr (crest_pair_bound k j))
  exact le_of_tendsto crest_converges ((eventually_ge_atTop k).mono fun _ m => crestShare_anti m)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## A lower bound independent of any orbit calculation
-/

lemma crestMax_good (q : ¬BigSlope 2 1 k x) : crestMax k x ≤ 4*2^k := by
  apply Finset.sup_le
  intro i m
  have v := Nat.le_of_lt_succ (mem_range.mp m)
  have f : 3^shortcutOddCount i x ≤ 2*2^i := by
    have e : ¬2*2^i ≤ 1*3^shortcutOddCount i x := fun t => q ⟨i,v,t⟩
    omega
  calc
    _ ≤ 2*(2*2^i)*2^(k-i) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by unfold crestFactor;split <;> decide) f)
    _ = _ := by
      rw [← mul_assoc, mul_assoc (2*2) _ _,← pow_add,Nat.add_sub_of_le v]
      rfl

lemma crest_good_count (k : ℕ) :
    2^k ≤ 2*((range (2^k)).filter fun r => ¬BigSlope 2 1 k (r+1)).card := by
  let A (r : ℕ) := BigSlope 2 1 k (r+1)
  let S := (range (2^k)).filter A
  let B := S.image (fun r => r+1)
  have a : B ⊆ Ico 1 (1+1*2^k) := by
    intro x h
    obtain ⟨r,m,rfl⟩ := mem_image.mp h
    have := mem_range.mp (mem_filter.mp m).1
    exact mem_Ico.mpr (by omega)
  have f : ∀ x ∈ B, BigSlope 2 1 k x := by
    intro x h
    obtain ⟨r,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp m).2
  have e := maximal_slope a f
  have b : B.card = S.card := card_image_of_injective _ (fun x y h => by omega)
  rw [b] at e
  have g := card_filter_add_card_filter_not (s:=range (2^k)) A
  rw [card_range] at g
  unfold S A at *
  omega

lemma crestShare_floor (k : ℕ) : 1/8 ≤ crestShare k := by
  let S := (range (2^k)).filter fun r => ¬BigSlope 2 1 k (r+1)
  have q : (2:ℝ)^k ≤ 2*S.card := by exact_mod_cast crest_good_count k
  calc
    _ ≤ ∑ _r ∈ S, (1:ℝ)/(4*2^k) := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith only [q]
    _ ≤ ∑ r ∈ S, (1:ℝ)/crestMax k (r+1) := by
      refine sum_le_sum fun r m => one_div_le_one_div_of_le ?_ ?_
      · exact_mod_cast crestMax_pos k (r+1)
      exact_mod_cast crestMax_good (mem_filter.mp m).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)

theorem crest_constant_bounds : 1/8 ≤ crestConstant ∧ crestConstant ≤ 1 :=
  ⟨ge_of_tendsto' crest_converges crestShare_floor,le_of_tendsto' crest_converges crestShare_top⟩

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## Recover all the ordinary visits that fit under a diagonal ceiling
-/

lemma crest_of_visible (v : Visible (2*k) H x) : UnderCrest k H x := by
  intro i l
  cases i with
  | zero => simpa [crestFactor] using v 0 (Nat.zero_le _)
  | succ i =>
    obtain ⟨j,u,e⟩ := visible_clock x i
    rw [crestFactor,ite_eq_right (by omega : i+1 ≠ 0),Function.iterate_succ_apply']
    rcases Nat.even_or_odd (T^[i] x) with a|a
    · have h := v j (by omega)
      rw [e] at h
      rw [T,ite_eq_left a]
      omega
    have h := v (j+1) (by omega)
    rw [Function.iterate_succ_apply',e,collatzStep,ite_eq_right (Nat.not_even_iff_odd.mpr a)] at h
    rwa [T_odd a]

lemma UnderCrest.low (v : UnderCrest k H x) (g : TimedFall h L k x) : Low H (2^h) x := by
  obtain ⟨t,_,e,b⟩ := g
  have a : x ≤ H := by simpa [crestFactor] using v 0 (Nat.zero_le _)
  refine ⟨T^[t] x,e.le,?_⟩
  suffices ∀ i ≤ t, Inside H x (T^[i] x) from this t le_rfl
  intro i
  induction i with
  | zero => exact fun _ => Inside.refl a
  | succ i ih =>
    intro u
    have w := ih (by omega)
    have q : 2*T^[i+1] x ≤ H := by
      rcases le_or_gt (i+1) k with p|p
      · simpa only [crestFactor,ite_eq_right (by omega : i+1 ≠ 0)] using v (i+1) p
      exact (b _ p u).trans a
    rw [Function.iterate_succ_apply'] at q ⊢
    exact w.trans (inside_step_of_peak (inside_end w) q)

lemma inside_crest (g : Visible (2*k) H z) (v : Inside H x z) : UnderCrest k H x := by
  apply crest_of_visible
  obtain ⟨i,e,p⟩ := v
  intro j u
  rcases le_or_gt j i with l|l
  · exact p j l
  have q := g (j-i) (by omega)
  rwa [← e,← Function.iterate_add_apply,Nat.sub_add_cancel l.le] at q

lemma low_transfer (p : Low H K x) (g : ∀ a ≤ K, reachesTarget z a → Inside H a z)
    (v : reachesTarget z x) : Inside H x z := by
  obtain ⟨y,l,h⟩ := p
  obtain ⟨i,r,b⟩ := h
  obtain ⟨j,m⟩ := v
  rcases le_or_gt j i with t|t
  · exact ⟨j,m,fun u q => b u (q.trans t)⟩
  exact Inside.trans ⟨i,r,b⟩ (g y l
    ⟨j-i,by rwa [← r,← Function.iterate_add_apply,Nat.sub_add_cancel t.le]⟩)

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

/-!
## Each surviving prefix respects the full visit densities
-/

lemma crestRows_initial (N H k : ℕ) : Initial (2^k) (crestRows N H k) := by
  intro r _ u v h w
  obtain ⟨b,e⟩ := mem_filter.mp w
  have g : 2^k*v+r+1 = 2^k*u+r+1 + 2^k*(v-u) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (2^k) h
    omega
  rw [g] at b e
  refine mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by omega,by have := (mem_Icc.mp b).2;omega⟩,fun i l => ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ ?_) (e i l)
  have f : 2^k*(v-u) = 2^i*(2^(k-i)*(v-u)) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l]
  rw [f]
  change shortcutStep^[i] _ ≤ shortcutStep^[i] _
  rw [shortcutIterate_add_pow]
  exact Nat.le_add_right .. 

theorem crestRows_calibrate (g : Calm P) (u : HasDensity P c) (k : ℕ) :
    Tendsto (fun n : ℕ => (((crestRows n n k).filter P).card:ℝ)/n)
      atTop (𝓝 (crestShare k*c)) := by
  have f : Tendsto (fun n : ℕ => bias P c (crestRows n n k)/n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε e
    obtain ⟨B,h⟩ := calm_bias g u (Nat.two_pow_pos k) (ε/2) (half_pos e)
    filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with n l d
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
    exact ((div_le_iff₀ (by positivity)).mpr
      (h n l _ (filter_subset ..) (crestRows_initial n n k))).trans_lt (half_lt_self e)
  have d := f.add ((crestShare_limit k).mul_const c)
  rw [zero_add] at d
  exact d.congr fun n => by rw [bias_eq]; ring

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

variable {F : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-!
## A quantitative comparison with the unrestricted visit event
-/

lemma crest_read (w : Visible (2*k) H z)
    (q : ∀ a ≤ 2^h, reachesTarget z a → Inside H a z) (N L : ℕ) :
    |visits N H z - (((crestRows N H k).filter (reachesTarget z)).card:ℝ)| ≤
      ((population (fun x => ¬TimedFall h L k x) N).card:ℝ) := by
  let S := (Icc 1 N).filter fun x => z ∈ path H x
  let A := (crestRows N H k).filter (reachesTarget z)
  let E := population (fun x => ¬TimedFall h L k x) N
  have g : visits N H z = S.card := by
    unfold S
    rw [visits,card_filter,Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases v : z ∈ path H x <;> simp [mark,flag,v]
  have l : S ⊆ A := by
    intro x m
    obtain ⟨r,t⟩ := mem_filter.mp m
    have e := mem_path.mp t
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,inside_crest w e⟩,path_hit e⟩
  have r : A ⊆ S ∪ E := by
    intro x m
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨i,p⟩ := mem_filter.mp u
    by_cases b : TimedFall h L k x
    · exact mem_union_left _ (mem_filter.mpr
        ⟨i,mem_path.mpr (low_transfer (p.low b) q v)⟩)
    exact mem_union_right _ (crest_pop.mpr ⟨i,b⟩)
  rw [g,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (card_le_card l))),neg_sub,sub_le_iff_le_add]
  rw [add_comm]
  exact_mod_cast ((card_le_card r).trans (card_union_le _ _))

theorem crest_read_error :
    ∃ B : ℝ, 0 < B ∧ ∀ h k z : ℕ, 1 ≤ h →
    ∀ᶠ N in atTop, ∀ H ≥ N,
      |visits N H z/N - (((crestRows N H k).filter (reachesTarget z)).card:ℝ)/N| ≤
        480*crestRatio^k+B/2^(5*(h/350)) := by
  obtain ⟨B,b,r⟩ := timed_fall_power
  refine ⟨B,b,fun h k z u => ?_⟩
  obtain ⟨A,a⟩ := eventually_atTop.mp (all_low_hits (2^h) z)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (4^(2*k)*z),
    eventually_gt_atTop 0] with n l d t H p
  have w : Visible (2*k) H z := fun i v => (forward_magnitude z i).trans
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) v)).trans (d.trans p))
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),div_le_iff₀ (by positivity)]
  exact (crest_read w (a H (l.trans p)) n (peakBits n)).trans (r _ _ _ _ u (peak_bits_high n))

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

variable {F : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-!
## The fraction of visits captured at the sample height
-/

lemma crest_cost (b : 0 < B) (k : ℕ) :
    480*crestRatio^k+B/(2:ℝ)^(5*(350*k/350)) ≤ (480+B)*crestRatio^k := by
  rw [add_mul,show 350*k/350=k by omega,pow_mul,div_eq_mul_inv,← inv_pow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num [crestRatio]) _) b.le)

lemma crest_approx (p : DensityList F) :
    ∃ B : ℝ, 0 < B ∧ ∀ k z : ℕ, 1 ≤ k → ∀ᶠ n : ℕ in atTop,
      |visits n n z/n - crestShare k*F z| ≤ B*crestRatio^k := by
  obtain ⟨B,b,r⟩ := crest_read_error
  refine ⟨481+B,by positivity,fun k z l => ?_⟩
  have q := crestRows_calibrate (target_calm z) (calm_density (target_calm z) (p z)) k
  have t := crestRatio_pos
  filter_upwards [r (350*k) k z (by omega),Metric.tendsto_nhds.mp q
    (crestRatio^k) (by positivity)] with n u v
  rw [Real.dist_eq] at v
  exact (abs_sub_le _ _ _).trans ((add_le_add
    ((u n le_rfl).trans (crest_cost b k)) v.le).trans_eq (by ring))

theorem diagonal_visit (p : DensityList F) (z : ℕ) :
    Tendsto (fun n : ℕ => visits n n z/n) atTop (𝓝 (crestConstant*F z)) := by
  obtain ⟨B,b,r⟩ := crest_approx p
  have e : Tendsto (fun k : ℕ => B*crestRatio^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using crest_ratio_zero.const_mul B
  rw [Metric.tendsto_nhds]
  intro ε u
  obtain ⟨k,h,a,c⟩ := ((eventually_ge_atTop 1).and
    ((e.eventually (gt_mem_nhds (half_pos u))).and
      (Metric.tendsto_nhds.mp (crest_converges.mul_const (F z)) _ (half_pos u)))).exists
  filter_upwards [r k z h] with n v
  rw [Real.dist_eq] at c ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (v.trans_lt a) c).trans_eq (add_halves ε))

end CollatzConjecture.Ceiling.DiagonalVisibility

namespace CollatzConjecture.Ceiling.DiagonalVisibility
open Finset Filter Topology InvariantDensity TaoDensity FirstExitPredecessors Fork Frontier StationaryShell NeighbourSlopeWalk PassageCount ComponentContrast HighComponentPower UniformPassagePower CommonOrbitPower CertifiedTargetMargin PeakContrast
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r J : ℕ}

variable {S : Finset ℕ} {P : ℕ → Prop} {c B C D : ℝ} {h : ℕ}

variable {f : ℕ → ℝ} {M' : ℝ}

variable {U k b : ℕ} {g : ℕ → ℝ}

variable {W V D₁ D₂ : ℕ} {r₁ : ℝ}

variable {F : ℕ → ℝ} {μ : (Set ℕ → Prop) → ℝ}

/-!
## Recover the magnet in the original sample normalization
-/

theorem diagonal_balance (p : DensityList F) (z : ℕ) :
    Tendsto (fun n : ℕ => balanceAt n n z/(n:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * targetBalance F z)) := by
  have v := ((diagonal_visit p z).pow 2).sub (tendsto_finsetSum
    (f:=fun a n => (visits n n a/n)^2) (a:=fun a => (crestConstant*F a)^2)
    (parents (2*z) z) fun a _ => (diagonal_visit p a).pow 2)
  simp only [mul_pow,← mul_sum,← mul_sub,targetBalance] at v ⊢
  apply v.congr'
  filter_upwards [eventually_ge_atTop (2*z)] with n r
  simp only [balanceAt,parents_full r,sub_div,sum_div,div_pow]

theorem diagonal_list (p : DensityList F) (K : ℕ) :
    Tendsto (fun n : ℕ => excess K n n / (n:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * targetExcess K F)) := by
  have v := (tendsto_finsetSum (f:=fun z n => |balanceAt n n z/(n:ℝ)^2|)
    (a:=fun z => |crestConstant^2*targetBalance F z|) ((range (K+1)).erase 4)
    (fun z _ => (diagonal_balance p z).abs)).sub ((diagonal_visit p 8).pow 2)
  have f (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg _)
  simp only [abs_div,abs_mul,f,div_pow,mul_pow,← sum_div,← mul_sum,
    ← mul_sub,← sub_div] at v
  exact v

theorem diagonal_full (p : DensityList F) (g : CommonLaw μ) :
    Tendsto (fun n : ℕ => excess n n n / (n:ℝ)^2) atTop
      (𝓝 (crestConstant^2 * obstruction μ)) := by
  have t := (graph_excess p g (h:=id) (fun _ => le_rfl)).mul ((diagonal_visit p 8).pow 2)
  have s : 0 < F 8 := unit_anchor p (by decide) (by decide)
  rw [mul_pow,div_mul_eq_mul_div,mul_comm (crestConstant^2) _,← mul_assoc,
    mul_right_comm, mul_div_cancel_right₀ _ (pow_pos s 2).ne',mul_comm] at t
  obtain ⟨_,_,a⟩ := anchor_floor
  refine t.congr' ?_
  filter_upwards [a] with n q
  have l := (q n le_rfl).1
  change excess n n n / visits n n 8 ^ 2 * (visits n n 8/n)^2 = _
  rw [div_pow,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos l 2).ne']

theorem diagonal_equivalence :
    Tendsto (fun n : ℕ => excess n n n / (n:ℝ)^2) atTop (𝓝 0) ↔
      ∀ n : ℕ, 0 < n → ∃ j : ℕ, collatzStep^[j] n = 1 := by
  obtain ⟨F,p⟩ := density_list
  obtain ⟨μ,g⟩ := common_law
  have t := diagonal_full p g
  have r : 0 < crestConstant := lt_of_lt_of_le (by norm_num) crest_constant_bounds.1
  rw [← obstruction_zero_iff g]
  constructor
  · intro l
    exact (mul_eq_zero.mp (tendsto_nhds_unique t l)).resolve_left (pow_pos r 2).ne'
  intro q
  rwa [q,mul_zero] at t

end CollatzConjecture.Ceiling.DiagonalVisibility
