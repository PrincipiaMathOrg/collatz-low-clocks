import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From fixed first-landing laws to adaptive cut capacities

The analytical inputs are explicit. FixedLaw concerns a fixed label at
a time. Tight controls the missing mass for the unlabelled finite data.
The same limiting error then holds uniformly on every admissible cut.
At unit capacity the deficit converges to the square of the complement
of the anchored fraction. No bound on that fraction is assumed here.
-/

namespace CollatzConjecture.CriticalFlow
open Classical

abbrev Label := ℕ → Prop

def Invariant (c : Label) := ∃ M : ℕ, ∀ x : ℕ, M < x → (c x ↔ c (shortcutStep x))

def Seen (M D x : ℕ) := ∃ i ≤ D, shortcutStep^[i] x ≤ M

def Follows (c : Label) (D x : ℕ) := ∀ i ≤ D, c x ↔ c (shortcutStep^[i] x)

/-- Read the colour at the first landing in [0,M]. A miss has no witness. -/
def recolor (M : ℕ) (a : Fin (M+1) → Bool) : Label :=
  fun x => ∃ i : ℕ, ∃ hit : shortcutStep^[i] x ≤ M,
    (∀ j < i, M < shortcutStep^[j] x) ∧
      a ⟨shortcutStep^[i] x, Nat.lt_succ_of_le hit⟩ = true

noncomputable def record (M : ℕ) (c : Label) : Fin (M+1) → Bool :=
  fun x => decide (c x.val)

theorem recolor_invariant (M : ℕ) (a : Fin (M+1) → Bool) :
    Invariant (recolor M a) := by
  refine ⟨M,fun x hx => ?_⟩
  constructor
  · rintro ⟨_ | i,hit,first,col⟩
    · exact (Nat.not_le.mpr hx hit).elim
    exact ⟨i,hit,fun j hj => first (j+1) (Nat.succ_lt_succ hj),col⟩
  · rintro ⟨i,hit,first,col⟩
    refine ⟨i+1,hit,?_,col⟩
    rintro (_ | j) hj
    · exact hx
    exact first j (Nat.lt_of_succ_lt_succ hj)

theorem recolor_eq {M D x : ℕ} {c : Label} (h : Follows c D x) (z : Seen M D x) :
    c x ↔ recolor M (record M c) x := by
  constructor
  · intro hc
    have p : ∃ i : ℕ, shortcutStep^[i] x ≤ M := by
      obtain ⟨i,_,hi⟩ := z
      exact ⟨i,hi⟩
    obtain ⟨j,hj,hjt⟩ := z
    have le : Nat.find p ≤ D := (Nat.find_min' p hjt).trans hj
    exact ⟨Nat.find p,Nat.find_spec p,fun i hi => lt_of_not_ge (Nat.find_min p hi),
      decide_eq_true ((h _ le).mp hc)⟩
  · rintro ⟨i,hit,first,col⟩
    obtain ⟨j,hj,hjt⟩ := z
    have le : i ≤ D := by
      by_contra! late
      exact (first j (hj.trans_lt late)).not_ge hjt
    exact (h i le).mpr (of_decide_eq_true col)

#print axioms recolor_invariant
#print axioms recolor_eq
end CollatzConjecture.CriticalFlow

namespace CollatzConjecture.CriticalFlow
open Filter Topology

noncomputable def score (lam p : ℝ) := (1-p)*(1-lam*p)

theorem sandwich {lam m p : ℝ} (hl : 0 ≤ lam) (hm : 0 ≤ m) (hp : m ≤ p) (hu : p ≤ 1) :
    score lam p ≤ max (score lam m) 0 := by
  have h : m ∈ Set.Icc (0:ℝ) 1 := ⟨hm, hp.trans hu⟩
  rcases le_total 0 (1-lam*p) with good | bad
  · exact le_max_of_le_left (mul_le_mul (sub_le_sub_left hp 1)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hp hl) 1) good (sub_nonneg.mpr h.2))
  · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) bad)

theorem curve {lam ρ : ℝ} {δ m : ℕ → ℝ} (hl : 0 ≤ lam)
    (hm : Tendsto m atTop (𝓝 ρ)) (hd : ∀ n, 0 ≤ δ n)
    (cmp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      score lam (m n) - ε ≤ δ n ∧ δ n ≤ max (score lam (m n)) 0 + ε) :
    Tendsto δ atTop (𝓝 (max (score lam ρ) 0)) := by
  have base : Tendsto (fun n => max (score lam (m n)) 0) atTop (𝓝 (max (score lam ρ) 0)) :=
    ((tendsto_const_nhds.sub hm).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hm))).max tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := div_pos hε (show 0 < 2 + lam by positivity)
  have small : ε/(2+lam) ≤ ε/2 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (le_add_of_nonneg_right hl)
  filter_upwards [cmp _ h, Metric.tendsto_nhds.mp base _ (half_pos hε)] with n hn near
  rw [Real.dist_eq,abs_lt] at near ⊢
  have lower : max (score lam (m n)) 0 ≤ δ n + ε/(2+lam) :=
    max_le (by linarith [hn.1]) (add_nonneg (hd n) h.le)
  constructor <;> linarith [hn.2]

#print axioms sandwich
#print axioms curve
end CollatzConjecture.CriticalFlow

namespace CollatzConjecture.CriticalFlow
open Filter Topology Finset Classical
noncomputable section

/-- A finite list of directed probes, with nonnegative weights.
For a demand list we take each endpoint twice and test the first bit only. -/
structure ListData where
  rows : Finset ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  w : ℕ → ℝ
  nonneg : ∀ i ∈ rows, 0 ≤ w i
  depth : ℕ

namespace ListData
def respects (s : ListData) (c : Label) :=
  ∀ i ∈ s.rows, Follows c s.depth (s.x i) ∧ Follows c s.depth (s.y i)
def value (s : ListData) (R : Prop → Prop → Prop) (c : Label) : ℝ :=
  ∑ i ∈ s.rows, if R (c (s.x i)) (c (s.y i)) then s.w i else 0
def landed (s : ListData) (M i : ℕ) :=
  Seen M s.depth (s.x i) ∧ Seen M s.depth (s.y i)
def missing (s : ListData) (M : ℕ) : ℝ :=
  ∑ i ∈ s.rows, if s.landed M i then 0 else s.w i

theorem change_le (s : ListData) (R : Prop → Prop → Prop) (M : ℕ) {c : Label}
    (ok : s.respects c) :
    |s.value R c - s.value R (recolor M (record M c))| ≤ s.missing M := by
  unfold value missing
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have nw := s.nonneg i hi
  by_cases h : s.landed M i
  · have h₁ := propext (recolor_eq (ok i hi).1 h.1)
    have h₂ := propext (recolor_eq (ok i hi).2 h.2)
    simp only [h₁,h₂,h,ite_true, sub_self,abs_zero,le_refl]
  · rw [ite_eq_right h]
    split_ifs <;> simp [abs_of_nonneg nw,nw]
end ListData

structure Window where
  demands : ListData
  probes : ListData
  unit : ∑ i ∈ demands.rows, demands.w i = 1

namespace Window
def p (s : Window) (c : Label) := s.demands.value (fun a _ => a) c
def A (s : Window) (c : Label) := s.probes.value (fun a b => a ∧ ¬ b) c
def admissible (s : Window) (c : Label) := s.demands.respects c ∧ s.probes.respects c
def err (s : Window) (c : Label) := s.A c - s.p c*(1-s.p c)
def lost (s : Window) (M : ℕ) := s.demands.missing M + s.probes.missing M

theorem bounds (s : Window) (c : Label) : s.p c ∈ Set.Icc (0:ℝ) 1 := by
  unfold p ListData.value
  constructor
  · refine sum_nonneg fun i hi => ?_
    split; exacts [s.demands.nonneg i hi,le_rfl]
  · rw [←s.unit]
    refine sum_le_sum fun i hi => ?_
    split; exacts [le_rfl,s.demands.nonneg i hi]

theorem transfer (s : Window) (M : ℕ) {c : Label} (ok : s.admissible c) :
    |s.err c| ≤ s.lost M + |s.err (recolor M (record M c))| := by
  let g := recolor M (record M c)
  have h : |s.p c - s.p g| ≤ s.demands.missing M :=
    s.demands.change_le _ M ok.1
  have a : |s.A c - s.A g| ≤ s.probes.missing M :=
    s.probes.change_le _ M ok.2
  have b1 := s.bounds c
  have b2 := s.bounds g
  have b : |1-s.p c-s.p g| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]
  have diff : |s.p c*(1-s.p c) - s.p g*(1-s.p g)| ≤ s.demands.missing M := by
    rw [show s.p c*(1-s.p c) - s.p g*(1-s.p g) =
      (s.p c-s.p g)*(1-s.p c-s.p g) by ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) b).trans h
  calc
    |s.err c| ≤ |s.err c - s.err g| + |s.err g| := by simpa using (abs_sub_le (s.err c) (s.err g) 0)
    _ ≤ _ := by
      apply add_le_add_left
      unfold err lost
      rw [abs_le] at a diff ⊢
      constructor <;> linarith [a.1,a.2,diff.1,diff.2]

end Window

def FixedLaw (S : ℕ → Window) :=
  ∀ c, Invariant c → Tendsto (fun n => (S n).err c) atTop (𝓝 0)
def Tight (S : ℕ → Window) :=
  ∀ ε : ℝ, 0 < ε → ∃ M, ∀ᶠ n in atTop, (S n).lost M < ε

/-- The supremum over the cuts can be taken after the data at that scale are known. -/
theorem uniform {S : ℕ → Window} (law : FixedLaw S) (tight : Tight S)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c, (S n).admissible c → |(S n).err c| < ε := by
  obtain ⟨M,late⟩ := tight _ (half_pos he)
  have finite : ∀ᶠ n in atTop, ∀ a, |(S n).err (recolor M a)| < ε/2 := by
    apply eventually_all.mpr
    intro a
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp (law _ (recolor_invariant M a)) _ (half_pos he))
  filter_upwards [late,finite] with n hn all
  intro c ok
  exact ((S n).transfer M ok).trans_lt (by linarith [all (record M c)])

#print axioms uniform
end
end CollatzConjecture.CriticalFlow

namespace CollatzConjecture.CriticalFlow
open Filter Topology Finset Classical
noncomputable section

/-- The finite cut problem. The family may enforce additional true equalities.
The cut containing every vertex always has value zero. -/
def reward (s : Window) (lam : ℝ) (c : Label) := 1 - s.p c - lam*s.A c

structure Priced (s : Window) (lam m δ : ℝ) : Prop where
  cuts : ∃ B : Set Label, (∀ c ∈ B, s.admissible c ∧ c 1) ∧
    (fun _ => True) ∈ B ∧
    (∃ c ∈ B, s.p c = m) ∧ (∀ c ∈ B, m ≤ s.p c) ∧
    (∃ c ∈ B, reward s lam c = δ) ∧ (∀ c ∈ B, reward s lam c ≤ δ)

theorem all_source (s : Window) (lam : ℝ) : reward s lam (fun _ => True) = 0 := by
  simp [reward,Window.A,Window.p,ListData.value,s.unit]

theorem price_nonneg {s : Window} {lam m δ : ℝ} (h : Priced s lam m δ) : 0 ≤ δ := by
  obtain ⟨_,_,hu,_,_,_,u⟩ := h.cuts
  simpa only [all_source] using u _ hu

theorem price_estimate {s : Window} {lam m δ ε : ℝ} (hl : 0 ≤ lam)
    (h : Priced s lam m δ)
    (close : ∀ c, s.admissible c → |s.err c| < ε/(1+lam)) :
    score lam m - ε ≤ δ ∧ δ ≤ max (score lam m) 0 + ε := by
  obtain ⟨B,good,_,⟨a,ha,ea⟩,lo,⟨b,hb,eb⟩,hi⟩ := h.cuts
  have err (c) (hc : c ∈ B) : |reward s lam c - score lam (s.p c)| ≤ ε := by
    have v := (lt_div_iff₀ (by linarith : 0 < 1+lam)).mp (close c (good _ hc).1)
    rw [show reward s lam c - score lam (s.p c) = -(s.err c * lam) by
      unfold reward score Window.err; ring,abs_neg,abs_mul,abs_of_nonneg hl]
    linarith [abs_nonneg (s.err c)]
  have left := (abs_le.mp (err a ha)).1
  have right := (abs_le.mp (err b hb)).2
  have up := sandwich hl (s.bounds a).1 (ea.le.trans (lo b hb)) (s.bounds b).2
  rw [ea] at left up
  constructor
  · linarith [hi a ha]
  · linarith

/-- Given only the law for each fixed invariant label, first-landing tightness,
and convergence of the anchored fraction, obtain the entire deficit curve. -/
theorem critical_curve {S : ℕ → Window} {lam ρ : ℝ} {m δ : ℕ → ℝ}
    (hl : 0 ≤ lam) (law : FixedLaw S) (tight : Tight S)
    (anchor : Tendsto m atTop (𝓝 ρ)) (cost : ∀ n, Priced (S n) lam (m n) (δ n)) :
    Tendsto δ atTop (𝓝 (max (score lam ρ) 0)) := by
  refine curve hl anchor (fun n => price_nonneg (cost n)) ?_
  intro ε he
  filter_upwards [uniform law tight (div_pos he (by positivity : 0 < 1+lam))] with n hn
  exact price_estimate hl (cost n) hn

theorem critical_square {S : ℕ → Window} {ρ : ℝ} {m δ : ℕ → ℝ}
    (law : FixedLaw S) (tight : Tight S)
    (anchor : Tendsto m atTop (𝓝 ρ)) (cost : ∀ n, Priced (S n) 1 (m n) (δ n)) :
    Tendsto δ atTop (𝓝 ((1-ρ)^2)) := by
  have h : max (score 1 ρ) 0 = (1-ρ)^2 := by
    unfold score
    rw [one_mul,←sq,max_eq_left (sq_nonneg _)]
  rw [←h]
  exact critical_curve zero_le_one law tight anchor cost

theorem critical_iff {S : ℕ → Window} {ρ : ℝ} {m δ : ℕ → ℝ}
    (law : FixedLaw S) (tight : Tight S)
    (anchor : Tendsto m atTop (𝓝 ρ)) (cost : ∀ n, Priced (S n) 1 (m n) (δ n)) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (δ ∘ f) atTop (𝓝 0)) ↔ ρ = 1 := by
  have lim := critical_square law tight anchor cost
  constructor
  · rintro ⟨f,inc,z⟩
    have h := tendsto_nhds_unique (lim.comp inc.tendsto_atTop) z
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp h)).symm
  · intro eq
    exact ⟨id,strictMono_id,by simpa [eq] using lim⟩

#print axioms critical_iff
#print axioms critical_curve
#print axioms critical_square
end
end CollatzConjecture.CriticalFlow

namespace CollatzConjecture.CriticalFlow
open Finset
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Source has demand m. The remaining classes have respective demand u and
normalized probe capacity g from the source. Capacities are measured at unit price. -/
def direct (m lam : ℝ) (u g : ι → ℝ) : ℝ := m + ∑ i, min (u i) (lam*g i)

theorem direct_bound (m : ℝ) {lam : ℝ} (hl : 0 ≤ lam) (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (unit : ∑ i, u i = 1-m) :
    |direct m lam u g - (m + (1-m)*min 1 (lam*m))| ≤
      lam * ∑ i, |g i - m*u i| := by
  have eq (i : ι) : min (u i) (lam*(m*u i)) = u i * min 1 (lam*m) := by
    rw [mul_min_of_nonneg _ _ (hu i),mul_one,show u i * (lam*m)=lam*(m*u i) by ring]
  have eq' : (1-m)*min 1 (lam*m) = ∑ i, min (u i) (lam*(m*u i)) := by
    simp_rw [eq]
    rw [← sum_mul,unit]
  unfold direct
  rw [eq', add_sub_add_left_eq_sub,←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [show lam * |g i - m*u i| = |lam * (g i - m*u i)| by rw [abs_mul,abs_of_nonneg hl]]
  rw [mul_sub]
  generalize lam * g i = a
  generalize lam * (m * u i) = b
  rw [abs_le]
  have h := abs_le.mp (le_refl |a-b|)
  rcases le_total (u i) a with ha|ha <;> rcases le_total (u i) b with hb|hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;> constructor <;> linarith [h.1,h.2]

theorem deficit_square (m : ℝ) (hm : m ≤ 1) (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (unit : ∑ i, u i = 1-m) :
    |1 - direct m 1 u g - (1-m)^2| ≤ ∑ i, |g i - m*u i| := by
  have h := direct_bound m (lam:=1) zero_le_one u g hu unit
  rw [one_mul, min_eq_right hm, one_mul] at h
  rw [show 1-direct m 1 u g - (1-m)^2 = -(direct m 1 u g-(m+(1-m)*m)) by ring,abs_neg]
  exact h

theorem bypass (m : ℝ) {lam : ℝ} (hl : 0 ≤ lam) (u g : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (unit : ∑ i, u i = 1-m)
    {v : ℝ} (full : v ≤ 1) (cut : v ≤ m + lam * ∑ i, g i) :
    v - direct m lam u g ≤ lam * ∑ i, |g i - m*u i| := by
  by_cases h : lam*m ≤ 1
  · have eq : m + lam * ∑ i, g i - direct m lam u g =
        ∑ i, (lam*g i - min (u i) (lam*g i)) := by
      unfold direct
      rw [add_sub_add_left_eq_sub, sum_sub_distrib,mul_sum]
    refine (sub_le_sub_right cut _).trans ?_
    rw [eq,mul_sum]
    apply sum_le_sum
    intro i _
    rcases le_total (u i) (lam*g i) with a|a
    · rw [min_eq_left a]
      have lo := mul_le_mul_of_nonneg_left (le_abs_self (g i - m*u i)) hl
      nlinarith [mul_le_mul_of_nonneg_right h (hu i)]
    · rw [min_eq_right a,sub_self]
      exact mul_nonneg hl (abs_nonneg _)
  · have b := direct_bound m hl u g hu unit
    rw [min_eq_left (le_of_not_ge h),mul_one,add_sub_cancel] at b
    exact (sub_le_sub_right full _).trans (by linarith [(abs_le.mp b).1])

#print axioms direct_bound
#print axioms deficit_square
#print axioms bypass
end
end CollatzConjecture.CriticalFlow
