/-
Clean-window lemma for the 1-D triangle game (struct-reset bullet 1, critic-253 item 1).

Abstract game (struct-cohort item 1, critic-252 item 1).  A configuration is a family of
triangles `T i = (tstar, b, c)`, indexed by an arbitrary type `ι`.  The black interval of `T i`
at time `t` is `(b, c - t]` for `tstar ≤ t`; its top line is `c - t` and its death time is
`d = c - b` (the interval is empty from then on).  Time is real (t-units, one pair = 2 t-units).

* (R1) black intervals of distinct triangles are disjoint at every time;
* (R3) bottom cap at birth: `b ≥ -tstar + β₀`, with `β₀ = log₂ 13 - corr` and the
  `|b|`-correction `corr = log₂(1 + |bN|/(2^l - |bN|)) ≤ 1` when `|bN| ≤ 2^(l-1)`;
* (R4) exit to white: a counted black read is in particular a geometric black read
  (only this soundness half of R4 is used);
* the walk `x : ℝ → ℝ` moves, per t-unit, by an amount in `[-1, ξ - 1]`, where `ξ` plays
  the role of `log₂ 3`.

Main results:
* `top_gap_antitone`, `stays_above_top` : the monotone-top lemma (u = c - t - x never increases;
  a walk above a top line stays above it);
* `dead_of_read_in_window` (CW, core): if the walk is black in `T i₀` at time `e`, with room
  `h` below and `u` above, then every black read in a triangle `I ≠ i₀` at a time
  `t ∈ (e - κ, e)`, where `κ ≤ h/ξ` and `κ ≤ u`, has `death I ≤ e`;
* `clean_window` : the same with `κ = min (h/ξ) u`;
* `eta_le_of_window` : an earlier run with last read `s ∈ (e - κ, e)` has `η = d - s ≤ e - s`;
* `kappa_lt_entry`, `kappa_lt_entry_log` : under R3 (with correction ≤ 1) and the start bound
  `x t ≤ (ξ - 1) t + ξ`, the window starts after time 0: `κ < e`;
* `corr_le_one` : the R3 correction is ≤ 1 when `2 |bN| ≤ 2^l`.
-/
import Mathlib

namespace CollatzConjecture.CleanWindowGame

/-- A triangle of the game: birth time `tstar`, bottom `b`, apex `c` (top line `x + t = c`). -/
structure Tri where
  tstar : ℝ
  b : ℝ
  c : ℝ

namespace Tri

/-- Top line at time `t`. -/
def top (I : Tri) (t : ℝ) : ℝ := I.c - t

/-- Death time `c - b`. -/
def death (I : Tri) : ℝ := I.c - I.b

/-- Geometric black set at time `t`: `(b, c - t]`, after birth. -/
def black (I : Tri) (t y : ℝ) : Prop := I.tstar ≤ t ∧ I.b < y ∧ y ≤ I.c - t

/-- Room below at the point `(t, y)`. -/
def roomBelow (I : Tri) (y : ℝ) : ℝ := y - I.b

/-- Room above at the point `(t, y)`. -/
def roomAbove (I : Tri) (t y : ℝ) : ℝ := I.c - t - y

lemma lt_death_of_black {I : Tri} {t y : ℝ} (h : I.black t y) : t < I.death := by
  obtain ⟨-, h1, h2⟩ := h
  unfold death; linarith

end Tri

/-- (R1): distinct triangles have disjoint black sets at every time. -/
def R1 {ι : Type*} (T : ι → Tri) : Prop :=
  ∀ i j, i ≠ j → ∀ t y, (T i).black t y → ¬ (T j).black t y

/-- (R3) with an abstract constant: bottom at birth `b ≥ -tstar + β₀`. -/
def R3 {ι : Type*} (T : ι → Tri) (β₀ : ℝ) : Prop :=
  ∀ i, -(T i).tstar + β₀ ≤ (T i).b

/-- The step constraint: per t-unit the walk moves by an amount in `[-1, ξ - 1]`. -/
def StepBound (ξ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ s t, s ≤ t → x t - x s ≤ (ξ - 1) * (t - s) ∧ x s - x t ≤ t - s

/-- (R4), soundness half: a counted black read in triangle `i` at time `t` is a geometric
black read.  (The white-after-switch half of R4 only removes black reads, and CW never needs it.) -/
def R4sound {ι : Type*} (T : ι → Tri) (x : ℝ → ℝ) (blackRead : ℝ → ι → Prop) : Prop :=
  ∀ t i, blackRead t i → (T i).black t (x t)

/-! ### Monotone top -/

/-- The gap to the top line `u = c - t - x t` never increases. -/
theorem top_gap_antitone {ξ : ℝ} {x : ℝ → ℝ} (hx : StepBound ξ x) (I : Tri) {s t : ℝ}
    (hst : s ≤ t) : I.roomAbove t (x t) ≤ I.roomAbove s (x s) := by
  have := (hx s t hst).2
  unfold Tri.roomAbove; linarith

/-- A walk strictly above a top line stays strictly above it: no triangle is entered through
its top. -/
theorem stays_above_top {ξ : ℝ} {x : ℝ → ℝ} (hx : StepBound ξ x) (I : Tri) {s t : ℝ}
    (hst : s ≤ t) (habove : I.top s < x s) : I.top t < x t := by
  have := top_gap_antitone hx I hst
  unfold Tri.roomAbove at this; unfold Tri.top at *; linarith

/-- Hence a geometric black point at time `t` forces the walk to have been at or below the
top line at every earlier time `s ≤ t`. -/
theorem le_top_of_black_later {ξ : ℝ} {x : ℝ → ℝ} (hx : StepBound ξ x) (I : Tri) {s t : ℝ}
    (hst : s ≤ t) (hb : I.black t (x t)) : x s ≤ I.top s := by
  by_contra h
  have := stays_above_top hx I hst (not_le.mp h)
  obtain ⟨-, -, h2⟩ := hb
  unfold Tri.top at this; linarith

/-! ### R1 at one time: below or above -/

/-- Two distinct triangles whose black sets at time `e` are both nonempty: one lies entirely
below the other. -/
theorem below_or_above {ι : Type*} {T : ι → Tri} (hR1 : R1 T) {i j : ι} (hij : i ≠ j)
    {e y : ℝ} (hy : (T i).black e y) (htj : (T j).tstar ≤ e) (hj : e < (T j).death) :
    (T j).top e ≤ (T i).b ∨ (T i).top e ≤ (T j).b := by
  obtain ⟨hti, hy1, hy2⟩ := hy
  unfold Tri.death at hj
  unfold Tri.top
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- the point z = min (c_i - e) (c_j - e) lies in both black sets
  set z := min ((T i).c - e) ((T j).c - e) with hz
  have hzi : (T i).black e z := ⟨hti, lt_min (by linarith) h1, min_le_left _ _⟩
  have hzj : (T j).black e z := ⟨htj, lt_min h2 (by linarith), min_le_right _ _⟩
  exact hR1 i j hij e z hzi hzj

/-! ### The clean-window lemma -/

/-- **CW, core form.**  The walk is black in `T i₀` at time `e`, with room `h = x e - b` below and
`u = c - e - x e` above.  If `κ ≤ h/ξ` and `κ ≤ u`, then every geometric black read in a
different triangle `T I` at a time `t ∈ (e - κ, e)` has `death (T I) ≤ e`. -/
theorem dead_of_read_in_window {ι : Type*} {T : ι → Tri} (hR1 : R1 T) {ξ : ℝ} (hξ : 0 < ξ)
    {x : ℝ → ℝ} (hx : StepBound ξ x) {i₀ I : ι} (hne : I ≠ i₀) {e κ t : ℝ}
    (he : (T i₀).black e (x e))
    (hκh : κ ≤ (T i₀).roomBelow (x e) / ξ) (hκu : κ ≤ (T i₀).roomAbove e (x e))
    (ht1 : e - κ < t) (ht2 : t < e) (hread : (T I).black t (x t)) :
    (T I).death ≤ e := by
  by_contra hlive
  rw [not_le] at hlive
  obtain ⟨htI, hb, htop⟩ := hread
  rcases below_or_above hR1 (Ne.symm hne) he (by linarith) hlive with hbelow | habove
  · -- I below I_{i₀}:  x t ≤ c_I - t ≤ (x e - h) + (e - t), and x e ≤ x t + (ξ-1)(e - t)
    have hstep := (hx t e ht2.le).1
    unfold Tri.top at hbelow
    unfold Tri.roomBelow at hκh
    rw [le_div_iff₀ hξ] at hκh
    have : ξ * (e - t) < ξ * κ := by
      have : e - t < κ := by linarith
      exact mul_lt_mul_of_pos_left this hξ
    nlinarith
  · -- I above I_{i₀}:  x e + u ≤ b_I < x t ≤ x e + (e - t)
    have hstep := (hx t e ht2.le).2
    unfold Tri.top at habove
    unfold Tri.roomAbove at hκu
    linarith

/-- The window length `κ = min (h/ξ) u`. -/
noncomputable def kappa (ξ h u : ℝ) : ℝ := min (h / ξ) u

/-- **Clean-window lemma (CW).**  With `κ = min (h/ξ, u)`: every black read at
`t ∈ (e - κ, e)` in a triangle other than the one the walk enters at `e` is in a triangle
that is dead by `e`. -/
theorem clean_window {ι : Type*} {T : ι → Tri} (hR1 : R1 T) {ξ : ℝ} (hξ : 0 < ξ)
    {x : ℝ → ℝ} (hx : StepBound ξ x) {i₀ I : ι} (hne : I ≠ i₀) {e t : ℝ}
    (he : (T i₀).black e (x e))
    (ht1 : e - kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < t) (ht2 : t < e)
    (hread : (T I).black t (x t)) :
    (T I).death ≤ e :=
  dead_of_read_in_window hR1 hξ hx hne he (min_le_left _ _) (min_le_right _ _) ht1 ht2 hread

/-- CW for counted reads (R4 soundness). -/
theorem clean_window_reads {ι : Type*} {T : ι → Tri} (hR1 : R1 T) {ξ : ℝ} (hξ : 0 < ξ)
    {x : ℝ → ℝ} (hx : StepBound ξ x) {blackRead : ℝ → ι → Prop}
    (hR4 : R4sound T x blackRead) {i₀ I : ι} (hne : I ≠ i₀) {e t : ℝ}
    (he : blackRead e i₀)
    (ht1 : e - kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < t) (ht2 : t < e)
    (hread : blackRead t I) :
    (T I).death ≤ e :=
  clean_window hR1 hξ hx hne (hR4 e i₀ he) ht1 ht2 (hR4 t I hread)

/-- **CW, remaining-life form.**  An earlier run in `T I ≠ T i₀` whose last read `s` lies in the
window `(e - κ, e)` has remaining life at exit `η = death - s ≤ e - s`. -/
theorem eta_le_of_window {ι : Type*} {T : ι → Tri} (hR1 : R1 T) {ξ : ℝ} (hξ : 0 < ξ)
    {x : ℝ → ℝ} (hx : StepBound ξ x) {i₀ I : ι} (hne : I ≠ i₀) {e s : ℝ}
    (he : (T i₀).black e (x e))
    (hs1 : e - kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < s) (hs2 : s < e)
    (hread : (T I).black s (x s)) :
    (T I).death - s ≤ e - s := by
  have := clean_window hR1 hξ hx hne he hs1 hs2 hread
  linarith

/-! ### The window starts after time 0 (bottom cap R3) -/

/-- **(c), abstract.**  If the walk is black in `T i₀` at time `e`, the walk obeys
`x e ≤ (ξ - 1) e + x₀`, R3 holds with constant `β₀`, and `x₀ < β₀`, then `h < ξ e`, so
`κ ≤ h/ξ < e`. -/
theorem kappa_lt_entry {ι : Type*} {T : ι → Tri} {β₀ x₀ ξ : ℝ} (hR3 : R3 T β₀) (hξ : 0 < ξ)
    {x : ℝ → ℝ} {i₀ : ι} {e : ℝ} (he : (T i₀).black e (x e))
    (hstart : x e ≤ (ξ - 1) * e + x₀) (hx₀ : x₀ < β₀) :
    kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < e := by
  obtain ⟨hbirth, -, -⟩ := he
  have hb := hR3 i₀
  have hh : (T i₀).roomBelow (x e) < ξ * e := by
    unfold Tri.roomBelow; linarith
  calc kappa ξ _ _ ≤ (T i₀).roomBelow (x e) / ξ := min_le_left _ _
    _ < e := by rw [div_lt_iff₀ hξ]; linarith

/-- The R3 correction `log₂(1 + |bN|/(2^l - |bN|))` is at most `1` when `2|bN| ≤ 2^l`. -/
theorem corr_le_one {bN : ℤ} {l : ℕ} (h : 2 * |(bN : ℝ)| ≤ 2 ^ l) :
    Real.logb 2 (1 + |(bN : ℝ)| / (2 ^ l - |(bN : ℝ)|)) ≤ 1 := by
  have hpos : (0 : ℝ) < 2 ^ l := by positivity
  have habs := abs_nonneg (bN : ℝ)
  have hden : 0 < (2 : ℝ) ^ l - |(bN : ℝ)| := by
    rcases eq_or_lt_of_le habs with h0 | h0
    · rw [← h0]; linarith
    · linarith
  have harg : 0 < 1 + |(bN : ℝ)| / (2 ^ l - |(bN : ℝ)|) := by positivity
  rw [Real.logb_le_iff_le_rpow (by norm_num) harg, Real.rpow_one]
  have : |(bN : ℝ)| / (2 ^ l - |(bN : ℝ)|) ≤ 1 := by
    rw [div_le_one hden]; linarith
  linarith

lemma three_lt_logb_two_thirteen : (3 : ℝ) < Real.logb 2 13 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

/-- **(c), concrete.**  R3 in the form `b ≥ -tstar + log₂ 13 - corr` with `corr ≤ 1`, the walk
start bound `x e ≤ (ξ - 1) e + ξ` and `ξ < 1.59` (so `ξ + 1 < log₂ 13`) give `κ < e`. -/
theorem kappa_lt_entry_log {ι : Type*} {T : ι → Tri} {corr ξ : ℝ}
    (hR3 : R3 T (Real.logb 2 13 - corr)) (hcorr : corr ≤ 1) (hξ0 : 0 < ξ) (hξ : ξ < 1.59)
    {x : ℝ → ℝ} {i₀ : ι} {e : ℝ} (he : (T i₀).black e (x e))
    (hstart : x e ≤ (ξ - 1) * e + ξ) :
    kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < e := by
  have := three_lt_logb_two_thirteen
  exact kappa_lt_entry hR3 hξ0 he hstart (by linarith)

/-- **Clean-window lemma, assembled** (struct-reset bullet 1 (b)+(c)).  With `1.58 < ξ < 1.59`,
R1, R3 (correction ≤ 1), the step bounds and the start bound: if the walk is black in `T i₀` at
time `e` with room `h > 2.5` below and `u` above, then `κ = min (h/ξ, u)` satisfies `0 < κ < e`
when `u > 0`, and every black read at `t ∈ (e - κ, e)` in another triangle is in a triangle dead
by `e`. -/
theorem clean_window_lemma {ι : Type*} {T : ι → Tri} {corr ξ : ℝ} (hR1 : R1 T)
    (hR3 : R3 T (Real.logb 2 13 - corr)) (hcorr : corr ≤ 1) (hξ1 : 1.58 < ξ) (hξ2 : ξ < 1.59)
    {x : ℝ → ℝ} (hx : StepBound ξ x) {i₀ : ι} {e : ℝ} (he : (T i₀).black e (x e))
    (hstart : x e ≤ (ξ - 1) * e + ξ)
    (hh : 2.5 < (T i₀).roomBelow (x e)) (hu : 0 < (T i₀).roomAbove e (x e)) :
    0 < kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) ∧
    kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < e ∧
    ∀ I t, I ≠ i₀ →
      e - kappa ξ ((T i₀).roomBelow (x e)) ((T i₀).roomAbove e (x e)) < t → t < e →
      (T I).black t (x t) → (T I).death ≤ e := by
  have hξ0 : (0 : ℝ) < ξ := by linarith
  refine ⟨?_, kappa_lt_entry_log hR3 hcorr hξ0 hξ2 he hstart, ?_⟩
  · unfold kappa
    exact lt_min (div_pos (by linarith) hξ0) hu
  · intro I t hne ht1 ht2 hread
    exact clean_window hR1 hξ0 hx hne he ht1 ht2 hread

end CollatzConjecture.CleanWindowGame
