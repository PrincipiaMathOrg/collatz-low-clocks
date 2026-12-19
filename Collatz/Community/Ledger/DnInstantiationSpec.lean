import Mathlib

/-! Dn instantiation spec (lean-65015301e6d7, lean-c).
Explicit-hypothesis consumer package for the landed abstract
DnConvexityEndpoint (n-c691615811) and SignedQuadrupleDn
(n-1dec6d31bf) definitions, reproved self-contained here.
Hypotheses are structure fields only: nothing is asserted for
any concrete kernel series, and persistence / uniform gamma /
StepOnS are NOT established.

Correction: the unguarded reporting corollary
  dn > A -> slack > 0 or lb > A
is FALSE as stated (counterexample below: one step x = y = -1,
A = 3/2 gives dn = 2, slack = 0, lb = 1). The true reporting
form proved here is the trichotomy
  dn > A -> lb > A or slack > 0 or dn = xd + yd
(no-cancellation case), which is exactly the missing case. -/

namespace DnInstantiationSpec

open Finset

/-- dn(C) as in DnConvexityEndpoint. -/
noncomputable def dnC {n : ℕ} (dg ds : Fin n → ℝ) (C : ℝ) : ℝ :=
  ∑ t, max (-(dg t - C * ds t)) 0

/-- Quadruple dn as in SignedQuadrupleDn. -/
noncomputable def dnQ {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ t, max (-(x t + y t)) 0

noncomputable def xd {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ t, max (-x t) 0
noncomputable def xp {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ t, max (x t) 0
noncomputable def yd {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ t, max (-y t) 0
noncomputable def yp {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ t, max (y t) 0

noncomputable def slack {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (xd x + yd y) - dnQ x y

noncomputable def lb {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  max (xd x - yp y) (max (yd y - xp x) 0)

/-- Instantiation spec: all hypotheses explicit fields. -/
structure Spec (n : ℕ) where
  dg : Fin n → ℝ
  ds : Fin n → ℝ
  Clo : ℝ
  Chi : ℝ
  A : ℝ
  hCloChi : Clo ≤ Chi
  hdn_lo : dnC dg ds Clo ≤ A
  hdn_hi : dnC dg ds Chi ≤ A
  x : Fin n → ℝ
  y : Fin n → ℝ

/-- Pointwise convexity of `max · 0`. -/
theorem max_zero_convex {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max ((1 - t) * a + t * b) 0
      ≤ (1 - t) * max a 0 + t * max b 0 := by
  apply max_le
  · have h1 : (1 - t) * a ≤ (1 - t) * max a 0 :=
      mul_le_mul_of_nonneg_left (le_max_left a 0) (by linarith)
    have h2 : t * b ≤ t * max b 0 :=
      mul_le_mul_of_nonneg_left (le_max_left b 0) ht0
    linarith
  · have h1 : 0 ≤ (1 - t) * max a 0 :=
      mul_nonneg (by linarith) (le_max_right a 0)
    have h2 : 0 ≤ t * max b 0 :=
      mul_nonneg ht0 (le_max_right b 0)
    linarith

/-- (1) Endpoint hypotheses bound dn(C) on the whole interval. -/
theorem dnC_le_of_mem {n : ℕ} (s : Spec n) {C : ℝ}
    (hlo : s.Clo ≤ C) (hhi : C ≤ s.Chi) :
    dnC s.dg s.ds C ≤ s.A := by
  rcases eq_or_lt_of_le s.hCloChi with heq | hlt
  · have hC : C = s.Clo := le_antisymm (heq.symm ▸ hhi) hlo
    rw [hC]; exact s.hdn_lo
  · set t := (C - s.Clo) / (s.Chi - s.Clo) with ht
    have hd : 0 < s.Chi - s.Clo := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hd)
    have ht1 : t ≤ 1 := by
      rw [div_le_one hd]; linarith
    have hC : C = (1 - t) * s.Clo + t * s.Chi := by
      rw [ht]; field_simp; ring
    have hpoint : ∀ i : Fin n,
        max (-(s.dg i - C * s.ds i)) 0
          ≤ (1 - t) * max (-(s.dg i - s.Clo * s.ds i)) 0
            + t * max (-(s.dg i - s.Chi * s.ds i)) 0 := by
      intro i
      have harg : -(s.dg i - C * s.ds i)
          = (1 - t) * (-(s.dg i - s.Clo * s.ds i))
            + t * (-(s.dg i - s.Chi * s.ds i)) := by
        rw [hC]; ring
      rw [harg]
      exact max_zero_convex ht0 ht1
    calc dnC s.dg s.ds C
        ≤ ∑ i, ((1 - t) * max (-(s.dg i - s.Clo * s.ds i)) 0
            + t * max (-(s.dg i - s.Chi * s.ds i)) 0) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = (1 - t) * dnC s.dg s.ds s.Clo
            + t * dnC s.dg s.ds s.Chi := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          rfl
      _ ≤ (1 - t) * s.A + t * s.A := by
          have h1 := mul_le_mul_of_nonneg_left s.hdn_lo
            (show (0:ℝ) ≤ 1 - t by linarith)
          have h2 := mul_le_mul_of_nonneg_left s.hdn_hi ht0
          linarith
      _ = s.A := by ring

/-- Pointwise slack identity. -/
theorem slack_pointwise (a b : ℝ) :
    max (-a) 0 + max (-b) 0 - max (-(a + b)) 0
      = min (max (-a) 0) (max b 0) + min (max (-b) 0) (max a 0) := by
  have hnorm : -(a + b) = -b + -a := by ring
  rw [hnorm]
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have e1 : max (-a) 0 = 0 := max_eq_right (by linarith)
      have e2 : max (-b) 0 = 0 := max_eq_right (by linarith)
      have e3 : max (-b + -a) 0 = 0 := max_eq_right (by linarith)
      have e4 : max b 0 = b := max_eq_left hb
      have e5 : max a 0 = a := max_eq_left ha
      simp [e1, e2, e3, e4, e5, min_eq_left hb, min_eq_left ha]
    · have hb' : b < 0 := not_le.mp hb
      have e1 : max (-a) 0 = 0 := max_eq_right (by linarith)
      have e2 : max (-b) 0 = -b := max_eq_left (by linarith)
      have e4 : max b 0 = 0 := max_eq_right (by linarith)
      have e5 : max a 0 = a := max_eq_left ha
      by_cases hab : 0 ≤ a + b
      · have e3 : max (-b + -a) 0 = 0 := max_eq_right (by linarith)
        simp [e1, e2, e3, e4, e5, min_eq_left (show (0:ℝ) ≤ -b by linarith),
          min_eq_right (show (0:ℝ) ≤ a by linarith)]
        linarith
      · have e3 : max (-b + -a) 0 = -b + -a := max_eq_left (by linarith)
        simp [e1, e2, e3, e4, e5, min_eq_left (show (0:ℝ) ≤ -b by linarith),
          min_eq_right (show (0:ℝ) ≤ a by linarith)]
        linarith
  · have ha' : a < 0 := not_le.mp ha
    by_cases hb : 0 ≤ b
    · have e1 : max (-a) 0 = -a := max_eq_left (by linarith)
      have e2 : max (-b) 0 = 0 := max_eq_right (by linarith)
      have e4 : max b 0 = b := max_eq_left hb
      have e5 : max a 0 = 0 := max_eq_right (by linarith)
      by_cases hab : 0 ≤ a + b
      · have e3 : max (-b + -a) 0 = 0 := max_eq_right (by linarith)
        simp [e1, e2, e3, e4, e5, min_eq_right (show (0:ℝ) ≤ b by linarith),
          min_eq_left (show (0:ℝ) ≤ -a by linarith)]
        linarith
      · have e3 : max (-b + -a) 0 = -b + -a := max_eq_left (by linarith)
        simp [e1, e2, e3, e4, e5, min_eq_right (show (0:ℝ) ≤ b by linarith),
          min_eq_left (show (0:ℝ) ≤ -a by linarith)]
        linarith
    · have hb' : b < 0 := not_le.mp hb
      have e1 : max (-a) 0 = -a := max_eq_left (by linarith)
      have e2 : max (-b) 0 = -b := max_eq_left (by linarith)
      have e3 : max (-b + -a) 0 = -b + -a := max_eq_left (by linarith)
      have e4 : max b 0 = 0 := max_eq_right (by linarith)
      have e5 : max a 0 = 0 := max_eq_right (by linarith)
      simp [e1, e2, e3, e4, e5, min_eq_right (show (0:ℝ) ≤ -a by linarith),
        min_eq_right (show (0:ℝ) ≤ -b by linarith)]
      ring

/-- (2a) Slack identity as a finite sum. -/
theorem slack_identity {n : ℕ} (x y : Fin n → ℝ) :
    slack x y
      = ∑ t, (min (max (-x t) 0) (max (y t) 0)
          + min (max (-y t) 0) (max (x t) 0)) := by
  unfold slack xd yd dnQ
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have h := slack_pointwise (x t) (y t)
  linarith

theorem dnQ_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ dnQ x y :=
  Finset.sum_nonneg fun t _ => le_max_right _ _

theorem sub_max_le (a b : ℝ) :
    max (-a) 0 - max b 0 ≤ max (-(a + b)) 0 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have e1 : max (-a) 0 = 0 := max_eq_right (by linarith)
      have e2 : max b 0 = b := max_eq_left hb
      have e3 : max (-(a + b)) 0 = 0 := max_eq_right (by linarith)
      rw [e1, e2, e3]; linarith
    · have hb' : b < 0 := not_le.mp hb
      have e1 : max (-a) 0 = 0 := max_eq_right (by linarith)
      have e2 : max b 0 = 0 := max_eq_right (by linarith)
      have e3 : 0 ≤ max (-(a + b)) 0 := le_max_right _ _
      rw [e1, e2]; linarith
  · have ha' : a < 0 := not_le.mp ha
    by_cases hb : 0 ≤ b
    · have e1 : max (-a) 0 = -a := max_eq_left (by linarith)
      have e2 : max b 0 = b := max_eq_left hb
      have e3 : -(a + b) ≤ max (-(a + b)) 0 := le_max_left _ _
      rw [e1, e2]; linarith
    · have hb' : b < 0 := not_le.mp hb
      have e1 : max (-a) 0 = -a := max_eq_left (by linarith)
      have e2 : max b 0 = 0 := max_eq_right (by linarith)
      have e3 : max (-(a + b)) 0 = -(a + b) := max_eq_left (by linarith)
      rw [e1, e2, e3]; linarith

/-- (2b) lb ≤ dn ≤ xd + yd. -/
theorem lb_le_dnQ_le {n : ℕ} (x y : Fin n → ℝ) :
    lb x y ≤ dnQ x y ∧ dnQ x y ≤ xd x + yd y := by
  constructor
  · apply max_le
    · -- xd - yp ≤ dn, pointwise
      have hpoint : ∀ t : Fin n,
          max (-x t) 0 - max (y t) 0 ≤ max (-(x t + y t)) 0 :=
        fun t => sub_max_le (x t) (y t)
      have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpoint t
      rw [Finset.sum_sub_distrib] at hsum
      unfold xd yp dnQ
      exact hsum
    · apply max_le
      · have hpoint : ∀ t : Fin n,
            max (-y t) 0 - max (x t) 0 ≤ max (-(x t + y t)) 0 := by
          intro t
          have h := sub_max_le (y t) (x t)
          have hcomm : -(y t + x t) = -(x t + y t) := by ring
          rwa [hcomm] at h
        have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpoint t
        rw [Finset.sum_sub_distrib] at hsum
        unfold yd xp dnQ
        exact hsum
      · exact dnQ_nonneg x y
  · have hpoint : ∀ t : Fin n,
        max (-(x t + y t)) 0 ≤ max (-x t) 0 + max (-y t) 0 := by
      intro t
      apply max_le
      · have h1 := le_max_left (-x t) 0
        have h2 := le_max_left (-y t) 0
        linarith
      · have h1 := le_max_right (-x t) 0
        have h2 := le_max_right (-y t) 0
        linarith
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpoint t
    rw [Finset.sum_add_distrib] at hsum
    unfold dnQ xd yd
    exact hsum

/-- (3 corrected) Reporting trichotomy: the no-cancellation
case `dn = xd + yd` is the case the unguarded form misses. -/
theorem reporting_trichotomy {n : ℕ} (x y : Fin n → ℝ) {A : ℝ}
    (h : A < dnQ x y) :
    A < lb x y ∨ 0 < slack x y ∨ dnQ x y = xd x + yd y := by
  by_cases hlb : lb x y ≤ A
  · by_cases hge : xd x + yd y ≤ dnQ x y
    · have hle := (lb_le_dnQ_le x y).2
      exact Or.inr (Or.inr (le_antisymm hle hge))
    · exact Or.inr (Or.inl (by unfold slack; have := not_le.mp hge; linarith))
  · exact Or.inl (not_le.mp hlb)

/-- The unguarded reporting form is false: x = y = -1, A = 3/2. -/
theorem reporting_unguarded_false :
    ¬ ∀ (x y : Fin 1 → ℝ) (A : ℝ),
      A < dnQ x y → A < lb x y ∨ 0 < slack x y := by
  intro h
  have h' := h (fun _ => -1) (fun _ => -1) (3 / 2) (by
    unfold dnQ; simp; norm_num)
  rcases h' with hlb | hsl
  · simp [lb, xd, yp, yd, xp] at hlb; norm_num at hlb
  · simp [slack, xd, yd, dnQ] at hsl

/-- Consumer package: (1) + (2) + corrected (3) in one
conjunction, hypotheses only from the spec fields. -/
theorem consumer_package {n : ℕ} (s : Spec n) :
    (∀ C : ℝ, s.Clo ≤ C → C ≤ s.Chi → dnC s.dg s.ds C ≤ s.A)
    ∧ slack s.x s.y
        = ∑ t, (min (max (-s.x t) 0) (max (s.y t) 0)
            + min (max (-s.y t) 0) (max (s.x t) 0))
    ∧ lb s.x s.y ≤ dnQ s.x s.y
    ∧ dnQ s.x s.y ≤ xd s.x + yd s.y
    ∧ (s.A < dnQ s.x s.y
        → s.A < lb s.x s.y ∨ 0 < slack s.x s.y
          ∨ dnQ s.x s.y = xd s.x + yd s.y) := by
  refine ⟨fun C hlo hhi => dnC_le_of_mem s hlo hhi,
    slack_identity s.x s.y, (lb_le_dnQ_le s.x s.y).1,
    (lb_le_dnQ_le s.x s.y).2, fun h => reporting_trichotomy s.x s.y h⟩

end DnInstantiationSpec
