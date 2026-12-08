import Collatz.Ledger.ShortcutRepresentatives
import Collatz.Ledger.ShortcutDrift

/-! # Source weights of connected shortcut endpoints -/

namespace CollatzConjecture

open Filter Function

/-- Connectivity of endpoints that can reach a common state within a short shortcut window. -/
def shortcutConnected (V : Finset ℕ) (W x y : ℕ) : Prop :=
  Relation.EqvGen (fun a b : ℕ => a ∈ V ∧ b ∈ V ∧
    ∃ i ≤ W, ∃ j ≤ W, shortcutStep^[i] a = shortcutStep^[j] b) x y

/-- A short path in the endpoint graph preserves boundedness across every edge. -/
theorem hasBoundedOrbit_iff_of_shortcutConnected {V : Finset ℕ} {W x y : ℕ}
    (h : shortcutConnected V W x y) : HasBoundedOrbit x ↔ HasBoundedOrbit y := by
  unfold shortcutConnected at h
  induction h with
  | rel a b hab =>
    obtain ⟨_, _, i, _, j, _, heq⟩ := hab
    exact hasBoundedOrbit_iff_of_commonShortcutEndpoint heq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Fraction of the positive source sample that has endpoints in the component of `v`. -/
noncomputable def shortcutComponentFraction (t N W : ℕ) (V : Finset ℕ) (v : ℕ) : ℝ :=
  positiveStartsFraction (fun n => shortcutStep^[t] n ∈ V ∧
    shortcutConnected V W v (shortcutStep^[t] n)) N

private theorem shortcutHitEndpoints_connected {V : Finset ℕ} {a t W l i j : ℕ}
    (hi : i ≤ t ∧ l ≤ i ∧ i ≤ l + W) (hj : j ≤ t ∧ l ≤ j ∧ j ≤ l + W)
    (hvi : shortcutStep^[t - i] a ∈ V) (hvj : shortcutStep^[t - j] a ∈ V) :
    shortcutConnected V W (shortcutStep^[t - i] a) (shortcutStep^[t - j] a) := by
  unfold shortcutConnected
  rcases le_total i j with hij | hji
  · apply Relation.EqvGen.symm _ _
    apply Relation.EqvGen.rel _ _
    refine ⟨hvj, hvi, j - i, by omega, 0, Nat.zero_le _, ?_⟩
    rw [iterate_zero_apply, ← iterate_add_apply, show j - i + (t - j) = t - i by omega]
  · apply Relation.EqvGen.rel _ _
    refine ⟨hvi, hvj, i - j, by omega, 0, Nat.zero_le _, ?_⟩
    rw [iterate_zero_apply, ← iterate_add_apply, show i - j + (t - i) = t - j by omega]

private theorem exists_of_positiveStartsFraction_pos {P : ℕ → Prop} {N : ℕ}
    (hp : 0 < positiveStartsFraction P N) : ∃ n, P n := by
  by_contra! hnone
  have hle := positiveStartsFraction_mono (P := P) (Q := fun _ => False) (fun n h => hnone n h) N
  have hzero : positiveStartsFraction (fun _ => False) N = 0 := by simp [positiveStartsFraction]
  exact (not_lt_of_ge (hle.trans_eq hzero)) hp

/-- All represented endpoints whose paths hit one escaping target in a short time window
lie in one unbounded component. Its weight retains their full source mass. -/
theorem exists_heavy_unboundedShortcutComponent_of_shortcutHitWindow
    {a t N W l : ℕ} {I V : Finset ℕ} {δ : ℝ}
    (hu : HasUnboundedOrbit a) (hδ : 0 < δ)
    (hI : ∀ k ∈ I, k ≤ t ∧ l ≤ k ∧ k ≤ l + W)
    (hmass : δ ≤ positiveStartsFraction (fun n =>
      (∃ k ∈ I, shortcutStep^[k] n = a) ∧ shortcutStep^[t] n ∈ V) N) :
    ∃ v ∈ V, HasUnboundedOrbit v ∧ δ ≤ shortcutComponentFraction t N W V v := by
  have endpoint_eq {n k : ℕ} (hk : k ∈ I) (he : shortcutStep^[k] n = a) :
      shortcutStep^[t - k] a = shortcutStep^[t] n := by
    rw [← he, ← iterate_add_apply, Nat.sub_add_cancel (hI k hk).1]
  obtain ⟨x, ⟨i, hi, he⟩, hv⟩ := exists_of_positiveStartsFraction_pos (hδ.trans_le hmass)
  have hvi : shortcutStep^[t - i] a ∈ V := (endpoint_eq hi he).symm ▸ hv
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (t - i) a
  refine ⟨_, hvi, hj ▸ hasUnboundedOrbit_iterate hu j, hmass.trans ?_⟩
  apply positiveStartsFraction_mono
  rintro n ⟨⟨k, hk, he⟩, hv⟩
  refine ⟨hv, ?_⟩
  rw [← endpoint_eq hk he]
  exact shortcutHitEndpoints_connected (hI i hi) (hI k hk) hvi ((endpoint_eq hk he).symm ▸ hv)

/-- Represented endpoints that can all reach the same unbounded target within the forward
window contribute their full mass to one unbounded component. -/
theorem exists_heavy_unboundedShortcutComponent_of_futureHit
    {a t N W : ℕ} {V : Finset ℕ} {δ : ℝ} (hu : HasUnboundedOrbit a) (hδ : 0 < δ)
    (hmass : δ ≤ positiveStartsFraction (fun n => shortcutStep^[t] n ∈ V ∧
      ∃ i ≤ W, shortcutStep^[i] (shortcutStep^[t] n) = a) N) :
    ∃ v ∈ V, HasUnboundedOrbit v ∧ δ ≤ shortcutComponentFraction t N W V v := by
  obtain ⟨x, hx, i, hi, he⟩ := exists_of_positiveStartsFraction_pos (hδ.trans_le hmass)
  refine ⟨shortcutStep^[t] x, hx, ?_, hmass.trans ?_⟩
  · apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).2
    intro hb
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 hu
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint (t := i) (u := 0) he).1 hb)
  · apply positiveStartsFraction_mono
    rintro y ⟨hy, j, hj, he'⟩
    exact ⟨hy, Relation.EqvGen.rel _ _ ⟨hx, hy, i, hi, j, hj, he.trans he'.symm⟩⟩

/-- At a common later clock, the source that hit an escaping target earlier cannot
reach the endpoint of the source that hit it later. -/
theorem not_forwardMatch_of_orderedShortcutHits {a t x y i j : ℕ}
    (hu : HasUnboundedOrbit a) (hij : i < j) (hjt : j ≤ t)
    (hi : shortcutStep^[i] x = a) (hj : shortcutStep^[j] y = a) :
    ¬∃ k, shortcutStep^[k] (shortcutStep^[t] x) = shortcutStep^[t] y := by
  rintro ⟨k, hk⟩
  have hx : shortcutStep^[t] x = shortcutStep^[t - i] a := by
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel (hij.le.trans hjt)]
  have hy : shortcutStep^[t] y = shortcutStep^[t - j] a := by
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hjt]
  rw [hx, hy, ← iterate_add_apply] at hk
  have htimes : t - j < k + (t - i) := by omega
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit a).1 hu
    ((hasBoundedOrbit_iff_shortcutBound a).2 (orbit_bounded_of_repeat htimes hk.symm))

/-- At cofinal cutoffs the uncapped representative list covers almost all sources, and
each heavy capped component has a representative with a checked repeat. -/
def CofinalHeavyShortcutChecks (t W R : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ (N C : ℕ) (A : Finset ℕ),
    N₀ ≤ N ∧ positiveStartsFraction (fun n => shortcutStep^[t N] n ∉ A) N < ε ∧
      let V := A.filter (fun v => v ≤ R N)
      ∀ v ∈ V, ε ≤ shortcutComponentFraction (t N) N (W N) V v →
        ∃ r u : ℕ, 0 < r ∧ returnOrRepeatCheck 0 C r = true ∧
          shortcutConnected V (W N) v (shortcutStep^[u] r)

private theorem noDivergentOrbit_of_unboundedHeavyComponents {t W R : ℕ → ℕ}
    (hcert : CofinalHeavyShortcutChecks t W R)
    (hheavy : ∀ n, 0 < n → HasUnboundedOrbit n → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ N in atTop, ∀ A : Finset ℕ, positiveStartsFraction (fun x => shortcutStep^[t N] x ∉ A) N < ε →
        let V := A.filter (fun v => v ≤ R N)
        ∃ v ∈ V, HasUnboundedOrbit v ∧ ε ≤ shortcutComponentFraction (t N) N (W N) V v) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨ε, hε, hlarge⟩ := hheavy n hn hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hlarge
  obtain ⟨N, C, A, hN, hsmall, hcheck⟩ := hcert ε hε N₀
  obtain ⟨v, hv, huv, hmass⟩ := hN₀ N hN A hsmall
  obtain ⟨r, u, hr, hrep, hlink⟩ := hcheck v hv hmass
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate u r
  have hb : HasBoundedOrbit (shortcutStep^[u] r) := hj ▸
    (hasBoundedOrbit_iterate_iff r j).2 (hasBoundedOrbit_of_repeatCheck hr hrep)
  exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit v).1 huv)
    ((hasBoundedOrbit_iff_of_shortcutConnected hlink).2 hb)

private theorem restrict_to_cappedEndpoints {P : ℕ → Prop} {N t R : ℕ} {A : Finset ℕ} {δ : ℝ}
    (hmass : δ ≤ positiveStartsFraction P N)
    (hheight : ∀ x, P x → shortcutStep^[t] x ≤ R)
    (hsmall : positiveStartsFraction (fun x => shortcutStep^[t] x ∉ A) N < δ / 2) :
    δ / 2 ≤ positiveStartsFraction (fun x => P x ∧ shortcutStep^[t] x ∈ A.filter (· ≤ R)) N := by
  have hle := positiveStartsFraction_le_inter_add_not P (fun x => shortcutStep^[t] x ∈ A) N
  have hmono := positiveStartsFraction_mono
      (P := fun x => P x ∧ shortcutStep^[t] x ∈ A)
      (Q := fun x => P x ∧ shortcutStep^[t] x ∈ A.filter (· ≤ R))
      (fun x hx => ⟨hx.1, Finset.mem_filter.mpr ⟨hx.2, hheight x hx.1⟩⟩) N
  linarith only [hle, hmono, hsmall, hmass]

/-- Under a timed hit-window lower bound before observation, certificates on heavy
components at cofinal cutoffs exclude divergence. -/
theorem noDivergentOrbit_of_cofinalHeavyShortcutComponentChecks (t W R : ℕ → ℕ)
    (hwindow : ∀ n, 0 < n → HasUnboundedOrbit n →
      ∃ (a : ℕ) (δ : ℝ), HasUnboundedOrbit a ∧ 0 < δ ∧
        ∀ᶠ N in atTop, ∃ (I : Finset ℕ) (l : ℕ),
          (∀ k ∈ I, k ≤ t N ∧ l ≤ k ∧ k ≤ l + W N ∧ shortcutStep^[t N - k] a ≤ R N) ∧
          δ ≤ positiveStartsFraction (fun x => ∃ k ∈ I, shortcutStep^[k] x = a) N)
    (hcert : CofinalHeavyShortcutChecks t W R) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_unboundedHeavyComponents hcert
  intro n hn hu
  obtain ⟨a, δ, hua, hδ, htime⟩ := hwindow n hn hu
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [htime] with N hN
  intro A hsmall
  obtain ⟨I, l, hI, hmass⟩ := hN
  have hheight (x : ℕ) (hx : ∃ k ∈ I, shortcutStep^[k] x = a) : shortcutStep^[t N] x ≤ R N := by
    obtain ⟨k, hk, heq⟩ := hx
    have hbound := (hI k hk).2.2.2
    rwa [← heq, ← iterate_add_apply, Nat.sub_add_cancel (hI k hk).1] at hbound
  exact exists_heavy_unboundedShortcutComponent_of_shortcutHitWindow hua (by positivity)
    (fun k hk => ⟨(hI k hk).1, (hI k hk).2.1, (hI k hk).2.2.1⟩)
    (restrict_to_cappedEndpoints hmass hheight hsmall)

/-- With a positive source mass reaching an escaping target just after observation,
the same finite component checks suffice. -/
theorem noDivergentOrbit_of_cofinalHeavyShortcutComponentChecks_of_futureHit (t W R : ℕ → ℕ)
    (hwindow : ∀ n, 0 < n → HasUnboundedOrbit n →
      ∃ (a : ℕ) (δ : ℝ), HasUnboundedOrbit a ∧ 0 < δ ∧
        ∀ᶠ N in atTop, δ ≤ positiveStartsFraction (fun x => shortcutStep^[t N] x ≤ R N ∧
          ∃ k ≤ W N, shortcutStep^[k] (shortcutStep^[t N] x) = a) N)
    (hcert : CofinalHeavyShortcutChecks t W R) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_unboundedHeavyComponents hcert
  intro n hn hu
  obtain ⟨a, δ, hua, hδ, htime⟩ := hwindow n hn hu
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [htime] with N hmass
  intro A hsmall
  let V := A.filter (· ≤ R N)
  have hrestricted := restrict_to_cappedEndpoints (R := R N) hmass (fun _ h => h.1) hsmall
  have hmono := positiveStartsFraction_mono
    (P := fun x => (shortcutStep^[t N] x ≤ R N ∧
      ∃ k ≤ W N, shortcutStep^[k] (shortcutStep^[t N] x) = a) ∧ shortcutStep^[t N] x ∈ V)
    (Q := fun x => shortcutStep^[t N] x ∈ V ∧ ∃ k ≤ W N, shortcutStep^[k] (shortcutStep^[t N] x) = a)
    (fun _ h => ⟨h.2, h.1.2⟩) N
  exact exists_heavy_unboundedShortcutComponent_of_futureHit hua (by positivity) (hrestricted.trans hmono)

end CollatzConjecture
