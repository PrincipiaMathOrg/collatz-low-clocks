import Mathlib
import Collatz.Community.Ledger.TriplingRequestSourceRank
import Collatz.Community.Ledger.StepFailsAtComponentMin

/-!
# The least-live-source rank and the exact original request cutoff

Under `SourceRule rays` and `RayBounds rays K` (inputs), a *live request* is a pair `(r ∈ rays, t)`
whose source `x = source r t` survives the ordinary prefix test:
`drops x (fuel x) x = false`. It requests the comparison at `c = parent r t`.

* `tau fuel rays c` = least source `x` of a live request for `c` (`sInf`, so `0` if there is none).
* `rho fuel rays B` = least source `x` of a live request for some `c ≥ B` (`0` if none).
* `OriginalBudget fuel rays B N` = the budget of `step_of_original_budget_meeting`:
  every live request with source `≤ N` has parent `< B`.

Results:
* `originalBudget_iff_lt_rho`: if some live request asks for a `c ≥ B`, the budget holds through `N`
  exactly when `N < rho B`; `originalBudget_of_none`: otherwise it holds for every `N`.
* `rankBudget_iff`: at sparse `B` the budget at the one-family rank `rank fuel rays K` is the
  original (numerical) budget; hence `rankBudget_iff_lt_rho`.
* `step_of_lt_rho`: original-rank Step at sparse `B` for any meeting with a start `≤ N < rho B`.
* `step_of_tau_meeting`: at `V = tau`, a positive start `y < 4B-1` meeting `4B-1`, together with
  `4B-1 ≤ tau B`, gives `Q P B` under `Below`.
Everything factors through `TriplingRequestSourceRank` (no new interval induction).
-/

namespace CollatzConjecture.LeastLiveSourceRank

open Function TriplingAffineRoute TriplingOneFamilySparseRequests

/-- A live request of `rays` for `c` with source `x`. -/
def LiveFor (fuel : ℕ → ℕ) (rays : List RequestRay) (c x : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, source r t = x ∧ parent r t = c ∧
    drops (source r t) (fuel (source r t)) (source r t) = false

/-- A live request of `rays` for some `c ≥ B` with source `x`. -/
def LiveAbove (fuel : ℕ → ℕ) (rays : List RequestRay) (B x : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, source r t = x ∧ B ≤ parent r t ∧
    drops (source r t) (fuel (source r t)) (source r t) = false

/-- Least live source of a request for `c` (`0` when there is none). -/
noncomputable def tau (fuel : ℕ → ℕ) (rays : List RequestRay) (c : ℕ) : ℕ :=
  sInf {x | LiveFor fuel rays c x}

/-- Least live source of a request for some `c ≥ B` (`0` when there is none). -/
noncomputable def rho (fuel : ℕ → ℕ) (rays : List RequestRay) (B : ℕ) : ℕ :=
  sInf {x | LiveAbove fuel rays B x}

/-- The budget of `step_of_original_budget_meeting` through `N`. -/
def OriginalBudget (fuel : ℕ → ℕ) (rays : List RequestRay) (B N : ℕ) : Prop :=
  ∀ r ∈ rays, ∀ t, source r t ≤ N →
    drops (source r t) (fuel (source r t)) (source r t) = false → parent r t < B

/-- The budget of `step_of_source_budget_meeting` at rank `V` through `N`. -/
def RankBudget (fuel : ℕ → ℕ) (rays : List RequestRay) (V : ℕ → ℕ) (B N : ℕ) : Prop :=
  ∀ r ∈ rays, ∀ t, source r t ≤ N →
    drops (source r t) (fuel (source r t)) (source r t) = false → V (parent r t) < V B

theorem tau_le {fuel : ℕ → ℕ} {rays : List RequestRay} {r : RequestRay} (mem : r ∈ rays) {t : ℕ}
    (live : drops (source r t) (fuel (source r t)) (source r t) = false) :
    tau fuel rays (parent r t) ≤ source r t :=
  Nat.sInf_le ⟨r, mem, t, rfl, rfl, live⟩

theorem rho_le {fuel : ℕ → ℕ} {rays : List RequestRay} {r : RequestRay} (mem : r ∈ rays) {t B : ℕ}
    (ge : B ≤ parent r t)
    (live : drops (source r t) (fuel (source r t)) (source r t) = false) :
    rho fuel rays B ≤ source r t :=
  Nat.sInf_le ⟨r, mem, t, rfl, ge, live⟩

/-- `tau c` is attained when `c` has a live request. -/
theorem tau_spec {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ} (h : ∃ x, LiveFor fuel rays c x) :
    LiveFor fuel rays c (tau fuel rays c) :=
  Nat.sInf_mem (s := {x | LiveFor fuel rays c x}) h

/-- `rho B` is attained when some `c ≥ B` has a live request. -/
theorem rho_spec {fuel : ℕ → ℕ} {rays : List RequestRay} {B : ℕ}
    (h : ∃ x, LiveAbove fuel rays B x) : LiveAbove fuel rays B (rho fuel rays B) :=
  Nat.sInf_mem (s := {x | LiveAbove fuel rays B x}) h

/-- **Exact cutoff.** When some live request asks for a `c ≥ B`, the original budget holds through
`N` iff `N < rho B`. -/
theorem originalBudget_iff_lt_rho {fuel : ℕ → ℕ} {rays : List RequestRay} {B N : ℕ}
    (h : ∃ x, LiveAbove fuel rays B x) :
    OriginalBudget fuel rays B N ↔ N < rho fuel rays B := by
  constructor
  · intro bud
    obtain ⟨r, mem, t, src, ge, live⟩ := rho_spec h
    by_contra hN
    have := bud r mem t (by omega) live
    omega
  · intro hN r mem t le live
    by_contra hge
    have := rho_le mem (not_lt.mp hge) live
    omega

/-- With no live request for any `c ≥ B`, the original budget holds through every `N`. -/
theorem originalBudget_of_none {fuel : ℕ → ℕ} {rays : List RequestRay} {B : ℕ}
    (h : ¬ ∃ x, LiveAbove fuel rays B x) (N : ℕ) : OriginalBudget fuel rays B N := by
  intro r mem t _ live
  by_contra hge
  exact h ⟨_, r, mem, t, rfl, not_lt.mp hge, live⟩

/-- At sparse `B`, the budget at the one-family rank is the original numerical budget. -/
theorem rankBudget_iff {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) {B N : ℕ} (hit : sparse fuel rays B = true) :
    RankBudget fuel rays (rank fuel rays K) B N ↔ OriginalBudget fuel rays B N := by
  have key : ∀ r ∈ rays, ∀ t,
      drops (source r t) (fuel (source r t)) (source r t) = false →
      (rank fuel rays K (parent r t) < rank fuel rays K B ↔ parent r t < B) := by
    intro r mem t live
    obtain ⟨stride, ray⟩ := bounds r mem
    rw [rank_at_sparse hit, rank_at_sparse (sparse_of_request mem stride (ray t).2.1 live)]
  constructor
  · intro bud r mem t le live
    exact (key r mem t live).mp (bud r mem t le live)
  · intro bud r mem t le live
    exact (key r mem t live).mpr (bud r mem t le live)

/-- **Exact cutoff at the one-family rank** (original sparse `B`). -/
theorem rankBudget_iff_lt_rho {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) {B N : ℕ} (hit : sparse fuel rays B = true)
    (h : ∃ x, LiveAbove fuel rays B x) :
    RankBudget fuel rays (rank fuel rays K) B N ↔ N < rho fuel rays B :=
  (rankBudget_iff bounds hit).trans (originalBudget_iff_lt_rho h)

/-- Original-rank Step at sparse `B` from any meeting whose start lies below the cutoff `rho B`. -/
theorem step_of_lt_rho {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B N y i j : ℕ} (hB : 0 < B) (hBN : B ≤ N) (hy : 0 < y) (hyN : y ≤ N)
    (hit : sparse fuel rays B = true)
    (cut : (∃ x, LiveAbove fuel rays B x) → N < rho fuel rays B)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (meet : shortcutStep^[i] (9*B-1) = shortcutStep^[j] y) : Q P B := by
  have paid : OriginalBudget fuel rays B N := by
    by_cases h : ∃ x, LiveAbove fuel rays B x
    · exact (originalBudget_iff_lt_rho h).mpr (cut h)
    · exact originalBudget_of_none h N
  exact TriplingRequestSourceRank.step_of_original_budget_meeting raw bounds hp hB hBN hy hyN
    hit paid below meet

/-- **The `tau` cutoff.** At `V = tau`, under `Below`, a positive start `y < 4B-1` whose orbit meets
that of `4B-1` gives `Q P B`, provided `4B-1 ≤ tau B`. -/
theorem step_of_tau_meeting {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B y i j : ℕ} (hB : 0 < B) (hy : 0 < y) (hyB : y < 4*B-1)
    (cut : 4*B-1 ≤ tau fuel rays B)
    (below : TriplingAgreementBelowWith (tau fuel rays) P B)
    (meet : shortcutStep^[i] (4*B-1) = shortcutStep^[j] y) : Q P B := by
  have meet9 : shortcutStep^[i] (9*B-1) = shortcutStep^[j+2] y := by
    rw [← StepFailsAtComponentMin.two_steps B hB, ← iterate_add_apply, add_comm i 2,
      iterate_add_apply, meet, ← iterate_add_apply, add_comm]
  refine TriplingRequestSourceRank.step_of_source_budget_meeting (fuel := fuel) (N := 4*B-2)
    raw bounds hp hB (by omega) hy (by omega) ?_ below meet9
  intro r mem t le live
  have := tau_le mem live
  omega

end CollatzConjecture.LeastLiveSourceRank
