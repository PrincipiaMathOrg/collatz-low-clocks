import Mathlib
import Collatz.Community.Ledger.LeastLiveSourceRank

/-!
# The least-live-source rank `Vτ`: everything off S is free, Step on S is exactly two meetings

Inputs: `SourceRule rays`, `RayBounds rays K`. Put `Vτ c = tau c` on sparse `c` and `9c+1` off S.
Every live request has `Vτ(parent) = tau(parent) ≤ source`. Hence:

* `interval_tau`: under `Below` at `Vτ` at any `b`, `P n ↔ P 1` for every `0 < n < Vτ b`.
* `outside_tau`: off S, `Q P c` follows from `Below` at `Vτ` (no constant `K` enters the rank).
* `agreement_tau`: Step at `Vτ` on sparse `B` alone gives `Q P B` at every `B ≡ 1 (mod 9)`.
* `step_tau_two_meetings`: at sparse `B`, `Q P B` follows once `B` and `9B-1` each meet the orbit of
  a positive start below `tau B`.
* `step_tau_meeting`: the `4B-1 ≤ tau B` form (one smaller start meeting `4B-1`).
* `lt_K_mul_tau`: at sparse `B`, `B < K * tau B`; the only general lower bound for `tau`.
-/

namespace CollatzConjecture.TauRankReduction

open Function TriplingAffineRoute TriplingOneFamilySparseRequests LeastLiveSourceRank

/-- The least-live-source rank: `tau` on the sparse set, `9c+1` off it. -/
noncomputable def Vtau (fuel : ℕ → ℕ) (rays : List RequestRay) (c : ℕ) : ℕ :=
  if sparse fuel rays c = true then tau fuel rays c else 9 * c + 1

theorem vtau_sparse {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ}
    (hit : sparse fuel rays c = true) : Vtau fuel rays c = tau fuel rays c := by
  simp [Vtau, hit]

theorem vtau_off {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ}
    (off : sparse fuel rays c = false) : Vtau fuel rays c = 9 * c + 1 := by
  simp [Vtau, off]

/-- Every live request is priced at most at its own source. -/
theorem vtau_parent_le {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) {r : RequestRay} (mem : r ∈ rays) {t : ℕ}
    (live : drops (source r t) (fuel (source r t)) (source r t) = false) :
    Vtau fuel rays (parent r t) ≤ source r t := by
  obtain ⟨stride, ray⟩ := bounds r mem
  rw [vtau_sparse (sparse_of_request mem stride (ray t).2.1 live)]
  exact tau_le mem live

/-- The interval at rank `Vτ`: everything below `Vτ b` is settled. -/
theorem interval_tau {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {b N n : ℕ}
    (below : TriplingAgreementBelowWith (Vtau fuel rays) P b)
    (hN : N < Vtau fuel rays b) (hn : 0 < n) (le : n ≤ N) : P n ↔ P 1 :=
  TriplingRequestSourceRank.interval_of_source_budget (fuel := fuel) raw bounds hp
    (fun r mem t hx live => lt_of_le_of_lt ((vtau_parent_le bounds mem live).trans hx) hN)
    below hn le

/-- Off the sparse set, Step at `Vτ` holds outright. -/
theorem outside_tau {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {c : ℕ}
    (pc : 0 < c) (off : sparse fuel rays c = false)
    (below : TriplingAgreementBelowWith (Vtau fuel rays) P c) : Q P c := by
  have hN : 9 * c < Vtau fuel rays c := by rw [vtau_off off]; omega
  have lo := interval_tau raw bounds hp below hN pc (by omega)
  have hi := interval_tau raw bounds hp below hN (show 0 < 9 * c - 1 by omega) (by omega)
  exact lo.trans hi.symm

/-- **Reduction.** Step at `Vτ` on the sparse set gives agreement at every `B ≡ 1 (mod 9)`. -/
theorem agreement_tau {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (callback : ∀ B, 0 < B → sparse fuel rays B = true →
      TriplingAgreementBelowWith (Vtau fuel rays) P B → Q P B)
    {B : ℕ} (pB : 0 < B) (adm : B % 9 = 1) : Q P B := by
  apply TriplingLowClockRank.agreement_of_rank_step (V := Vtau fuel rays) ?_ pB adm
  intro c pc _ below
  cases hit : sparse fuel rays c with
  | true => exact callback c pc hit below
  | false => exact outside_tau raw bounds hp pc hit below

/-- Step on S at `Vτ` from two meetings with starts below `tau B`. -/
theorem step_tau_two_meetings {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B y y' i j i' j' : ℕ} (hit : sparse fuel rays B = true)
    (below : TriplingAgreementBelowWith (Vtau fuel rays) P B)
    (hy : 0 < y) (hyB : y < tau fuel rays B) (hy' : 0 < y') (hyB' : y' < tau fuel rays B)
    (meet : shortcutStep^[i] B = shortcutStep^[j] y)
    (meet' : shortcutStep^[i'] (9 * B - 1) = shortcutStep^[j'] y') : Q P B := by
  have hV := vtau_sparse hit
  have sy := interval_tau raw bounds hp below (N := y) (by omega) hy le_rfl
  have sy' := interval_tau raw bounds hp below (N := y') (by omega) hy' le_rfl
  have lo := TriplingResidualFirstPassage.label hp i B
  have hi := TriplingResidualFirstPassage.label hp i' (9 * B - 1)
  rw [meet, ← TriplingResidualFirstPassage.label hp j y] at lo
  rw [meet', ← TriplingResidualFirstPassage.label hp j' y'] at hi
  exact (lo.trans sy).trans (hi.trans sy').symm

/-- Step on S at `Vτ` from one smaller start meeting `4B-1`, when `4B-1 ≤ tau B`. -/
theorem step_tau_meeting {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B y i j : ℕ} (hB : 0 < B) (hit : sparse fuel rays B = true)
    (hy : 0 < y) (hyB : y < 4 * B - 1) (cut : 4 * B - 1 ≤ tau fuel rays B)
    (below : TriplingAgreementBelowWith (Vtau fuel rays) P B)
    (meet : shortcutStep^[i] (4 * B - 1) = shortcutStep^[j] y) : Q P B := by
  have meet9 : shortcutStep^[i] (9 * B - 1) = shortcutStep^[j + 2] y := by
    rw [← StepFailsAtComponentMin.two_steps B hB, ← iterate_add_apply, add_comm i 2,
      iterate_add_apply, meet, ← iterate_add_apply, add_comm]
  have hV := vtau_sparse hit
  refine TriplingRequestSourceRank.step_of_source_budget_meeting (fuel := fuel) (N := 4 * B - 2)
    raw bounds hp hB (by omega) hy (by omega) ?_ below meet9
  intro r mem t le live
  have := vtau_parent_le bounds mem live
  omega

/-- At sparse `B`, `B < K * tau B`. -/
theorem lt_K_mul_tau {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (bounds : RayBounds rays K) {B : ℕ} (hit : sparse fuel rays B = true) :
    B < K * tau fuel rays B := by
  obtain ⟨r, mem, t, _, eq, _, live⟩ := sparse_iff.mp hit
  obtain ⟨r', mem', t', src, par, _⟩ :=
    tau_spec (fuel := fuel) (rays := rays) (c := B) ⟨_, r, mem, t, rfl, eq, live⟩
  have := ((bounds r' mem').2 t').2.2
  rw [src, par] at this
  exact this

end CollatzConjecture.TauRankReduction
