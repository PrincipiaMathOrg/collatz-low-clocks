import Mathlib.Tactic

/-
Sparse window incidence: the exact congruence/window core.

Context (notes n-f98abf6fad, part lean-fe95b187dafb): on the named live-H
subchart one considers `c ≡ 82 [MOD 576]` (with Source / noPurchased /
noFunded guards retained separately) and sparse-window candidates
`B = c - (72 + 144k)` with the window condition `72 + 144k < √c`
(equivalently `k < √c / 144` up to the offset), where `B` is a genuine
`(2;1,4)` parent, i.e. `B ≡ 10 [MOD 144]`.

This file proves, with no hypotheses beyond the displayed arithmetic:
1. the congruence is forced: `c ≡ 82 [MOD 576]` gives
   `c - (72 + 144k) ≡ 10 [MOD 144]` for every `k` with `72 + 144k ≤ c`;
2. incidence at the congruence/window level is unavoidable: for every
   `c ≡ 82 [MOD 576]` with `5184 < c`, the `k = 0` candidate already lies
   in the window (`72 < √c`, stated as `72 * 72 < c`) and is a
   `(2;1,4)` parent.  Hence avoidance of a named cofinal subchart can
   never follow from congruence or density alone: any avoidance proof
   must use the genuine-S membership of `B` and the Source guards on `c`
   simultaneously, exactly as the incidence audit concluded;
3. the window condition in squared form and injectivity of the
   candidate map in `k`;
4. the audit's sample arithmetic, by `decide`.

Nothing here defines or assumes the genuine-S / Source / noPurchased /
noFunded predicates, which are not landed Lean definitions; the precise
incidence statement involving them is delegated separately.
-/

namespace SparseWindowIncidence

/-- The forced congruence: a sparse-window candidate below a
`c ≡ 82 [MOD 576]` is automatically a `(2;1,4)` parent. -/
theorem candidate_mod_144 {c k : ℕ} (hc : c % 576 = 82)
    (hk : 72 + 144 * k ≤ c) :
    (c - (72 + 144 * k)) % 144 = 10 := by
  omega

/-- The difference itself is forced to `72 [MOD 144]`. -/
theorem diff_mod_144 (k : ℕ) : (72 + 144 * k) % 144 = 72 := by
  omega

/-- Conversely, if `c ≡ 82 [MOD 576]`, `B ≡ 10 [MOD 144]` and `B ≤ c`,
then the difference has the sparse-window shape `72 + 144k` for some `k`
provided the difference is at least `72` and congruent to `72` mod `144`,
which the two congruences force. -/
theorem exists_k_of_congruences {c B : ℕ} (hc : c % 576 = 82)
    (hB : B % 144 = 10) (hle : B ≤ c) (hge : 72 ≤ c - B) :
    ∃ k, c - B = 72 + 144 * k := by
  refine ⟨(c - B - 72) / 144, ?_⟩
  omega

/-- Forced incidence at congruence/window level: for every large
`c ≡ 82 [MOD 576]`, the `k = 0` candidate `B = c - 72` is a `(2;1,4)`
parent inside the sparse window `72 * 72 < c` (i.e. `72 < √c`).
So no avoidance statement for a cofinal subchart of such `c` can be
proved from congruence and the window alone. -/
theorem forced_incidence {c : ℕ} (hc : c % 576 = 82) (hbig : 72 * 72 < c) :
    ∃ B, B = c - 72 ∧ B % 144 = 10 ∧ 72 * 72 < c ∧ B < c := by
  exact ⟨c - 72, rfl, by omega, hbig, by omega⟩

/-- Window condition, squared form: `72 + 144k` is below `√c` in the
sense `(72 + 144k)^2 < c` iff `k` is below the corresponding bound;
in particular any admissible `k` satisfies `144 * k < c` once `c > 0`,
and more sharply `(144 * k)^2 < c`. -/
theorem window_sq_lt {c k : ℕ} (h : (72 + 144 * k) * (72 + 144 * k) < c) :
    (144 * k) * (144 * k) < c ∧ 72 + 144 * k ≤ c := by
  constructor
  · have h1 : (144 * k) * (144 * k) ≤ (72 + 144 * k) * (72 + 144 * k) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have h2 : 72 + 144 * k ≤ (72 + 144 * k) * (72 + 144 * k) :=
      Nat.le_mul_self _
    omega

/-- Count bound: the admissible offsets `k` with `(72 + 144k)^2 < c`
all satisfy `k < c`, and indeed `144 * k < c` for `c ≥ 1` is implied
by the squared window together with `72 + 144k ≥ 144k`.  The useful
form: distinct admissible `k` give distinct candidates `B`. -/
theorem candidate_injective {c k₁ k₂ : ℕ}
    (h₁ : 72 + 144 * k₁ ≤ c) (h₂ : 72 + 144 * k₂ ≤ c)
    (h : c - (72 + 144 * k₁) = c - (72 + 144 * k₂)) : k₁ = k₂ := by
  omega

/-- The audit sample (note n-f98abf6fad): `c = 3892333330`,
`B = 3892313962`, difference `19368 = 72 + 144 * 134`, and the
difference is inside the window since `19368^2 < c`. -/
theorem sample_incidence :
    3892333330 - 3892313962 = 72 + 144 * 134 ∧
    3892313962 % 144 = 10 ∧
    (72 + 144 * 134) * (72 + 144 * 134) < 3892333330 ∧
    3892333330 % 576 = 82 := by
  decide

/-- Cofinality obstruction, stated plainly: there are arbitrarily large
`c ≡ 82 [MOD 576]` admitting a window candidate that is a `(2;1,4)`
parent.  Any avoidance theorem for a named subchart must therefore
restrict `c` by more than the congruence (Source/noPurchased/noFunded)
or restrict `B` by genuine-S membership. -/
theorem arbitrarily_large_incidence (N : ℕ) :
    ∃ c B, N < c ∧ c % 576 = 82 ∧ B = c - 72 ∧ B % 144 = 10 ∧
      72 * 72 < c := by
  refine ⟨82 + 576 * (N + 10), 82 + 576 * (N + 10) - 72, by omega, by omega,
    rfl, by omega, by omega⟩

end SparseWindowIncidence
