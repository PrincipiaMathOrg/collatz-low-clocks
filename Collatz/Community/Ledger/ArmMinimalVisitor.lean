import Collatz.Community.Ledger.JointFourfoldFailure

/-! # The arm-minimal visitor of a source

If the odd start `a` reaches a nonperiodic target `x`, the least odd value `μ`
on its path to `x` is the unique odd number such that `a` first lands on `μ`
at cutoff `μ`, `μ` reaches `x`, and no odd value on the path from `μ` to `x`
is smaller than `μ`. So the starts reaching `x` split, without overlap, into
the first-landing cells of the arm-minimal visitors.
-/

namespace CollatzConjecture
namespace ArmMinimalVisitor

open Function JointFourfoldFailure

private theorem hit_unique {x n i j : ℕ} (hx : ∀ k > 0, collatzStep^[k] x ≠ x)
    (hi : collatzStep^[i] n = x) (hj : collatzStep^[j] n = x) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hx (j - i) (by omega)
      (by rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel hij.le, hj]; exact hi.symm)
  · exact hx (i - j) (by omega)
      (by rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel hji.le, hi]; exact hj.symm)

private theorem no_repeat_before_hit {x a i j T : ℕ} (hx : ∀ k > 0, collatzStep^[k] x ≠ x)
    (hT : collatzStep^[T] a = x) (hij : i < j) (hjT : j ≤ T) :
    collatzStep^[i] a ≠ collatzStep^[j] a := by
  intro h
  have h1 : collatzStep^[T - i + j] a = x := by
    rw [iterate_add_apply, ← h, ← iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ T), hT]
  have h2 := hit_unique hx h1 hT
  omega

/-- A property of `μ` relative to the target `x`: no odd value on the path
from `μ` to `x` is below `μ`. -/
def ArmMinimal (x μ : ℕ) : Prop :=
  ∀ t s : ℕ, collatzStep^[t] μ = x → s ≤ t → Odd (collatzStep^[s] μ) → μ ≤ collatzStep^[s] μ

/-- **Unique arm-minimal visitor.** An odd start reaching a nonperiodic target
first lands, at its own cutoff, on exactly one arm-minimal odd visitor. -/
theorem existsUnique_armMinimal_visitor {x a : ℕ} (hx : ∀ k > 0, collatzStep^[k] x ≠ x)
    (ha : Odd a) (hreach : reachesTarget x a) :
    ∃! μ : ℕ, Odd μ ∧ firstOddLanding μ a = some μ ∧ reachesTarget x μ ∧ ArmMinimal x μ := by
  classical
  obtain ⟨T, hT⟩ := hreach
  have hS : ((Finset.range (T + 1)).filter (fun s => Odd (collatzStep^[s] a))).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ha⟩⟩
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image _ (fun s => collatzStep^[s] a) hS
  obtain ⟨hmrange, hmodd⟩ := Finset.mem_filter.mp hmS
  have hmT : m ≤ T := by
    have := Finset.mem_range.mp hmrange
    omega
  have hminimal : ∀ s, s ≤ T → Odd (collatzStep^[s] a) →
      collatzStep^[m] a ≤ collatzStep^[s] a := fun s hs hodd =>
    hmin s (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hodd⟩)
  refine ⟨collatzStep^[m] a, ⟨hmodd, ?_, ?_, ?_⟩, ?_⟩
  · apply firstOddLanding_eq_some_iff.mpr
    refine ⟨m, rfl, le_refl _, hmodd, ?_⟩
    rintro s hs ⟨hle, hodd⟩
    have hge := hminimal s (by omega) hodd
    exact no_repeat_before_hit hx hT hs hmT (le_antisymm hle hge)
  · exact ⟨T - m, by rw [← iterate_add_apply, Nat.sub_add_cancel hmT, hT]⟩
  · intro t s ht hst hodd
    have htm : t + m = T := hit_unique hx (by rw [iterate_add_apply, ht]) hT
    rw [← iterate_add_apply] at hodd ⊢
    exact hminimal (s + m) (by omega) hodd
  · rintro μ' ⟨hodd', hland', ⟨t', ht'⟩, hmin'⟩
    obtain ⟨m', hm', _, _, hfirst⟩ := firstOddLanding_eq_some_iff.mp hland'
    have hsum : t' + m' = T := hit_unique hx (by rw [iterate_add_apply, hm', ht']) hT
    have hm'odd : Odd (collatzStep^[m'] a) := by rw [hm']; exact hodd'
    have hle : collatzStep^[m] a ≤ μ' := by
      have := hminimal m' (by omega) hm'odd
      rwa [hm'] at this
    rcases lt_trichotomy m m' with hlt | heq | hgt
    · exact (hfirst m hlt ⟨hle, hmodd⟩).elim
    · rw [heq, hm']
    · have hstep : collatzStep^[m - m'] μ' = collatzStep^[m] a := by
        rw [← hm', ← iterate_add_apply, Nat.sub_add_cancel hgt.le]
      have hge := hmin' t' (m - m') ht' (by omega) (by rw [hstep]; exact hmodd)
      rw [hstep] at hge
      exact le_antisymm hge hle

/-- Every start reaching a visitor of the arm reaches the target. -/
theorem reachesTarget_of_reaches_visitor {x y a : ℕ} (hy : reachesTarget x y)
    (ha : reachesTarget y a) : reachesTarget x a := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := ha
  exact ⟨i + j, by rw [iterate_add_apply, hj, hi]⟩

end ArmMinimalVisitor
end CollatzConjecture
