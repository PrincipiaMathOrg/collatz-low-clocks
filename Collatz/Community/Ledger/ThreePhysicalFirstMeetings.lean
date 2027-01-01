import Collatz.Community.Ledger.PhysicalUnequalClockBound
import Collatz.Community.Ledger.PhysicalFirstClockRay
import Collatz.Community.Ledger.ThreeProfilePaidRays

/-! First meetings in the square of independent shortcut clocks on the three physical rows. -/
namespace CollatzConjecture.ThreePhysicalFirstMeetings

open Function ThreeProfilePaidRays

/-- The corner is a meeting and is the only meeting in the closed clock square. -/
def First (B T : ℕ) : Prop :=
  shortcutStep^[T] B = shortcutStep^[T] (9*B-1) ∧
  ∀ i j : ℕ, i ≤ T → j ≤ T →
    shortcutStep^[i] B = shortcutStep^[j] (9*B-1) → i = T ∧ j = T

/-- Every parent in this subray of the index prefix has the same first meeting. -/
def FirstRay (W b d r e s T : ℕ) : Prop :=
  ∀ n : ℕ, First (W * (2^d * (2^e*n+s) + r) + b) T

theorem FirstRay.paid {W b d r e s T : ℕ} (h : FirstRay W b d r e s T) :
    PaidRay W b d r e s T := fun n => (h n).1

/-- The ordinary Collatz orbits meet with the specific smaller start `B`. -/
theorem First.meetsSmaller {B T : ℕ} (h : First B T) (pos : 0 < B) :
    MeetsSmaller (9*B-1) := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate T (9*B-1)
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate T B
  exact ⟨B, i, j, pos, by omega, hi.trans (h.1.symm.trans hj.symm)⟩

/-- A paid affine ray can be refined to a ray with an exact independent first clock. -/
private theorem affine_first (A b t : ℕ) (hA : 0 < A) (hb : 0 < b)
    (paid : ∀ k : ℕ, shortcutStep^[t] (A*k+b) = shortcutStep^[t] (9*(A*k+b)-1)) :
    ∃ T ≤ t, ∃ s : ℕ, ∀ n : ℕ, First (A*(2^t*(n+s))+b) T := by
  have upper (k : ℕ) : 9*(A*k+b)-1 = (9*A)*k+(9*b-1) := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  obtain ⟨T, hT, s, first⟩ := PhysicalFirstClockRay.first_clock_on_refinement A b (9*A) (9*b-1) t (fun n => by simpa only [upper] using paid n)
  let K := 3^t+1
  refine ⟨T, hT, K+s, ?_⟩
  intro n
  let k := 2^t*(n+(K+s))
  have spec := first (n+K)
  change shortcutStep^[T] (A*k+b) = shortcutStep^[T] (9*(A*k+b)-1) ∧ _
  have same : 2^t*(n+K+s) = k := by dsimp [k]; rw [Nat.add_assoc]
  dsimp only at spec
  rw [same, ←upper] at spec
  refine ⟨spec.1, ?_⟩
  intro i j hi hj meet
  have hk : K ≤ k := by dsimp [k]; exact (show K ≤ n+(K+s) by omega).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t))
  have hB : K ≤ A*k+b := hk.trans ((Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_right _ _))
  have eq : i = j := by
    by_contra ne
    have small := PhysicalUnequalClockBound.le_three_pow_of_meeting (by positivity)
      (by decide : Odd (9:ℕ)) (hi.trans hT) (hj.trans hT) ne meet
    change A*k+b ≤ 3^t at small
    dsimp [K] at hB
    omega
  subst j
  have endClock : i = T := by by_contra neq; exact spec.2 i (by omega) meet
  exact ⟨endClock,endClock⟩

/-- Refine a paid physical ray inside the same prefix; the first clock can only decrease. -/
theorem refine_paid {W b d r e s t : ℕ} (hW : 0 < W) (hb : 0 < b)
    (paid : PaidRay W b d r e s t) :
    ∃ E S T : ℕ, T ≤ t ∧ FirstRay W b d r E S T := by
  let A := W*2^d*2^e
  let b₀ := W*(2^d*s+r)+b
  have physical (n : ℕ) : W*(2^d*(2^e*n+s)+r)+b = A*n+b₀ := by dsimp [A,b₀]; ring
  have hp (n : ℕ) : shortcutStep^[t] (A*n+b₀) = shortcutStep^[t] (9*(A*n+b₀)-1) := by
    simpa only [←physical] using paid n
  obtain ⟨T, ht, shift, exactClock⟩ := affine_first A b₀ t (by dsimp [A]; positivity) (by dsimp [b₀]; positivity) hp
  refine ⟨e+t, 2^(e+t)*shift+s, T, ht, ?_⟩
  intro n
  have reindex : W*(2^d*(2^(e+t)*n+(2^(e+t)*shift+s))+r)+b = A*(2^t*(n+shift))+b₀ := by dsimp [A,b₀]; rw [pow_add]; ring
  exact reindex.symm ▸ exactClock n

/-- Every dyadic prefix of each physical row contains a subray with a uniform first
meeting which is unique throughout the square of independent clocks. -/
theorem every_prefix (d r : ℕ) :
    (∃ e s T : ℕ, FirstRay 288 244 d r e s T) ∧
    (∃ e s T : ℕ, FirstRay 144 91 d r e s T) ∧
    (∃ e s T : ℕ, FirstRay 288 82 d r e s T) := by
  have refineRow {W b : ℕ} (hW : 0 < W) (hb : 0 < b)
      (p : ∃ e s t, PaidRay W b d r e s t) : ∃ e s T, FirstRay W b d r e s T := by
    obtain ⟨_, _, _, p⟩ := p
    obtain ⟨e, s, T, _, h⟩ := refine_paid hW hb p
    exact ⟨e, s, T, h⟩
  exact ⟨refineRow (by decide) (by decide) (row224 d r),
    refineRow (by decide) (by decide) (row303 d r),
    refineRow (by decide) (by decide) (row314 d r)⟩

#print axioms First.meetsSmaller
#print axioms every_prefix

end CollatzConjecture.ThreePhysicalFirstMeetings
