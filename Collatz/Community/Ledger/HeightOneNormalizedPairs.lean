import Mathlib.Tactic

namespace CollatzConjecture.HeightOneNormalizedPairs

/-- The branch on which the first physical head is even. The normalized form is
    (x, 3^d*x+c). The orientation is preserved on this branch. -/
def firstEven (d : ℕ) (c : ℤ) : ℕ × ℤ :=
  if c % 2 = 0 then (d, c / 2) else (d+1, (3*c+1)/2)

/-- Two of the genuine parity branches suffice to test boundedness. -/
structure Closed (P : ℕ → ℤ → Prop) : Prop where
  even : ∀ d c, P d c → P (firstEven d c).1 (firstEven d c).2
  oddZero : ∀ d, P d 0 → P d ((1-(3:ℤ)^d)/2)

private theorem advance {P : ℕ → ℤ → Prop} (closed : Closed P) (d : ℕ)
    (c : ℤ) (nonzero : c ≠ 0) (mem : P d c) : ∃ y : ℤ, y ≠ 0 ∧ P (d+1) y := by
  generalize he : c.natAbs = k
  induction k using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    obtain hstep := closed.even d c mem
    by_cases heven : c % 2 = 0
    · have eqn : c = 2*(c/2) := by omega
      have ha : c.natAbs = 2*(c/2).natAbs := by
        conv_lhs => rw [eqn, Int.natAbs_mul]
        rfl
      have nz : c/2 ≠ 0 := by omega
      have hh : 0 < (c/2).natAbs := Int.natAbs_pos.mpr nz
      have lt : (c/2).natAbs < k := by omega
      exact ih _ lt (c/2) nz (by simpa [firstEven, heven] using hstep) rfl
    · exact ⟨(3*c+1)/2, by omega, by simpa [firstEven, heven] using hstep⟩

theorem reaches_arbitrary_degree {P : ℕ → ℤ → Prop} (closed : Closed P)
    {d : ℕ} {c : ℤ} (nonzero : c ≠ 0) (mem : P d c) (n : ℕ) :
    ∃ y : ℤ, y ≠ 0 ∧ P (d+n) y := by
  induction n with
  | zero => exact ⟨_,nonzero,mem⟩
  | succ n ih =>
    obtain ⟨z,hz,hp⟩ := ih
    exact advance closed (d+n) z hz hp

/-- Every state in a successor-closed set with bounded slope degree is equality. -/
theorem bounded_closed {P : ℕ → ℤ → Prop} (closed : Closed P) (m : ℕ)
    (bound : ∀ d c, P d c → d ≤ m) {d : ℕ} {c : ℤ} (mem : P d c) :
    d=0 ∧ c=0 := by
  have onlyZero : ∀ {a : ℕ} {z : ℤ}, P a z → z=0 := by
    intro a z hz
    by_contra nonzero
    obtain ⟨b,_,hb⟩ := reaches_arbitrary_degree closed nonzero hz (m+1)
    have := bound _ _ hb
    omega
  have hc := onlyZero mem
  subst c
  have h := onlyZero (closed.oddZero d mem)
  cases d with
  | zero => exact ⟨rfl,rfl⟩
  | succ n =>
    rw [pow_succ] at h
    have hp : 0 < (3:ℤ)^n := pow_pos (by decide) _
    omega

#print axioms reaches_arbitrary_degree
#print axioms bounded_closed

end CollatzConjecture.HeightOneNormalizedPairs
