import Mathlib.Tactic

namespace CollatzConjecture.Row314GuardedMergerGapCompletion

open Relation

abbrev Gap := ℕ × ℤ

/-- The first arm has slope `3^d` times the second arm's slope. The
    signed gap is its address minus `3^d` times the other address. The
    final rule only changes orientation at equal slopes. -/
inductive Move : Gap → Gap → Prop where
  | evenEven (d : ℕ) (a : ℤ) : Move (d,2*a) (d,a)
  | oddOdd (d : ℕ) (a : ℤ) : Move (d,2*a) (d,3*a+(1-(3:ℤ)^d)/2)
  | oddEven (d : ℕ) (a : ℤ) : Move (d,2*a+1) (d+1,3*a+2)
  | evenOdd (d : ℕ) (a : ℤ) : Move (d+1,2*a+1) (d,a+(1-(3:ℤ)^d)/2)
  | swap (a : ℤ) : Move (0,a) (0,-a)

private theorem halve_to_odd (d : ℕ) (g : ℤ) (nonzero : g≠0) :
    ∃ a, ReflTransGen Move (d,g) (d,2*a+1) ∧ (0<g → 0≤a ∧ 2*a+1≤g) := by
  by_cases even : g%2=0
  · let h := g/2
    have decomposition : g=2*h := by dsimp [h]; omega
    have notzero : h≠0 := by omega
    obtain ⟨a,steps,ordered⟩ := halve_to_odd d h notzero
    exact ⟨a,ReflTransGen.head (by simpa only [←decomposition] using Move.evenEven d h) steps,
      fun positive => ⟨(ordered (by omega)).1,(ordered (by omega)).2.trans (by omega)⟩⟩
  · let a := g/2
    have form : g=2*a+1 := by dsimp [a]; omega
    exact ⟨a,by rw [←form],fun positive => ⟨by omega,by omega⟩⟩
termination_by g.natAbs
decreasing_by
  rw [decomposition,Int.natAbs_mul]
  norm_num
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega)

private theorem return_to_balance (d : ℕ) (g : ℤ) :
    ∃ k, ReflTransGen Move (d,g) (0,k) := by
  induction d generalizing g with
  | zero => exact ⟨g,.refl⟩
  | succ d ih =>
    have prep : ∃ a, ReflTransGen Move (d+1,g) (d+1,2*a+1) := by
      by_cases zero : g=0
      · subst g
        let x := (1-(3:ℤ)^(d+1))/2
        have positive : 0<(3:ℤ)^d := by positivity
        have decomp : (3:ℤ)^(d+1)=(3:ℤ)^d*3 := by rw [pow_succ]
        have neq : x≠0 := by dsimp [x]; omega
        obtain ⟨a,steps,_⟩ := halve_to_odd (d+1) x neq
        exact ⟨a,.head (by simpa only [Int.mul_zero,Int.zero_add] using Move.oddOdd (d+1) 0) steps⟩
      · obtain ⟨a,steps,_⟩ := halve_to_odd (d+1) g zero
        exact ⟨a,steps⟩
    obtain ⟨a,toOdd⟩ := prep
    obtain ⟨k,rest⟩ := ih (a+(1-(3:ℤ)^d)/2)
    exact ⟨k,toOdd.trans (.head (Move.evenOdd d a) rest)⟩

private theorem balance_positive (g : ℤ) (nonnegative : 0≤g) :
    ReflTransGen Move (0,g) (0,0) := by
  by_cases zero : g=0
  · subst g
    exact .refl
  have pos : 0<g := lt_of_le_of_ne nonnegative (Ne.symm zero)
  obtain ⟨a,first,ordered⟩ := halve_to_odd 0 g zero
  obtain ⟨a_nonnegative,a_le⟩ := ordered pos
  have high : 0<3*a+2 := by omega
  obtain ⟨b,second,remaining⟩ := halve_to_odd 1 (3*a+2) (ne_of_gt high)
  obtain ⟨b_nonnegative,b_le⟩ := remaining high
  have smaller : b<g := by omega
  have back : Move (1,2*b+1) (0,b) := by simpa using Move.evenOdd 0 b
  exact first.trans (.head (Move.oddEven 0 a)
    (second.trans (.head back (balance_positive b b_nonnegative))))
termination_by g.natAbs
decreasing_by
  rw [←Int.toNat_of_nonneg b_nonnegative,←Int.toNat_of_nonneg nonnegative] at smaller ⊢
  omega

/-- The normalized gap has a finite controlled path to equal slopes and
    equal endpoints from every initial depth and signed gap. -/
theorem completion_from_every_gap (d : ℕ) (g : ℤ) : ReflTransGen Move (d,g) (0,0) := by
  obtain ⟨k,balance⟩ := return_to_balance d g
  apply balance.trans
  by_cases nonnegative : 0≤k
  · exact balance_positive k nonnegative
  · exact .head (Move.swap k) (balance_positive (-k) (by omega))

#print axioms completion_from_every_gap
end CollatzConjecture.Row314GuardedMergerGapCompletion
