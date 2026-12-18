import Collatz.Community.Ledger.TriplingLow0PredecessorBoundedDepth

/-! Extend the same binary window by the OOHH exit after the repeated OOH block. -/

namespace CollatzConjecture.TriplingLow0PredecessorRemainderOne

open private ooh_run physical_paths from Collatz.Community.Ledger.TriplingLow0PredecessorBoundedDepth

private theorem oohh_exit (c : ℕ) (odd : Odd c) :
    shortcutStep^[4] (8*c-5) = (9*c-5)/2 := by
  obtain ⟨w,hw⟩ := odd
  have h := shortcutIterate_add_pow 4 3 w
  rw [show shortcutStep^[4] 3=2 by decide, show shortcutSlope 4 3=9 by decide] at h
  rw [show 8*c-5=3+2^4*w by omega, h]
  omega

private theorem power_budget (r : ℕ) (bound : r ≤ 3) :
    512*9^r ≤ 729*8^r := by
  have eight : 8^(3-r)*8^r=512 := by
    rw [← Nat.pow_add, show 3-r+r=3 by omega]
  have nine : 9^(3-r)*9^r=729 := by
    rw [← Nat.pow_add, show 3-r+r=3 by omega]
  calc
    512*9^r = (8^(3-r)*8^r)*9^r := by rw [eight]
    _ = 8^(3-r)*(9^r*8^r) := by ring
    _ ≤ 9^(3-r)*(9^r*8^r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 8 ≤ 9) (3-r))
    _ = (9^(3-r)*9^r)*8^r := by ring
    _ = 729*8^r := by rw [nine]

private theorem edge_at_remainder {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j r v : ℕ) (rbound : r ≤ 3) (vpos : 0 < v) (vodd : Odd v)
    (factor : 3192+5832*j=2*8^r*v)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  let u := 10085+18432*j
  let t := 1891+3456*j
  let b := 3191+5832*j
  let c := 9^r*v
  have cp : 0 < c := by dsimp [c]; positivity
  have co : Odd c := (show Odd (9 : ℕ) by decide).pow.mul vodd
  obtain ⟨w,hw⟩ := co
  let N := 9*w+2
  have np : 0 < N := by dsimp [N]; omega
  have twiceN : 2*N+5=9*c := by dsimp [N]; omega
  have succb : b+1=2*(8^r*v) := by dsimp [b]; nlinarith [factor]
  have grow := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by omega : 8 ≤ 9) r)
  change 8^r*v ≤ c at grow
  have nge : b ≤ N := by omega
  have raw := Nat.mul_le_mul_right v (power_budget r rbound)
  have scaled : 1024*c ≤ 729*(b+1) := by
    dsimp [c]
    nlinarith [raw]
  have budget : 2048*N ≤ 6561*b+1441 := by nlinarith [scaled]
  have margin : 8*(N+1)<9*u := by
    dsimp [b] at budget
    dsimp [u]
    omega
  have bp : 0 < b := by dsimp [b]; omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b bp (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3
  simp only [← Nat.mul_assoc] at e3
  have middle := inv (8*b-1)
  rw [show shortcutStep (8*b-1)=12*b-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=24*b-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [b,t]
    omega] at upper
  have chain : P (4*b-1) ↔ P (81*t-5) :=
    eb.trans (middle.trans (e3.trans upper.symm))
  have bank : PhysicalBinaryWindow.Window P 9 (8*(N+1)) :=
    fun z zp price => earlier z zp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv N bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t]; omega) (by dsimp [t,b] at *; omega)).trans
      (paid N np le_rfl).symm
  have lowernorm : 4*b-1=4*8^r*(2*v)-5 := by
    have eq : 4*8^r*(2*v)=4*(b+1) := by nlinarith [succb]
    rw [eq]
    omega
  have uppernorm : 4*9^r*(2*v)-5=8*c-5 := by dsimp [c]; congr 1; ring
  have first := TrivialCycleLadder.label_iterate inv (3*r) (4*b-1)
  rw [lowernorm, ooh_run r (2*v) (by omega), uppernorm, ← lowernorm] at first
  have last := TrivialCycleLadder.label_iterate inv 4 (8*c-5)
  rw [oohh_exit c ⟨w,hw⟩, show (9*c-5)/2=N by omega] at last
  have final_label : P (4*b-1) ↔ P N := first.trans last
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (20170+36864*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(20170+36864*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u]; omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=20170+36864*j by dsimp [u]; omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))

private theorem edge_of_guard {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j r : ℕ) (rbound : r ≤ 3)
    (divides : 2^(3*r+1) ∣ 3192+5832*j)
    (exact_depth : ¬ 2^(3*r+2) ∣ 3192+5832*j)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  obtain ⟨v,hv⟩ := divides
  have vp : 0 < v := by
    by_contra h
    have zero : v=0 := by omega
    rw [zero] at hv
    omega
  have not_two : ¬ 2 ∣ v := by
    rintro ⟨w,hw⟩
    apply exact_depth
    refine ⟨w,?_⟩
    rw [hv,hw,show 3*r+2=(3*r+1)+1 by omega,pow_succ]
    ring
  have vo : Odd v := by
    apply Nat.odd_iff.mpr
    have bound := Nat.mod_lt v (by omega : 0 < 2)
    by_contra h
    exact not_two (Nat.dvd_of_mod_eq_zero (by omega))
  have factor : 3192+5832*j=2*8^r*v := by
    rw [hv,pow_succ,Nat.pow_mul]
    ring
  exact edge_at_remainder inv j r v rbound vp vo factor earlier

theorem window_of_predecessor_remainder_one
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j) ∨
        (∃ j : ℕ, u = 869 + 18432 * j) ∨
        (∃ j r : ℕ, u = 10085 + 18432 * j ∧ 1 ≤ r ∧
          ((r ≤ 4 ∧
            2 ^ (3 * r) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 1) ∣ 3192 + 5832 * j) ∨
           (r ≤ 3 ∧
            2 ^ (3 * r + 1) ∣ 3192 + 5832 * j ∧
            ¬ 2 ^ (3 * r + 2) ∣ 3192 + 5832 * j))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorBoundedDepth.window_of_predecessor_bounded_depth hp d cap
    (fun u => covered u ∨ ∃ j r : ℕ, u=10085+18432*j ∧
      1≤r ∧ r≤3 ∧ 2^(3*r+1)∣3192+5832*j ∧ ¬2^(3*r+2)∣3192+5832*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,rfl,_,rbound,divides,exact_depth⟩
    · exact recover u positive price old earlier
    · exact edge_of_guard inv j r rbound divides exact_depth earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six | ⟨j,r,eq,rpos,oldDepth | newDepth⟩
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr (Or.inl six)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,r,eq,rpos,oldDepth⟩)))
    · exact Or.inl (Or.inr ⟨j,r,eq,rpos,newDepth⟩)

#print axioms window_of_predecessor_remainder_one

end CollatzConjecture.TriplingLow0PredecessorRemainderOne
