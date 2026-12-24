import Collatz.Community.Ledger.TriplingLow0PredecessorSix

/-! # A bounded-depth predecessor return in the same binary window

The OOH block iterates at every depth. At the exact binary depths 3r,
1 <= r <= 4, the resulting earlier edge and both terminal labels fit the
original caller's budget. All other unit-window tests remain hypotheses.
-/

namespace CollatzConjecture.TriplingLow0PredecessorBoundedDepth

private theorem ooh_block (c : ℕ) (positive : 0 < c) :
    shortcutStep^[3] (32*c-5) = 36*c-5 := by
  have h := shortcutIterate_add_pow 3 3 (4*c-1)
  rw [show shortcutStep^[3] 3=4 by decide, show shortcutSlope 3 3=9 by decide] at h
  rw [show 32*c-5=3+2^3*(4*c-1) by omega, h]
  omega

private theorem ooh_run (r v : ℕ) (positive : 0 < v) :
    shortcutStep^[3*r] (4*8^r*v-5) = 4*9^r*v-5 := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    have first := ooh_block (8^r*v) (by positivity)
    have start : 4*8^(r+1)*v-5=32*(8^r*v)-5 := by
      congr 1
      rw [pow_succ]
      ring
    have finish : 36*(8^r*v)-5=4*8^r*(9*v)-5 := by
      congr 1
      ring
    rw [show 3*(r+1)=3*r+3 by omega, Function.iterate_add_apply,
      start, first, finish, ih (9*v) (by omega)]
    congr 1
    rw [pow_succ]
    ring

private theorem power_budget (r : ℕ) (bound : r ≤ 4) :
    4096*9^r ≤ 6561*8^r := by
  have eight : 8^(4-r)*8^r=4096 := by
    rw [← Nat.pow_add, show 4-r+r=4 by omega]
  have nine : 9^(4-r)*9^r=6561 := by
    rw [← Nat.pow_add, show 4-r+r=4 by omega]
  calc
    4096*9^r = (8^(4-r)*8^r)*9^r := by rw [eight]
    _ = 8^(4-r)*(9^r*8^r) := by ring
    _ ≤ 9^(4-r)*(9^r*8^r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 8 ≤ 9) (4-r))
    _ = (9^(4-r)*9^r)*8^r := by ring
    _ = 6561*8^r := by rw [nine]

private theorem physical_paths (j : ℕ) :
    shortcutStep^[5] (20170+36864*j) = 1891+3456*j ∧
      shortcutStep^[5] (9*(20170+36864*j)-1) = 81*(1891+3456*j)-5 := by
  have lo := shortcutIterate_add_pow 5 10 (630+1152*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (5672+10368*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  constructor
  · rw [show 20170+36864*j=10+2^5*(630+1152*j) by omega, lo]
    omega
  · rw [show 9*(20170+36864*j)-1=25+2^5*(5672+10368*j) by omega, hi]
    omega

private theorem edge_at_depth {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j r v : ℕ) (_rpos : 1 ≤ r) (rbound : r ≤ 4)
    (vpos : 0 < v) (vodd : Odd v)
    (factor : 3192+5832*j=8^r*v)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  let u := 10085+18432*j
  let t := 1891+3456*j
  let b := 3191+5832*j
  let br := 9^r*v-1
  let N := 2*br-1
  have bp : 0 < b := by dsimp [b]; omega
  have succbr : br+1=9^r*v := by
    have : 0 < 9^r*v := by positivity
    dsimp [br]
    omega
  have succb : b+1=8^r*v := by dsimp [b]; omega
  have grow := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by omega : 8 ≤ 9) r)
  have brge : b ≤ br := by rw [← succb, ← succbr] at grow; omega
  have rawbudget := Nat.mul_le_mul_right v (power_budget r rbound)
  have budget : 4096*(br+1) ≤ 6561*(b+1) := by
    rw [succbr,succb]
    nlinarith [rawbudget]
  have cost : 16*br < 9*u := by
    dsimp [b] at budget
    dsimp [u]
    omega
  have brodd : Odd (br+1) := by
    rw [succbr]
    exact (show Odd (9 : ℕ) by decide).pow.mul vodd
  obtain ⟨w,hw⟩ := brodd
  have brtwice : br=2*w := by omega
  have wp : 0 < w := by omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b bp (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by omega) (by dsimp [b,u]; omega)
  have ew := earlier w wp (by omega)
  unfold PhysicalBinaryWindow.Edge at eb e3 ew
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
  have margin : 8*(N+1)<9*u := by dsimp [N]; omega
  have bank : PhysicalBinaryWindow.Window P 9 (8*(N+1)) :=
    fun z zp price => earlier z zp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv N bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t]; omega) (by dsimp [t,N,b] at *; omega)).trans
      (paid N (by dsimp [N]; omega) le_rfl).symm
  have lowernorm : 4*b-1=4*8^r*v-5 := by
    rw [show 4*8^r*v=4*(8^r*v) by ring, ← succb]
    omega
  have uppernorm : 4*9^r*v-5=4*br-1 := by
    rw [show 4*9^r*v=4*(9^r*v) by ring, ← succbr]
    omega
  have last_label := TrivialCycleLadder.label_iterate inv (3*r) (4*b-1)
  rw [lowernorm, ooh_run r v vpos, uppernorm] at last_label
  rw [← lowernorm] at last_label
  have final_label : P (4*b-1) ↔ P N := by
    rw [show N=4*w-1 by dsimp [N]; omega]
    exact last_label.trans (by simpa [brtwice, ← Nat.mul_assoc] using ew.symm)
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
    (j r : ℕ) (rpos : 1 ≤ r) (rbound : r ≤ 4)
    (divides : 2^(3*r) ∣ 3192+5832*j)
    (exact_depth : ¬ 2^(3*r+1) ∣ 3192+5832*j)
    (earlier : SparseBinaryDiagonal.Earlier P (10085+18432*j)) :
    PhysicalBinaryWindow.Edge P (10085+18432*j) := by
  obtain ⟨v,hv⟩ := divides
  have vp : 0 < v := by
    by_contra h
    have zero : v=0 := by omega
    rw [zero] at hv
    omega
  have not_two : ¬ 2 ∣ v := by
    intro h
    obtain ⟨w,hw⟩ := h
    apply exact_depth
    refine ⟨w,?_⟩
    rw [hv,hw,pow_succ]
    ring
  have vo : Odd v := by
    apply Nat.odd_iff.mpr
    have bound := Nat.mod_lt v (by omega : 0 < 2)
    by_contra h
    have zero : v%2=0 := by omega
    exact not_two (Nat.dvd_of_mod_eq_zero zero)
  have factor : 3192+5832*j=8^r*v := by
    rw [hv,Nat.pow_mul]
  exact edge_at_depth inv j r v rpos rbound vp vo factor earlier

/-- Restore the original capped window after every guarded depth from one
through four, retaining all other unit tests and the caller's recovery. -/
theorem window_of_predecessor_bounded_depth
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
        (∃ j r : ℕ, u = 10085 + 18432 * j ∧
          1 ≤ r ∧ r ≤ 4 ∧
          2 ^ (3 * r) ∣ 3192 + 5832 * j ∧
          ¬ 2 ^ (3 * r + 1) ∣ 3192 + 5832 * j))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorSix.window_of_predecessor_six hp d cap
    (fun u => covered u ∨ ∃ j r : ℕ, u=10085+18432*j ∧
      1≤r ∧ r≤4 ∧ 2^(3*r)∣3192+5832*j ∧ ¬2^(3*r+1)∣3192+5832*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,rfl,rpos,rbound,divides,exact_depth⟩
    · exact recover u positive price old earlier
    · exact edge_of_guard inv j r rpos rbound divides exact_depth earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six | bounded
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr six))
    · exact Or.inl (Or.inr bounded)

#print axioms window_of_predecessor_bounded_depth

end CollatzConjecture.TriplingLow0PredecessorBoundedDepth
