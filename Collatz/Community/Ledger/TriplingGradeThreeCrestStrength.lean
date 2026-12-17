import Collatz.Community.Ledger.TriplingFixedNegativeJumpGrid

/-! # The complete grade-three crest ray

The two-way comparison at every positive y ≡ 20 modulo 27 is equivalent
to constancy of a positive shortcut-invariant label. The first crest, y = 20,
comes from the jump cofactor w = 3. The complete ray remains an open comparison.

The proof specializes the fixed-grade calibration. The constructive lane
supplied the grade-three descent and root organized it by residues modulo 16.
The paired and 313 reviews checked the cofactor domains. The all-crest theorem
of erichou/wtower is prior work on the strength of crest comparisons.
-/

namespace CollatzConjecture.TriplingGradeThreeCrestStrength

open private strip_power odd_step easy_half hard_arms from Collatz.Community.Ledger.TriplingFixedNegativeJumpGrid
open private halves minus_run from Collatz.Community.Ledger.TriplingBareNegativeOne48

private abbrev Invariant (P : ℕ → Prop) := ∀ n : ℕ, P n ↔ P (shortcutStep n)

/-- The complete ray supplies the grade-three floor at a bounded positive argument. -/
private theorem grade_three_core {P : ℕ → Prop} (inv : Invariant P)
    (ray : ∀ y : ℕ, 0 < y → y % 27 = 20 → (P y ↔ P (9*y+2)))
    (q : ℕ) (hq : 0 < q) : ∃ b : ℕ, 0 < b ∧ b ≤ q ∧ (P (27*q-1) ↔ P b) := by
  have jump : ∀ w : ℕ, 0 < w → Odd w → (27*w)%4=1 →
      (P (27*w-1) ↔ P (81*w-1)) := by
    intro w _ _ hard
    have wmod : w%4=3 := by
      rw [Nat.mul_mod] at hard
      change (3*(w%4))%4=1 at hard
      omega
    let t := w/4
    let y := 20+27*t
    have shape : w=4*t+3 := by dsimp [t]; omega
    have crest : 27*w=4*y+1 := by dsimp [y]; omega
    have middle := ray y (by dsimp [y]; omega) (by dsimp [y]; omega)
    rw [show 27*w-1=4*y by omega, show 81*w-1=3*(4*y+1)-1 by omega]
    exact (halves inv 2 y).trans (middle.trans (hard_arms inv y).symm)
  have floor := (TriplingFixedNegativeJumpGrid.deep_jump_iff_negative_floor
    (fun n _ => inv n) 3 (by decide)).mp jump
  obtain ⟨d,b,hb,unit,shape⟩ := strip_power 3 q (by decide) hq
  have divides : b ∣ q := ⟨3^d,shape.trans (Nat.mul_comm _ _)⟩
  have label := floor d b hb unit
  rw [show 3^(3+d)*b=27*q by rw [shape,pow_add]; ring] at label
  exact ⟨b,hb,Nat.le_of_dvd hq divides,label⟩

private theorem constancy_of_core {P : ℕ → Prop} (inv : Invariant P)
    (core : ∀ q : ℕ, 0 < q → ∃ b : ℕ, 0 < b ∧ b ≤ q ∧ (P (27*q-1) ↔ P b)) :
    ∀ n : ℕ, 0 < n → (P n ↔ P 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n smaller =>
    intro hn
    by_cases one : n=1
    · subst n
      rfl
    by_cases even : n%2=0
    · let t := n/2
      have shape : n=2*t := by dsimp [t]; omega
      have step : P (2*t) ↔ P t := halves inv 1 t
      rw [← shape] at step
      exact step.trans (smaller t (by omega) (by omega))
    by_cases four : n%4=1
    · let t := n/4
      have shape : n=4*t+1 := by dsimp [t]; omega
      have step := odd_step inv (2*t)
      rw [show 2*(2*t)+1=n by omega,show 3*(2*t)+2=2*(3*t+1) by omega] at step
      exact step.trans ((halves inv 1 (3*t+1)).trans (smaller _ (by omega) (by omega)))
    by_cases eight : n%8=7
    · let q := n/8+1
      have hq : 0<q := by dsimp [q]; omega
      have qlt : q<n := by dsimp [q]; omega
      have shape : n=8*q-1 := by dsimp [q]; omega
      have run : P (8*q-1) ↔ P (27*q-1) := minus_run inv 3 q hq
      obtain ⟨b,hb,leq,label⟩ := core q hq
      rw [← shape] at run
      exact run.trans (label.trans (smaller b (leq.trans_lt qlt) hb))
    let t := n/16
    by_cases three : n%16=3
    · have shape : n=16*t+3 := by dsimp [t]; omega
      let u := 4*t+1
      have run : P (4*u-1) ↔ P (9*u-1) := minus_run inv 2 u (by dsimp [u]; omega)
      rw [show 4*u-1=n by dsimp [u]; omega,show 9*u-1=4*(9*t+2) by dsimp [u]; omega] at run
      exact run.trans ((halves inv 2 (9*t+2)).trans (smaller _ (by omega) (by omega)))
    · have eleven : n%16=11 := by omega
      have shape : n=16*t+11 := by dsimp [t]; omega
      let u := 4*t+3
      have hu : 0<u := by dsimp [u]; omega
      have ult : u<n := by dsimp [u]; omega
      have run : P (4*u-1) ↔ P (9*u-1) := minus_run inv 2 u hu
      rw [show 4*u-1=n by dsimp [u]; omega] at run
      have fork := easy_half inv (9*u) (by dsimp [u]; omega)
      rw [show 3*(9*u)=27*u by omega] at fork
      obtain ⟨b,hb,leu,label⟩ := core u hu
      exact run.trans (fork.trans (label.trans (smaller b (leu.trans_lt ult) hb)))

/-- The full two-way ray y ≡ 20 modulo 27 has the strength of positive label constancy. -/
theorem crest_mod27_iff_constancy {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n))) :
    (∀ y : ℕ, 0 < y → y % 27 = 20 →
      (P y ↔ P (9 * y + 2))) ↔
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) := by
  constructor
  · intro ray
    have inv : Invariant P := by
      intro n
      by_cases zero : n=0
      · subst n
        simp [shortcutStep]
      · exact hp n (Nat.pos_of_ne_zero zero)
    exact constancy_of_core inv (grade_three_core inv ray)
  · intro constant y hy _
    exact (constant y hy).trans (constant (9*y+2) (by omega)).symm

#print axioms crest_mod27_iff_constancy

end CollatzConjecture.TriplingGradeThreeCrestStrength
