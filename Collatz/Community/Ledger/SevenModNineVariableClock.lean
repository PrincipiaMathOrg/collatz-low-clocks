import Collatz.Ledger.SignedShortcutClock

/-! A smaller visitor at every dyadic depth on the alternating (1,2) tower. -/

namespace CollatzConjecture.SevenModNineVariableClock

open Function

private abbrev Segment (h p x y : ℕ) : Prop :=
  shortcutStep^[h] x = y ∧ shortcutOddCount h x = p

private theorem append {h p x y k q z : ℕ} (a : Segment h p x y)
    (b : Segment k q y z) : Segment (h+k) (p+q) x z := by
  constructor
  · rw [Nat.add_comm, iterate_add_apply, a.1, b.1]
  · rw [shortcutOddCount_add, a.1, a.2, b.2]

private theorem E {x y : ℕ} (eqn : x = 2*y) : Segment 1 0 x y := by
  simp [Segment, shortcutStep, shortcutOddCount, eqn]

private theorem O {x y : ℕ} (eqn : 3*x+1 = 2*y) : Segment 1 1 x y := by
  have ho : ¬Even x := by rw [Nat.even_iff]; omega
  constructor
  · simp [shortcutStep, ho, eqn]
  · simp [shortcutOddCount, ho]

private theorem lap (v : ℕ) (hv : 0 < v) : Segment 3 2 (8*v-5) (9*v-5) := by
  have a : Segment 1 1 (8*v-5) (12*v-7) := O (by omega)
  have b : Segment 1 1 (12*v-7) (18*v-10) := O (by omega)
  exact append (append a b) (E (by omega))

private theorem laps (L v : ℕ) (hv : 0 < v) :
    Segment (3*L) (2*L) (8^L*v-5) (9^L*v-5) := by
  induction L generalizing v with
  | zero => simp [Segment, shortcutOddCount]
  | succ L ih =>
    have a := lap (8^L*v) (by positivity)
    have b := ih (9*v) (by omega)
    rw [show 9*(8^L*v)=8^L*(9*v) by ring] at a
    have c := append a b
    rw [show 3*(L+1)=3+3*L by omega, show 2*(L+1)=2+2*L by omega,
      show 8^(L+1)*v=8*(8^L*v) by rw [pow_succ]; ring,
      show 9^(L+1)*v=9^L*(9*v) by rw [pow_succ]; ring]
    exact c

private theorem odds (k v : ℕ) (hv : 0 < v) :
    Segment k k (2^k*v-1) (3^k*v-1) := by
  induction k generalizing v with
  | zero => simp [Segment, shortcutOddCount]
  | succ k ih =>
    let z := 2^k*v
    have hz : 0 < z := by dsimp [z]; positivity
    have a : Segment 1 1 (2*z-1) (3*z-1) := O (by omega)
    have b := ih (3*v) (by omega)
    rw [show 3*z=2^k*(3*v) by dsimp [z]; ring] at a
    have c := append a b
    simpa only [z, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      Nat.add_comm 1] using c

private theorem restart (k w : ℕ) (hw : 0 < w) (ha : 3^k*w % 4 = 3) :
    let t := 1+4*(2^k*w)
    let A := 3^k*w
    Segment (k+5) (k+1) (2*t-5) ((3*A-1)/4) ∧
      Segment (k+4) (k+1) (t-5) ((3*A-1)/4) := by
  let z := 2^k*w
  let A := 3^k*w
  have hz : 0 < z := by dsimp [z]; positivity
  have hA : A % 4 = 3 := ha
  have a₁ : Segment 1 1 (2*(1+4*z)-5) (12*z-4) := O (by omega)
  have a₂ : Segment 1 0 (12*z-4) (6*z-2) := E (by omega)
  have a₃ : Segment 1 0 (6*z-2) (3*z-1) := E (by omega)
  have a₄ : Segment k k (3*z-1) (3*A-1) := by
    simpa only [A, z, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      odds k (3*w) (by omega)
  have a₅ : Segment 1 0 (3*A-1) ((3*A-1)/2) := E (by omega)
  have a₆ : Segment 1 0 ((3*A-1)/2) ((3*A-1)/4) := E (by omega)
  have b₁ : Segment 1 0 (1+4*z-5) (2*z-2) := E (by omega)
  have b₂ : Segment 1 0 (2*z-2) (z-1) := E (by omega)
  have b₃ := odds k w hw
  have b₄ : Segment 1 0 (A-1) ((A-1)/2) := E (by omega)
  have b₅ : Segment 1 1 ((A-1)/2) ((3*A-1)/4) := O (by omega)
  constructor
  · convert append (append (append (append (append a₁ a₂) a₃) a₄) a₅) a₆ using 1 <;> omega
  · convert append (append (append (append b₁ b₂) b₃) b₄) b₅ using 1 <;> omega

/-- On one odd residue of w modulo four at every depth r ≥ 2, the smaller start b
    and n meet at the displayed clocks with exactly the same number of odd departures.
    The identities hold independently of ternary restrictions on n. -/
theorem smaller_visitor_at_variable_clock (L r u w : ℕ) (hL : 1 ≤ L) (hr : 2 ≤ r)
    (hu : 0 < u) (hw : 0 < w) (shell : 9^L*u = 1+2^r*w)
    (phase : 3^(r-2)*w % 4 = 3) :
    let n := 2*8^L*u-5
    let b := 8^L*u-5
    let y := (3*(3^(r-2)*w)-1)/4
    0 < b ∧ b < n ∧
      shortcutStep^[3*L+r+3] n = y ∧ shortcutStep^[3*L+r+2] b = y ∧
      shortcutOddCount (3*L+r+3) n = 2*L+r-1 ∧
      shortcutOddCount (3*L+r+2) b = 2*L+r-1 := by
  let k := r-2
  have hkr : k+2=r := by dsimp [k]; omega
  have hshape : 9^L*u = 1+4*(2^k*w) := by rw [shell, ← hkr, pow_add]; ring
  have left := laps L (2*u) (by omega)
  have right := laps L u hu
  rw [show 8^L*(2*u)=2*8^L*u by ring, show 9^L*(2*u)=2*(9^L*u) by ring,
    hshape] at left
  rw [hshape] at right
  obtain ⟨a,b⟩ := restart k w hw phase
  have native := append left a
  have visitor := append right b
  have h8 : 8 ≤ 8^L := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 8) hL)
  have hprod : 8 ≤ 8^L*u := h8.trans (Nat.le_mul_of_pos_right _ hu)
  dsimp only
  refine ⟨by omega, by rw [Nat.mul_assoc]; omega, ?_, ?_, ?_, ?_⟩
  · rw [show 3*L+r+3=3*L+(k+5) by omega]
    exact native.1
  · rw [show 3*L+r+2=3*L+(k+4) by omega]
    exact visitor.1
  · rw [show 3*L+r+3=3*L+(k+5) by omega,
      show 2*L+r-1=2*L+(k+1) by omega]
    exact native.2
  · rw [show 3*L+r+2=3*L+(k+4) by omega,
      show 2*L+r-1=2*L+(k+1) by omega]
    exact visitor.2

#print axioms smaller_visitor_at_variable_clock
end CollatzConjecture.SevenModNineVariableClock
