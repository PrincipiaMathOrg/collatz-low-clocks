import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314SeedLapDescent

open Function
open ThreeGradeLadder (oddc)
open Row314SeedContraction (Loop)
open Row314CommonRank (parent Paid)

private theorem count_blocks (j k b : ℕ) :
    oddc (j+k) b = oddc j b + oddc k (shortcutStep^[j] b) := by
  induction j generalizing b with
  | zero => simp [oddc]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [oddc, iterate_succ_apply, ih, Nat.add_assoc]

private theorem run_blocks (j k b : ℕ) :
    shortcutStep^[j+k] b = shortcutStep^[k] (shortcutStep^[j] b) := by
  rw [Nat.add_comm j k,iterate_add_apply]

/-- Repeat a certified two-step lap at a single anchor. -/
theorem laps {j b : ℕ} (one : Loop j 2 1 b) (r : ℕ) : Loop j (2*r) r b := by
  let y := shortcutStep^[j] b
  have back : shortcutStep^[2] y = y := (run_blocks j 2 b).symm.trans one.1
  have odd : oddc 2 y = 1 := by
    have n := one.2
    rw [count_blocks j 2 b] at n
    exact Nat.add_left_cancel n
  have repeats (k : ℕ) : shortcutStep^[2*k] y = y ∧ oddc (2*k) y = k := by
    induction k with
    | zero => simp [oddc]
    | succ k ih =>
      rw [show 2*(k+1)=2+2*k by omega,run_blocks 2 (2*k),count_blocks 2 (2*k)]
      simp [back,odd,ih.1,ih.2,Nat.one_add]
  exact ⟨(run_blocks j (2*r) b).trans (repeats r).1,
    (count_blocks j (2*r) b).trans (congrArg (oddc j b + ·) (repeats r).2)⟩

def buyer (a j r t : ℕ) := a+2^(j+2*r)*t
def helper (a j r t : ℕ) := a+2^j*(3^r*t)

/-- Every cofactor has the same two seed-return words and the same rank test. -/
theorem paid {a j : ℕ} (low : Loop j 2 1 (parent a))
    (high : Loop j 2 1 (9*parent a-1)) (r t : ℕ) (W : ℕ → ℕ)
    (price : W (parent (helper a j r t)) < W (parent (buyer a j r t))) :
    Paid W (buyer a j r t) := by
  exact Or.inr (Or.inl ⟨a,j,2*r,r,t,rfl,laps low r,laps high r,price⟩)

private theorem forms (a j r t : ℕ) :
    parent (helper a j r t) = parent a + 3^r*(288*2^j*t) ∧
    parent (buyer a j r t) = parent a + 4^r*(288*2^j*t) := by
  simp only [helper,buyer,parent,pow_add,pow_mul]
  constructor <;> ring

/-- A seed-class donor with at most the caller's fee is strictly cheaper at all
positive displacements. The displacements may have arbitrary ternary residues. -/
theorem smaller (a j r t : ℕ) (hr : 0<r) (ht : 0<t) :
    parent (helper a j r t) < parent (buyer a j r t) := by
  rw [(forms a j r t).1,(forms a j r t).2]
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- A uniformly bounded tariff can always be absorbed by enough laps. The
result covers every positive cofactor of one binary cylinder about the seed. -/
theorem bounded (a j g t : ℕ) (ht : 0<t) (seed : parent a ≤ 288*2^j)
    (low : Loop j 2 1 (parent a)) (high : Loop j 2 1 (9*parent a-1))
    (W : ℕ → ℕ) (r : ℕ) (hr : r=3*(g+1))
    (lower : parent (buyer a j r t) ≤ W (parent (buyer a j r t)))
    (upper : W (parent (helper a j r t)) ≤ 2^g*parent (helper a j r t)) :
    Paid W (buyer a j r t) := by
  apply paid low high r t W
  apply lt_of_le_of_lt upper
  apply lt_of_lt_of_le _ lower
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  have seedD : parent a ≤ D := seed.trans (Nat.le_mul_of_pos_right _ ht)
  have seedH : parent a ≤ 3^r*D := seedD.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have slope : 2^(g+1)*3^r ≤ 4^r := by
    rw [hr,pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have apos : 0 < parent a := by unfold parent; omega
  change 2^g*(parent a+3^r*D) < parent a+4^r*D
  calc
    2^g*(parent a+3^r*D) ≤ 2^g*(3^r*D+3^r*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right seedH _)
    _ = (2^(g+1)*3^r)*D := by rw [pow_succ]; ring
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ slope
    _ < parent a+4^r*D := by omega

#print axioms laps
#print axioms paid
#print axioms smaller
#print axioms bounded
end CollatzConjecture.Row314SeedLapDescent
