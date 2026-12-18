import Collatz.Ledger.OddBlockStride

/-!
# Contraction before the first exceptional block

Only odd inputs pay a correction. The height floor is needed through the
prescribed run, even when the rows used for the carry extend further.
-/
namespace CollatzConjecture.OddBlock
set_option maxHeartbeats 3000000
noncomputable section

def top (m c : ℕ) := (3*m+1)^c
def base (m s c : ℕ) := m^c * 2^s

/-- The integer test for a strict decrease during R consecutive blocks. -/
structure Budget (m s c R : ℕ) : Prop where
  pos : 0 < m
  stride : 0 < s
  weak : top m c ≤ base m s c
  strict : top m c ^ R * (3*m+1) < 2 * base m s c ^ R * m

variable {m x s c R i : ℕ}

theorem local_step (p : m ≤ x) :
    base m 1 (odds x 1) * atTime x 1 ≤ top m (odds x 1) * x := by
  have a : atTime x 1 = shortcutStep x := rfl
  rw [a]
  by_cases e : Even x
  · simp [base,top,odds,shortcutOddCount,shortcutStep,e]
    omega
  · have g : 2 * shortcutStep x = 3*x+1 := by
      rw [shortcutStep,ite_eq_right e]
      have hv : x % 2 ≠ 0 := fun h => e (Nat.even_iff.mpr h)
      omega
    have k : odds x 1 = 1 := by simp [odds,shortcutOddCount,e]
    rw [k]
    simp only [base,top,pow_one,mul_assoc m 2,g]
    nlinarith

theorem path_bound (h : ∀ j ≤ i, m ≤ atTime x j) :
    base m i (odds x i) * atTime x i ≤ top m (odds x i) * x := by
  induction i with
  | zero => simp [base,top,odds,shortcutOddCount,atTime]
  | succ i ih =>
    have e := ih fun j hj => h j (by omega)
    have g := local_step (h i (by omega))
    rw [odds_add, time_add]
    let u := atTime x i
    let k := odds x i
    let l := odds u 1
    calc
      _ = base m i k * (base m 1 l * atTime u 1) := by
        change base m (i+1) (k+l) * atTime u 1 = _
        simp only [base,pow_add]
        ring
      _ ≤ base m i k * (top m l * u) := Nat.mul_le_mul_left _ g
      _ = top m l * (base m i k * u) := by ring
      _ ≤ top m l * (top m k * x) := Nat.mul_le_mul_left _ e
      _ = top m (k+l) * x := by unfold top; rw [pow_add]; ring

theorem Run.scale (r : Run x s c i) (f : ∀ j ≤ i*s, m ≤ atTime x j) :
    base m s c ^ i * atTime x (i*s) ≤ top m c ^ i * x := by
  have h := path_bound f
  rw [r.prefix le_rfl] at h
  have a : base m (i*s) (i*c) = base m s c ^ i := by
    rw [Nat.mul_comm i s, Nat.mul_comm i c]
    simp only [base,pow_mul,mul_pow]
  have b : top m (i*c) = top m c ^ i := by
    rw [Nat.mul_comm i c]
    simp only [top,pow_mul]
  rwa [a,b] at h

theorem Budget.cap (b : Budget m s c R) (r : Run x s c i)
    (f : ∀ j ≤ i*s, m ≤ atTime x j) : atTime x (i*s) ≤ x := by
  have h := b.pos
  have p : 0 < base m s c ^ i := by unfold base; positivity
  exact Nat.le_of_mul_le_mul_left
    ((r.scale f).trans (Nat.mul_le_mul_right x (Nat.pow_le_pow_left b.weak i))) p

theorem Budget.miss (b : Budget m s c R) (size : 2*x ≤ 3*m+1)
    (f : ∀ j ≤ R*s, m ≤ atTime x j) : ¬Run x s c R := by
  intro r
  apply (not_le_of_gt b.strict)
  calc
    _ ≤ 2 * (base m s c ^ R * atTime x (R*s)) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (f _ le_rfl))
    _ ≤ 2 * (top m c ^ R * x) := Nat.mul_le_mul_left _ (r.scale f)
    _ = top m c ^ R * (2*x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem Budget.first_miss (b : Budget m s c R) (size : 2*x ≤ 3*m+1)
    (f : ∀ j ≤ R*s, m ≤ atTime x j) :
    ∃ K < R, Run x s c K ∧ odds (atTime x (K*s)) s ≠ c := by
  have e : ∃ K, K < R ∧ odds (atTime x (K*s)) s ≠ c := by
    have h := b.miss size f
    unfold Run at h
    push Not at h
    exact h
  obtain ⟨p,n⟩ := Nat.find_spec e
  refine ⟨Nat.find e,p,?_,n⟩
  intro j hj
  by_contra ne
  exact Nat.find_min e hj ⟨lt_trans hj p,ne⟩

end
#print axioms path_bound
#print axioms Budget.cap
#print axioms Budget.first_miss

end CollatzConjecture.OddBlock
