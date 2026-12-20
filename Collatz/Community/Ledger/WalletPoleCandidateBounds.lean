import Mathlib
namespace CollatzConjecture.WalletPoleCandidateBounds

inductive Back : ℕ → ℕ → ℚ → Prop
  | stop : Back 0 0 (-1)
  | even {m o : ℕ} {x : ℚ} : Back m o x → Back (m+1) o (2*x)
  | odd {m o : ℕ} {x : ℚ} : Back m o x → Back m (o+1) ((2*x-1)/3)

theorem interval {m o : ℕ} {x : ℚ} (h : Back m o x) : -(2:ℚ)^m≤x ∧ x≤-1 := by
  induction h with
  | stop => norm_num
  | @even m o x old ih =>
    obtain ⟨lo,hi⟩:=ih
    rw [pow_succ]
    constructor <;> linarith
  | @odd m o x old ih =>
    obtain ⟨lo,hi⟩:=ih
    have p : (1:ℚ)≤2^m := one_le_pow₀ (by norm_num)
    constructor <;> linarith

theorem cancel {m o w c G d budget : ℕ} (same : c+w+o=G+d) :
    2^(m+o)*3^w ≤ 2^d*budget ↔ 2^(G+m)*3^w≤2^(c+w)*budget := by
  have eqn : 2^(c+w)*(2^(m+o)*3^w) = 2^d*(2^(G+m)*3^w) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add]
    congr 2
    omega
  constructor
  · intro h
    have hv := Nat.mul_le_mul_left (2^(c+w)) h
    rw [eqn] at hv
    exact Nat.le_of_mul_le_mul_left (by convert hv using 1 <;> ring) (by positivity : 0<2^d)
  · intro h
    have hv := Nat.mul_le_mul_left (2^d) h
    rw [←eqn] at hv
    exact Nat.le_of_mul_le_mul_left (by convert hv using 1 <;> ring) (by positivity : 0<2^(c+w))

theorem finite {m w c G : ℕ} (gap : c+20≤G)
    (bound : 2^(G+m)*3^w≤2^(c+w)*3^30) : m≤27 ∧ w≤47 := by
  have left : 2^(c+20+m)*3^w≤2^(c+w)*3^30 :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans bound
  have red : 2^(20+m)*3^w≤2^w*3^30 := by
    rw [Nat.add_assoc,pow_add (2:ℕ) c (20+m),pow_add (2:ℕ) c w,Nat.mul_assoc,Nat.mul_assoc] at left
    exact Nat.le_of_mul_le_mul_left left (by positivity)
  have tw : 2^w≤3^w := Nat.pow_le_pow_left (by decide) _
  constructor
  · have light := (Nat.mul_le_mul_left (2^(20+m)) tw).trans red
    rw [Nat.mul_comm (2^(20+m))] at light
    have small := Nat.le_of_mul_le_mul_left light (by positivity : 0<2^w)
    by_contra! far
    have large : 2^48≤2^(20+m) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide +kernel : ¬(2^48≤3^30)).elim (large.trans small)
  · by_contra! far
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 48≤w)
    have small : 2^20*3^(48+j)≤2^(48+j)*3^30 :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans red
    have cmp : 2^j*(2^20*3^48)≤2^j*(2^48*3^30) := calc
      _ ≤ 3^j*(2^20*3^48) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 2^20*3^(48+j) := by rw [pow_add];ring
      _ ≤ 2^(48+j)*3^30 := small
      _ = _ := by rw [pow_add];ring
    exact (by decide +kernel : ¬(2^20*3^48≤2^48*3^30)).elim
      (Nat.le_of_mul_le_mul_left cmp (by positivity))
#print axioms interval
#print axioms cancel
#print axioms finite
end CollatzConjecture.WalletPoleCandidateBounds
