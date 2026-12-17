import Mathlib

namespace BjDefinitions

open Classical

/-- Shortcut Collatz step. -/
def shortcut (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Starting progression `p(q) = 10021 + 13122q`. -/
def prog (q : ℕ) : ℕ := 10021 + 13122 * q

/-- Persistence window `H_j(m)`: `T^i m ≥ m` for `1 ≤ i ≤ 5j`. -/
def H (j m : ℕ) : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ 5 * j → m ≤ shortcut^[i] m

/-- Eligible exponent for root `m`: `2 ≤ e ≤ 13` and `2^e * m ≡ 4 (mod 9)`. -/
def Eligible (m e : ℕ) : Prop := 2 ≤ e ∧ e ≤ 13 ∧ (2 ^ e * m) % 9 = 4

/-- Last odd predecessor `b = (2^e * m - 1) / 3`. -/
def predB (m e : ℕ) : ℕ := (2 ^ e * m - 1) / 3

/-- First arrival at `m` at time `t` in the clock band `4.8j < t ≤ 4.84j`,
all earlier values strictly above `m`, last odd state before arrival `b`. -/
def FirstArrival (j m b n : ℕ) : Prop :=
  ∃ t : ℕ, 48 * j < 10 * t ∧ 100 * t ≤ 484 * j ∧ shortcut^[t] n = m ∧
    (∀ s : ℕ, s < t → m < shortcut^[s] n) ∧
    ∃ s : ℕ, s < t ∧ shortcut^[s] n = b ∧
      ∀ r : ℕ, s < r → r < t → Even (shortcut^[r] n)

/-- `U_j(m,e)`: starts `p(q) < 2^j` first arriving at `m` through `b`. -/
noncomputable def U (j m e : ℕ) : ℕ :=
  (Finset.filter (fun q => prog q < 2 ^ j ∧ FirstArrival j m (predB m e) (prog q))
    (Finset.range (2 ^ j))).card

/-- `V_j(m,e)` (the `e+2` branch in the paper indexing): starts
`4 * p(q) + 1 < 2^j` first arriving at `m` through `c = 4 * b + 1`. -/
noncomputable def V (j m e : ℕ) : ℕ :=
  (Finset.filter
    (fun q => 4 * prog q + 1 < 2 ^ j ∧
      FirstArrival j m (4 * predB m e + 1) (4 * prog q + 1))
    (Finset.range (2 ^ j))).card

/-- Index set of pairs `(m, e)` with `m < 2^j`, `m > 1`, `m` coprime to `6`,
`m ^ 512 ≤ 2 ^ j`, `H_j(m)`, and `e` eligible. -/
noncomputable def pairs (j : ℕ) : Finset (ℕ × ℕ) :=
  Finset.filter
    (fun x => 1 < x.1 ∧ Nat.Coprime x.1 6 ∧ x.1 ^ 512 ≤ 2 ^ j ∧ H j x.1 ∧
      Eligible x.1 x.2)
    (Finset.range (2 ^ j) ×ˢ Finset.range 14)

/-- `B_j = ∑ U_j(m,e) * V_j(m,e)`. -/
noncomputable def B (j : ℕ) : ℕ := ∑ x ∈ pairs j, U j x.1 x.2 * V j x.1 x.2

/-- `M_j = max min(U_j, V_j)` (sup, so `0` on the empty index set). -/
noncomputable def M (j : ℕ) : ℕ := (pairs j).sup (fun x => min (U j x.1 x.2) (V j x.1 x.2))

/-- Abstract counting bound: the sum of products is at most
`M * ∑ (U + V)` where `M = sup min(U, V)`. -/
theorem sum_mul_le_sup_min_mul_sum_add {ι : Type*} (s : Finset ι)
    (u v : ι → ℕ) :
    ∑ x ∈ s, u x * v x ≤
      (s.sup (fun x => min (u x) (v x))) * ∑ x ∈ s, (u x + v x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hmin : min (u x) (v x) ≤ s.sup (fun x => min (u x) (v x)) :=
    Finset.le_sup (f := fun x => min (u x) (v x)) hx
  calc u x * v x = min (u x) (v x) * max (u x) (v x) := by
        rw [min_mul_max]
    _ ≤ (s.sup (fun x => min (u x) (v x))) * (u x + v x) := by
        apply Nat.mul_le_mul hmin
        rcases le_total (u x) (v x) with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega

/-- Abstract counting bound: `M ^ 2 ≤ ∑ U * V` unless `M = 0`. -/
theorem sup_min_sq_le_sum_mul {ι : Type*} (s : Finset ι) (u v : ι → ℕ) :
    (s.sup (fun x => min (u x) (v x))) ^ 2 ≤ ∑ x ∈ s, u x * v x ∨
      s.sup (fun x => min (u x) (v x)) = 0 := by
  by_cases h0 : s.sup (fun x => min (u x) (v x)) = 0
  · exact Or.inr h0
  · left
    have hne : s.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      simp [hs] at h0
    obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup s hne (fun x => min (u x) (v x))
    have hterm : u x * v x ≤ ∑ y ∈ s, u y * v y :=
      Finset.single_le_sum (f := fun y => u y * v y) (fun y _ => Nat.zero_le _) hx
    have hsq : (min (u x) (v x)) ^ 2 ≤ u x * v x := by
      rcases le_total (u x) (v x) with h | h
      · rw [min_eq_left h, sq]; exact Nat.mul_le_mul_left _ h
      · rw [min_eq_right h, sq]; exact Nat.mul_le_mul_right _ h
    rw [hsup]
    exact le_trans hsq hterm

/-- `B_j ≤ M_j * ∑ (U_j + V_j)`. -/
theorem B_le_M_mul_sum (j : ℕ) :
    B j ≤ M j * ∑ x ∈ pairs j, (U j x.1 x.2 + V j x.1 x.2) :=
  sum_mul_le_sup_min_mul_sum_add (pairs j) (fun x => U j x.1 x.2)
    (fun x => V j x.1 x.2)

/-- `M_j ^ 2 ≤ B_j` unless `M_j = 0`. -/
theorem M_sq_le_B (j : ℕ) : (M j) ^ 2 ≤ B j ∨ M j = 0 :=
  sup_min_sq_le_sum_mul (pairs j) (fun x => U j x.1 x.2) (fun x => V j x.1 x.2)

/-- Conditional upper bound: if the total first-arrival count
`∑ (U_j + V_j) ≤ 2 * 2^j` (unique first entrance), then `B_j ≤ 2 * 2^j * M_j`. -/
theorem B_le_two_N_M (j : ℕ)
    (hcount : ∑ x ∈ pairs j, (U j x.1 x.2 + V j x.1 x.2) ≤ 2 * 2 ^ j) :
    B j ≤ 2 * 2 ^ j * M j := by
  calc B j ≤ M j * ∑ x ∈ pairs j, (U j x.1 x.2 + V j x.1 x.2) := B_le_M_mul_sum j
    _ ≤ M j * (2 * 2 ^ j) := Nat.mul_le_mul_left _ hcount
    _ = 2 * 2 ^ j * M j := by ring

end BjDefinitions
