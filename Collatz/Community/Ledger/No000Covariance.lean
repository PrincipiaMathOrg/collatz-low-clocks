import Mathlib
import Collatz.Community.Ledger.No000SuperAtoms

set_option linter.unusedVariables false
set_option linter.style.longLine false

/-!
# The exact 3-adic covariance recursion for the critical no-`000` super-atom process

`Zk k y` (from `No000SuperAtoms`) is the number of generation-`k` super-atoms below `y`:
`Zk (k+1) y = 0, Zk k (4e+1), Zk k (2e+1) + Zk k (8e+5)` for `y = 3e, 3e+1, 3e+2`.
For all `c c' d d' : ℕ` let
`D k c c' d d' = Σ_{t < 3^k} Zk k (c t + c') · Zk k (d t + d')`,
so `C_k(α, β) = D k 1 0 α β`, `R_k = C_k(4, 1)` and `Σ Z_k² = C_k(1, 0)`.

* `Zk_succ_kids`: `Zk (k+1) y = Σ_{(m,o) ∈ kids (y % 3)} Zk k (m (y / 3) + o)` with
  `kids 0 = []`, `kids 1 = [(4,1)]`, `kids 2 = [(2,1), (8,5)]`.
* `D_succ` (**the covariance recursion `no000_var_rec`, inverse-free form**): for all parameters,
  `D (k+1) c c' d d' = Σ_{b<3} Σ_{(m,o) ∈ kids r} Σ_{(m',o') ∈ kids r'}
     D k (m c) (m e + o) (m' d) (m' e' + o')`
  where `c b + c' = 3 e + r`, `d b + d' = 3 e' + r'` (`r, r' < 3`). No coprimality is needed; the
  spec's `C_{m-1}(dα/c, (d(α+βc) - c)/(3c))` is the special case `c = 1, c' = 0` after the affine
  change of variables `u = m t + (m e + o)`.
* `C_succ`: the `c = 1, c' = 0` specialisation as an explicit sum of three residues.
* `R_eq_D`, `S2_eq_D`, `D_symm`, `D_zero`: the dictionary and basic symmetries.

Connection to Collatz: these are exact identities for second moments of Collatz predecessor
trees restricted to no three consecutive halvings; they quantify the 3-adic correlation between
the two children `f₁` and `f₁₀₀ = 4 f₁ + 1` of a super-atom, i.e. how far the real backward tree
is from an independent branching model.
-/

namespace CollatzConjecture.No000Covariance

open Finset CollatzConjecture.No000SuperAtoms

/-- The (multiplier, offset) pairs of the super-atom children by residue. -/
def kids : ℕ → List (ℕ × ℕ)
  | 1 => [(4, 1)]
  | 2 => [(2, 1), (8, 5)]
  | _ => []

theorem kids_zero : kids 0 = [] := rfl
theorem kids_one : kids 1 = [(4, 1)] := rfl
theorem kids_two : kids 2 = [(2, 1), (8, 5)] := rfl

theorem Zk_succ_kids (k y : ℕ) :
    Zk (k + 1) y = ((kids (y % 3)).map fun p => Zk k (p.1 * (y / 3) + p.2)).sum := by
  have h3 := Nat.mod_lt y (by norm_num : 3 > 0)
  have hy := Nat.div_add_mod y 3
  interval_cases h : y % 3
  · simp [Zk, h, kids]
  · simp only [Zk, h, kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    congr 1; omega
  · simp only [Zk, h, kids, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
    congr 1 <;> congr 1 <;> omega

/-- The bilinear sums `D k c c' d d' = Σ_{t<3^k} Zk k (c t + c') Zk k (d t + d')`. -/
def D (k c c' d d' : ℕ) : ℕ := ∑ t ∈ range (3 ^ k), Zk k (c * t + c') * Zk k (d * t + d')

theorem D_symm (k c c' d d' : ℕ) : D k c c' d d' = D k d d' c c' := by
  unfold D; exact sum_congr rfl fun t _ => mul_comm _ _

theorem D_zero (c c' d d' : ℕ) : D 0 c c' d d' = 1 := by simp [D, Zk]

theorem R_eq_D (k : ℕ) : RS k = D k 1 0 4 1 := by simp [RS, D]

theorem S2_eq_D (k : ℕ) : S2 k = D k 1 0 1 0 := by simp [S2, D, sq]

theorem list_sum_mul {α : Type*} (L₁ L₂ : List α) (f g : α → ℕ) :
    (L₁.map f).sum * (L₂.map g).sum = (L₁.map fun p => (L₂.map fun q => f p * g q).sum).sum := by
  induction L₁ with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, ih]
    congr 1
    exact (List.sum_map_mul_left _ _ _).symm

theorem sum_list_comm {α : Type*} (N : ℕ) (L : List α) (g : ℕ → α → ℕ) :
    ∑ s ∈ range N, (L.map (g s)).sum = (L.map fun p => ∑ s ∈ range N, g s p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [sum_add_distrib, ih]

/-- One factor of a generation-`k+1` term, split at `t = 3 s + b`. -/
theorem Zk_succ_affine (k c c' s b : ℕ) :
    Zk (k + 1) (c * (3 * s + b) + c') =
      ((kids ((c * b + c') % 3)).map fun p =>
        Zk k ((p.1 * c) * s + (p.1 * ((c * b + c') / 3) + p.2))).sum := by
  rw [Zk_succ_kids]
  have e1 : (c * (3 * s + b) + c') % 3 = (c * b + c') % 3 := by
    rw [show c * (3 * s + b) + c' = (c * b + c') + 3 * (c * s) by ring, Nat.add_mul_mod_self_left]
  have e2 : (c * (3 * s + b) + c') / 3 = c * s + (c * b + c') / 3 := by
    rw [show c * (3 * s + b) + c' = (c * b + c') + 3 * (c * s) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    ring
  rw [e1, e2]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1; ring

/-- **The exact covariance recursion** (inverse-free form of `no000_var_rec`). -/
theorem D_succ (k c c' d d' : ℕ) :
    D (k + 1) c c' d d' =
      ∑ b ∈ range 3, ((kids ((c * b + c') % 3)).map fun p =>
        ((kids ((d * b + d') % 3)).map fun q =>
          D k (p.1 * c) (p.1 * ((c * b + c') / 3) + p.2)
            (q.1 * d) (q.1 * ((d * b + d') / 3) + q.2)).sum).sum := by
  unfold D
  rw [pow_succ', sum_range_three_mul]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  have key : ∀ b, ∑ s ∈ range (3 ^ k),
      Zk (k + 1) (c * (3 * s + b) + c') * Zk (k + 1) (d * (3 * s + b) + d') =
      ((kids ((c * b + c') % 3)).map fun p =>
        ((kids ((d * b + d') % 3)).map fun q =>
          ∑ t ∈ range (3 ^ k), Zk k (p.1 * c * t + (p.1 * ((c * b + c') / 3) + p.2)) *
            Zk k (q.1 * d * t + (q.1 * ((d * b + d') / 3) + q.2))).sum).sum := by
    intro b
    simp only [Zk_succ_affine, list_sum_mul]
    rw [sum_list_comm]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [sum_list_comm]
  have k0 := key 0
  simp only [add_zero] at k0
  rw [sum_add_distrib, sum_add_distrib, k0, key 1, key 2]

/-- The `C_k(α, β) = D k 1 0 α β` specialisation: residue `b = 0` contributes nothing, and the
first factor has the single child `4s+1` (`b = 1`) or the two children `2s+1`, `8s+5` (`b = 2`). -/
theorem C_succ (k α β : ℕ) :
    D (k + 1) 1 0 α β =
      ((kids ((α + β) % 3)).map fun q =>
          D k 4 1 (q.1 * α) (q.1 * ((α + β) / 3) + q.2)).sum +
      ((kids ((α * 2 + β) % 3)).map fun q =>
          D k 2 1 (q.1 * α) (q.1 * ((α * 2 + β) / 3) + q.2) +
          D k 8 5 (q.1 * α) (q.1 * ((α * 2 + β) / 3) + q.2)).sum := by
  rw [D_succ]
  simp [sum_range_succ, kids_zero, kids_one, kids_two, List.sum_map_add]

/-- The `R_k` recursion recovered from the general one:
`3^{k+1} R_{k+1} = D_k(4,1; 8,3) + D_k(4,1; 32,13)`, which is `3^k (C_k(2,1) + C_k(8,5))`
after the change of variables `u = 4t + 1` (`No000SuperAtoms.RS_succ`). -/
theorem RS_succ_D (k : ℕ) : RS (k + 1) = D k 4 1 8 3 + D k 4 1 32 13 := by
  rw [R_eq_D, C_succ]
  simp [kids]

end CollatzConjecture.No000Covariance
