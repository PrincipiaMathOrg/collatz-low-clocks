import Mathlib

/-!
# No-`0^(Z+1)` backward trees: super-atom divisibility, the no-`000` conservation law, and exact
3-adic moments of the critical no-`000` super-atom process

Backward steps of the shortcut Collatz map `T(2x) = x`, `T(2x+1) = (3x+2)` (i.e. `(3(2x+1)+1)/2`)
from a node `(y, c)` (`c` = length of the current run of even backward steps):

* the even child `(2y, c+1)`, allowed while `c < Z`;
* the odd child `((2y-1)/3, 0)`, present iff `y ≡ 2 (mod 3)`.

`gen Z y₀ n` is the multiset of depth-`n` nodes of the no-`0^(Z+1)` backward tree of `y₀`.

* `T_child`: every child `x` of `y` satisfies `T x = y`.
* `tree_size_eq`, `tree_size_dvd`: if the tree dies out by depth `N` then its size is exactly
  `(Z+1) · #{nodes with c = 0}`; in particular `(Z+1) ∣ |T|`.
* `Psi_step`, `Psi_telescope`: for `Z = 2` the integer weight
  `w(0,·) = (0,0,0)`, `w(1,·) = (1,1,0)`, `w(2,·) = (2,1,1)` satisfies the exact conservation law
  `Ψ_{n+1} + #{new c=0 nodes ≡ 0} = Ψ_n + #{new c=0 nodes ≡ 2}` (no error term).
* `Zk`, `Zk_succ_superKids`: the no-`000` super-atom generation counts, with children
  `f₁₀ = (4y-1)/3` (`y ≡ 1`) and `f₁ = (2y-1)/3`, `f₁₀₀ = (8y-1)/3 = 4 f₁ + 1` (`y ≡ 2`).
* `Zk_modEq`: `Z_k(y)` depends only on `y mod 3^k`.
* `sum_Zk`: `E[Z_k] = 1` exactly for every `k` (criticality).
* `sum_sq_Zk_succ`, `var_rec`: `V_{k+1} - V_k = (2/3) R_k` where `R_k = E[Z_k(U) Z_k(4U+1)]`.
* `RS_succ`: `R_{k+1} = (C_k(2,1) + C_k(8,5))/3`.
* `RS_table`, `V_table`, `extinction_table`: the exact rationals
  `R = 1, 2/3, 5/9, 14/27, 34/81, 95/243, 274/729, 812/2187`,
  `V_2..V_7 = 10/9, 40/27, 148/81, 512/243, 1726/729, 5726/2187`,
  `P(Z_k = 0) = 1/3, 4/9, 14/27, 47/81, 152/243`.

Connection to Collatz: these are exact identities for Collatz predecessor trees restricted to
runs of at most `Z` consecutive halvings. The `Z = 2` restriction is the critical case
(Galton–Watson mean exactly `1`), and the covariance recursion quantifies the exact 3-adic
anti-correlation between the two children `f₁, f₁₀₀ = 4f₁ + 1` that makes these trees more
persistent than an independent branching model.
-/

namespace CollatzConjecture.No000SuperAtoms

open Finset

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-! ## The backward tree -/

/-- Children of a node `(y, c)` in the no-`0^(Z+1)` backward tree. -/
def child (Z : ℕ) (p : ℕ × ℕ) : Multiset (ℕ × ℕ) :=
  (if p.2 < Z then {(2 * p.1, p.2 + 1)} else 0) +
    (if p.1 % 3 = 2 then {((2 * p.1 - 1) / 3, 0)} else 0)

/-- Depth-`n` generation of the no-`0^(Z+1)` backward tree rooted at `(y, 0)`. -/
def gen (Z y : ℕ) : ℕ → Multiset (ℕ × ℕ)
  | 0 => {(y, 0)}
  | n + 1 => (gen Z y n).bind (child Z)

theorem gen_succ (Z y n : ℕ) : gen Z y (n + 1) = (gen Z y n).bind (child Z) := rfl

/-- Children really are `T`-preimages: even children are doubles, odd children are odd. -/
theorem T_child {Z : ℕ} {p q : ℕ × ℕ} (h : q ∈ child Z p) :
    T q.1 = p.1 ∧ (q.2 = 0 ↔ q.1 % 2 = 1) := by
  unfold child at h
  rw [Multiset.mem_add] at h
  rcases h with h | h
  · split_ifs at h with h1
    · rw [Multiset.mem_singleton] at h; subst h
      refine ⟨?_, ?_⟩
      · unfold T; rw [ite_eq_left (by omega)]; omega
      · simp
    · simp at h
  · split_ifs at h with h1
    · rw [Multiset.mem_singleton] at h; subst h
      refine ⟨?_, ?_⟩
      · unfold T; rw [ite_eq_right (by omega)]; omega
      · simp; omega
    · simp at h

theorem countP_single {α : Type*} (q : α → Prop) [DecidablePred q] (a : α) :
    Multiset.countP q {a} = if q a then 1 else 0 := by
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]

theorem countP_bind' {α β : Type*} (q : β → Prop) [DecidablePred q] (s : Multiset α)
    (f : α → Multiset β) : (s.bind f).countP q = (s.map fun a => (f a).countP q).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind, Multiset.countP_add, ih, Multiset.map_cons,
      Multiset.sum_cons]

theorem gen_le (Z y : ℕ) : ∀ n, ∀ p ∈ gen Z y n, p.2 ≤ Z := by
  intro n
  induction n with
  | zero => intro p hp; simp [gen] at hp; simp [hp]
  | succ n ih =>
    intro p hp
    rw [gen_succ, Multiset.mem_bind] at hp
    obtain ⟨a, -, ha⟩ := hp
    unfold child at ha
    rw [Multiset.mem_add] at ha
    rcases ha with h | h
    · split_ifs at h with h1
      · rw [Multiset.mem_singleton] at h; subst h; simp; omega
      · simp at h
    · split_ifs at h with h1
      · rw [Multiset.mem_singleton] at h; subst h; simp
      · simp at h

/-- Number of depth-`n` nodes with run counter `j`. -/
def cnt (Z y n j : ℕ) : ℕ := (gen Z y n).countP (fun p => p.2 = j)

theorem countP_child_succ {Z j : ℕ} (hj : j < Z) (a : ℕ × ℕ) :
    (child Z a).countP (fun p => p.2 = j + 1) = if a.2 = j then 1 else 0 := by
  obtain ⟨y, c⟩ := a
  unfold child
  rw [Multiset.countP_add]
  have e2 : Multiset.countP (fun p : ℕ × ℕ => p.2 = j + 1)
      (if y % 3 = 2 then {((2 * y - 1) / 3, 0)} else 0) = 0 := by
    split_ifs <;> simp [countP_single]
  have e1 : Multiset.countP (fun p : ℕ × ℕ => p.2 = j + 1)
      (if c < Z then {(2 * y, c + 1)} else 0) = if c = j then 1 else 0 := by
    split_ifs with h1 h3 h3 <;> simp [countP_single] <;> omega
  rw [e1, e2]; simp

theorem countP_eq_sum_ite {α : Type*} (q : α → Prop) [DecidablePred q] (s : Multiset α) :
    s.countP q = (s.map fun a => if q a then 1 else 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons, ih]; ring

theorem cnt_succ {Z y j : ℕ} (hj : j < Z) (n : ℕ) : cnt Z y (n + 1) (j + 1) = cnt Z y n j := by
  unfold cnt
  rw [gen_succ, countP_bind', countP_eq_sum_ite (fun p : ℕ × ℕ => p.2 = j)]
  congr 1
  exact Multiset.map_congr rfl (fun a _ => countP_child_succ hj a)

theorem cnt_zero_succ (Z y j : ℕ) : cnt Z y 0 (j + 1) = 0 := by
  simp [cnt, gen, countP_single]

theorem card_eq_sum_cnt_aux (Z : ℕ) :
    ∀ s : Multiset (ℕ × ℕ), (∀ p ∈ s, p.2 ≤ Z) →
      Multiset.card s = ∑ j ∈ range (Z + 1), s.countP (fun p => p.2 = j) := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro h
    rw [Multiset.card_cons, ih (fun p hp => h p (Multiset.mem_cons_of_mem hp))]
    simp only [Multiset.countP_cons, sum_add_distrib]
    rw [sum_ite_eq]
    rw [ite_eq_left (by have := h a (Multiset.mem_cons_self a s); simp; omega)]

theorem card_gen (Z y n : ℕ) :
    Multiset.card (gen Z y n) = ∑ j ∈ range (Z + 1), cnt Z y n j :=
  card_eq_sum_cnt_aux Z _ (gen_le Z y n)

theorem sum_cnt_shift {Z y N : ℕ} (hN : gen Z y N = 0) {j : ℕ} (hj : j < Z) :
    ∑ n ∈ range N, cnt Z y n (j + 1) = ∑ n ∈ range N, cnt Z y n j := by
  rcases N with _ | M
  · simp
  · rw [sum_range_succ', sum_range_succ, cnt_zero_succ]
    have hM : cnt Z y M j = 0 := by
      rw [← cnt_succ hj]; simp [cnt, hN]
    rw [hM]
    simp only [cnt_succ hj, add_zero]

/-- **Super-atom size law.** If the no-`0^(Z+1)` backward tree of `y` dies out by depth `N`, its
size is exactly `Z + 1` times its number of run-starting (`c = 0`) nodes. -/
theorem tree_size_eq {Z y N : ℕ} (hN : gen Z y N = 0) :
    ∑ n ∈ range N, Multiset.card (gen Z y n) = (Z + 1) * ∑ n ∈ range N, cnt Z y n 0 := by
  simp only [card_gen]
  rw [sum_comm]
  have key : ∀ j, j ≤ Z → ∑ n ∈ range N, cnt Z y n j = ∑ n ∈ range N, cnt Z y n 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [sum_cnt_shift hN (by omega), ih (by omega)]
  rw [sum_congr rfl (fun j hj => key j (by simp at hj; omega))]
  simp

theorem tree_size_dvd {Z y N : ℕ} (hN : gen Z y N = 0) :
    (Z + 1) ∣ ∑ n ∈ range N, Multiset.card (gen Z y n) := by
  rw [tree_size_eq hN]; exact dvd_mul_right _ _

/-- The tree of `3` dies (it is `{3, 6, 12}` for `Z = 2`). -/
example : gen 2 3 3 = 0 ∧ ∑ n ∈ range 3, Multiset.card (gen 2 3 n) = 3 := by decide

/-! ## The exact no-`000` conservation law -/

/-- The integer right Perron eigenvector of the no-`000` counting operator. -/
def w (r c : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 then (if c < 2 then 1 else 0) else (if c = 0 then 2 else 1)

def wt (p : ℕ × ℕ) : ℕ := w (p.1 % 3) p.2

def Psi (y n : ℕ) : ℕ := ((gen 2 y n).map wt).sum

/-- Number of depth-`n` run-starting (odd) nodes with residue `r mod 3`. -/
def odd (y n r : ℕ) : ℕ := (gen 2 y n).countP (fun p => p.2 = 0 ∧ p.1 % 3 = r)

theorem node_step (p : ℕ × ℕ) (hp : p.2 ≤ 2) :
    ((child 2 p).map wt).sum + (child 2 p).countP (fun q => q.2 = 0 ∧ q.1 % 3 = 0) =
      wt p + (child 2 p).countP (fun q => q.2 = 0 ∧ q.1 % 3 = 2) := by
  obtain ⟨y, c⟩ := p
  simp only at hp
  unfold child wt w
  have hx : ((2 * y - 1) / 3) % 3 = 0 ∨ ((2 * y - 1) / 3) % 3 = 1 ∨ ((2 * y - 1) / 3) % 3 = 2 := by
    omega
  have h2 : (2 * y) % 3 = 2 * (y % 3) % 3 := by omega
  rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with h | h | h <;>
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
  rcases hx with hx | hx | hx <;>
  simp [h, h2, hx, countP_single]

/-- **Exact conservation law** (`Ψ_{n+1} - Ψ_n = #odd≡2 - #odd≡0`, with no error term). -/
theorem Psi_step (y n : ℕ) : Psi y (n + 1) + odd y (n + 1) 0 = Psi y n + odd y (n + 1) 2 := by
  unfold Psi odd
  rw [gen_succ, Multiset.map_bind, Multiset.sum_bind, countP_bind', countP_bind',
    ← Multiset.sum_map_add, ← Multiset.sum_map_add]
  congr 1
  exact Multiset.map_congr rfl (fun p hp => node_step p (gen_le 2 y n p hp))

theorem Psi_telescope (y n : ℕ) :
    Psi y n + ∑ j ∈ range n, odd y (j + 1) 0 = w (y % 3) 0 + ∑ j ∈ range n, odd y (j + 1) 2 := by
  induction n with
  | zero => simp [Psi, gen, wt]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := Psi_step y n
    omega

/-- Corollary: the cumulative number of odd nodes `≡ 0` never exceeds the initial weight plus the
cumulative number of odd nodes `≡ 2`. -/
theorem odd_zero_le (y n : ℕ) :
    ∑ j ∈ range n, odd y (j + 1) 0 ≤ w (y % 3) 0 + ∑ j ∈ range n, odd y (j + 1) 2 := by
  have := Psi_telescope y n; omega

/-! ## Super-atom generations of the critical no-`000` process -/

/-- `Zk k y`: number of super-atoms in super-generation `k` below the super-atom `{y, 2y, 4y}`. -/
def Zk : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, y => if y % 3 = 0 then 0 else if y % 3 = 1 then Zk k ((4 * y - 1) / 3)
      else Zk k ((2 * y - 1) / 3) + Zk k ((8 * y - 1) / 3)

/-- The super-atom children of `y`: the odd children of `y`, `2y`, `4y`. -/
def superKids (y : ℕ) : Multiset ℕ :=
  (if y % 3 = 2 then {(2 * y - 1) / 3} else 0) +
    (if (2 * y) % 3 = 2 then {(2 * (2 * y) - 1) / 3} else 0) +
      (if (4 * y) % 3 = 2 then {(2 * (4 * y) - 1) / 3} else 0)

theorem Zk_succ_superKids (k y : ℕ) : Zk (k + 1) y = ((superKids y).map (Zk k)).sum := by
  unfold superKids
  rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with h | h | h
  · rw [Zk, ite_eq_left h]
    simp [h, show ¬ (2 * y) % 3 = 2 by omega, show ¬ (4 * y) % 3 = 2 by omega]
  · rw [Zk, ite_eq_right (by omega), ite_eq_left h]
    simp [show ¬ y % 3 = 2 by omega, show (2 * y) % 3 = 2 by omega,
      show ¬ (4 * y) % 3 = 2 by omega, show 2 * (2 * y) = 4 * y by ring]
  · rw [Zk, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [h, show ¬ (2 * y) % 3 = 2 by omega, show (4 * y) % 3 = 2 by omega,
      show 2 * (4 * y) = 8 * y by ring]

/-- `f₁₀₀ = 4 f₁ + 1` on `y ≡ 2 (mod 3)`, and `f₁₀₀(y) - f₁(y) = 2y`. -/
theorem f100_eq {y : ℕ} (h : y % 3 = 2) :
    (8 * y - 1) / 3 = 4 * ((2 * y - 1) / 3) + 1 ∧ (8 * y - 1) / 3 = (2 * y - 1) / 3 + 2 * y := by
  omega

theorem Zk_three_mul (k t : ℕ) : Zk (k + 1) (3 * t) = 0 := by
  rw [Zk, ite_eq_left (by omega)]

theorem Zk_three_mul_add_one (k t : ℕ) : Zk (k + 1) (3 * t + 1) = Zk k (4 * t + 1) := by
  rw [Zk, ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega

theorem Zk_three_mul_add_two (k t : ℕ) :
    Zk (k + 1) (3 * t + 2) = Zk k (2 * t + 1) + Zk k (8 * t + 5) := by
  rw [Zk, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2 <;> omega

theorem div_three_modEq {k y y' : ℕ} (h : y ≡ y' [MOD 3 ^ (k + 1)]) : y / 3 ≡ y' / 3 [MOD 3 ^ k] := by
  unfold Nat.ModEq at *
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ', h]

/-- `Z_k(y)` depends only on `y mod 3^k`. -/
theorem Zk_modEq (k : ℕ) : ∀ {y y' : ℕ}, y ≡ y' [MOD 3 ^ k] → Zk k y = Zk k y' := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro y y' h
    have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
    have hd := div_three_modEq h
    have ey : y = 3 * (y / 3) + y % 3 := (Nat.div_add_mod y 3).symm
    have ey' : y' = 3 * (y' / 3) + y' % 3 := (Nat.div_add_mod y' 3).symm
    rw [ey, ey', ← h3]
    rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with r | r | r <;> rw [r]
    · simp only [add_zero, Zk_three_mul]
    · rw [Zk_three_mul_add_one, Zk_three_mul_add_one]
      exact ih ((hd.mul_left 4).add_right 1)
    · rw [Zk_three_mul_add_two, Zk_three_mul_add_two]
      rw [ih ((hd.mul_left 2).add_right 1), ih ((hd.mul_left 8).add_right 5)]

/-! ### Summation tools -/

theorem sum_range_three_mul (N : ℕ) (F : ℕ → ℕ) :
    ∑ y ∈ range (3 * N), F y = ∑ t ∈ range N, (F (3 * t) + F (3 * t + 1) + F (3 * t + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring

/-- Summing a `N`-periodic function along an invertible affine map permutes the residues. -/
theorem sum_affine (N a b : ℕ) (ha : Nat.gcd N a = 1) (f : ℕ → ℕ)
    (hf : ∀ {y y'}, y ≡ y' [MOD N] → f y = f y') :
    ∑ t ∈ range N, f (a * t + b) = ∑ t ∈ range N, f t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set φ : ℕ → ℕ := fun t => (a * t + b) % N
  have inj : Set.InjOn φ (range N) := by
    intro t ht t' ht' he
    have h1 : a * t ≡ a * t' [MOD N] := Nat.ModEq.add_right_cancel' b he
    have h2 : t ≡ t' [MOD N] := Nat.ModEq.cancel_left_of_coprime ha h1
    simp only [coe_range, Set.mem_Iio] at ht ht'
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h2
  have himg : (range N).image φ = range N := by
    apply eq_of_subset_of_card_le
    · intro s hs
      simp only [mem_image, mem_range] at hs ⊢
      obtain ⟨t, -, rfl⟩ := hs
      exact Nat.mod_lt _ hN
    · rw [card_image_of_injOn inj]
  calc ∑ t ∈ range N, f (a * t + b) = ∑ t ∈ range N, f (φ t) :=
        sum_congr rfl (fun t _ => hf (Nat.mod_modEq _ _).symm)
    _ = ∑ s ∈ (range N).image φ, f s := (sum_image inj).symm
    _ = ∑ t ∈ range N, f t := by rw [himg]

theorem gcd_pow (k a : ℕ) (ha : Nat.Coprime 3 a) : Nat.gcd (3 ^ k) a = 1 :=
  Nat.Coprime.pow_left k ha

/-! ### Exact moments -/

/-- **Criticality**: `Σ_{y < 3^k} Z_k(y) = 3^k`, i.e. `E[Z_k] = 1` under 3-adic Haar measure. -/
theorem sum_Zk (k : ℕ) : ∑ y ∈ range (3 ^ k), Zk k y = 3 ^ k := by
  induction k with
  | zero => simp [Zk]
  | succ k ih =>
    have hp : ∀ {y y'}, y ≡ y' [MOD 3 ^ k] → Zk k y = Zk k y' := Zk_modEq k
    rw [pow_succ', sum_range_three_mul]
    simp only [Zk_three_mul, Zk_three_mul_add_one, Zk_three_mul_add_two, zero_add,
      sum_add_distrib]
    rw [sum_affine _ 4 1 (gcd_pow k 4 (by norm_num)) _ hp,
      sum_affine _ 2 1 (gcd_pow k 2 (by norm_num)) _ hp,
      sum_affine _ 8 5 (gcd_pow k 8 (by norm_num)) _ hp, ih]
    ring

/-- The pair-correlation sum `3^k R_k = Σ_{u < 3^k} Z_k(u) Z_k(4u+1)`. -/
def RS (k : ℕ) : ℕ := ∑ u ∈ range (3 ^ k), Zk k u * Zk k (4 * u + 1)

/-- The second-moment sum `Σ_{u < 3^k} Z_k(u)²`. -/
def S2 (k : ℕ) : ℕ := ∑ u ∈ range (3 ^ k), Zk k u ^ 2

/-- **Second-moment recursion**: `S2_{k+1} = 3 S2_k + 2 RS_k`. -/
theorem sum_sq_Zk_succ (k : ℕ) : S2 (k + 1) = 3 * S2 k + 2 * RS k := by
  have hp : ∀ {y y'}, y ≡ y' [MOD 3 ^ k] → Zk k y ^ 2 = Zk k y' ^ 2 :=
    fun h => by rw [Zk_modEq k h]
  unfold S2 RS
  rw [pow_succ', sum_range_three_mul]
  simp only [Zk_three_mul, Zk_three_mul_add_one, Zk_three_mul_add_two]
  have e : ∀ t, (0 : ℕ) ^ 2 + Zk k (4 * t + 1) ^ 2 + (Zk k (2 * t + 1) + Zk k (8 * t + 5)) ^ 2 =
      Zk k (4 * t + 1) ^ 2 + Zk k (2 * t + 1) ^ 2 + Zk k (4 * (2 * t + 1) + 1) ^ 2 +
        2 * (Zk k (2 * t + 1) * Zk k (4 * (2 * t + 1) + 1)) := by
    intro t; rw [show 4 * (2 * t + 1) + 1 = 8 * t + 5 by ring]; ring
  simp only [e, sum_add_distrib, ← mul_sum]
  have hp' : ∀ {y y'}, y ≡ y' [MOD 3 ^ k] → Zk k (4 * y + 1) ^ 2 = Zk k (4 * y' + 1) ^ 2 :=
    fun h => hp ((h.mul_left 4).add_right 1)
  have a1 : ∑ t ∈ range (3 ^ k), Zk k (4 * t + 1) ^ 2 = ∑ t ∈ range (3 ^ k), Zk k t ^ 2 :=
    sum_affine _ 4 1 (gcd_pow k 4 (by norm_num)) (fun u => Zk k u ^ 2) hp
  have a2 : ∑ t ∈ range (3 ^ k), Zk k (2 * t + 1) ^ 2 = ∑ t ∈ range (3 ^ k), Zk k t ^ 2 :=
    sum_affine _ 2 1 (gcd_pow k 2 (by norm_num)) (fun u => Zk k u ^ 2) hp
  have a3 : ∑ t ∈ range (3 ^ k), Zk k (4 * (2 * t + 1) + 1) ^ 2 =
      ∑ t ∈ range (3 ^ k), Zk k t ^ 2 :=
    (sum_affine _ 2 1 (gcd_pow k 2 (by norm_num)) (fun u => Zk k (4 * u + 1) ^ 2) hp').trans a1
  have a4 : ∑ t ∈ range (3 ^ k), Zk k (2 * t + 1) * Zk k (4 * (2 * t + 1) + 1) =
      ∑ t ∈ range (3 ^ k), Zk k t * Zk k (4 * t + 1) :=
    sum_affine _ 2 1 (gcd_pow k 2 (by norm_num)) (fun u => Zk k u * Zk k (4 * u + 1))
      (fun h => by rw [Zk_modEq k h, Zk_modEq k ((h.mul_left 4).add_right 1)])
  rw [a1, a2, a3, a4]
  ring

/-- **Pair-correlation recursion**: `RS_{k+1} = Σ_{u < 3^k} Z_k(u) (Z_k(2u+1) + Z_k(8u+5))`,
i.e. `R_{k+1} = (C_k(2,1) + C_k(8,5))/3`. -/
theorem RS_succ (k : ℕ) :
    RS (k + 1) = ∑ u ∈ range (3 ^ k), Zk k u * (Zk k (2 * u + 1) + Zk k (8 * u + 5)) := by
  unfold RS
  rw [pow_succ', sum_range_three_mul]
  have e : ∀ t, Zk (k + 1) (3 * t) * Zk (k + 1) (4 * (3 * t) + 1) +
      Zk (k + 1) (3 * t + 1) * Zk (k + 1) (4 * (3 * t + 1) + 1) +
      Zk (k + 1) (3 * t + 2) * Zk (k + 1) (4 * (3 * t + 2) + 1) =
      Zk k (4 * t + 1) * (Zk k (2 * (4 * t + 1) + 1) + Zk k (8 * (4 * t + 1) + 5)) := by
    intro t
    rw [show 4 * (3 * t + 1) + 1 = 3 * (4 * t + 1) + 2 by ring,
      show 4 * (3 * t + 2) + 1 = 3 * (4 * t + 3) by ring,
      Zk_three_mul, Zk_three_mul, Zk_three_mul_add_one, Zk_three_mul_add_two]
    ring
  simp only [e]
  exact sum_affine _ 4 1 (gcd_pow k 4 (by norm_num))
    (fun u => Zk k u * (Zk k (2 * u + 1) + Zk k (8 * u + 5)))
    (fun h => by
      rw [Zk_modEq k h, Zk_modEq k ((h.mul_left 2).add_right 1),
        Zk_modEq k ((h.mul_left 8).add_right 5)])

/-- Haar variance `V_k = E[Z_k²] - E[Z_k]² = S2_k/3^k - 1`. -/
noncomputable def V (k : ℕ) : ℚ := (S2 k : ℚ) / 3 ^ k - 1

/-- Haar pair correlation `R_k = E[Z_k(U) Z_k(4U+1)]`. -/
noncomputable def R (k : ℕ) : ℚ := (RS k : ℚ) / 3 ^ k

/-- **Variance recursion** `V_{k+1} - V_k = (2/3) R_k` (valid for every `k ≥ 0`). -/
theorem var_rec (k : ℕ) : V (k + 1) - V k = 2 / 3 * R k := by
  unfold V R
  rw [sum_sq_Zk_succ]
  push_cast
  field_simp
  ring

theorem mean_eq_one (k : ℕ) : (∑ y ∈ range (3 ^ k), (Zk k y : ℚ)) / 3 ^ k = 1 := by
  rw [← Nat.cast_sum, sum_Zk]; push_cast; field_simp

/-! ### Exact tables -/

theorem RS_values : RS 0 = 1 ∧ RS 1 = 2 ∧ RS 2 = 5 ∧ RS 3 = 14 ∧ RS 4 = 34 ∧ RS 5 = 95 ∧
    RS 6 = 274 ∧ RS 7 = 812 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem RS_table : R 1 = 2 / 3 ∧ R 2 = 5 / 9 ∧ R 3 = 14 / 27 ∧ R 4 = 34 / 81 ∧
    R 5 = 95 / 243 ∧ R 6 = 274 / 729 ∧ R 7 = 812 / 2187 := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := RS_values
  simp only [R, h1, h2, h3, h4, h5, h6, h7]
  norm_num

theorem V_one : V 1 = 2 / 3 := by
  have : S2 1 = 5 := by decide +kernel
  simp only [V, this]; norm_num

theorem V_table : V 2 = 10 / 9 ∧ V 3 = 40 / 27 ∧ V 4 = 148 / 81 ∧ V 5 = 512 / 243 ∧
    V 6 = 1726 / 729 ∧ V 7 = 5726 / 2187 ∧ V 8 = 18802 / 6561 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := RS_table
  have v2 : V 2 = 10 / 9 := by have := (var_rec 1 : V 2 - V 1 = _); rw [V_one, h1] at this; linarith
  have v3 : V 3 = 40 / 27 := by have := (var_rec 2 : V 3 - V 2 = _); rw [v2, h2] at this; linarith
  have v4 : V 4 = 148 / 81 := by have := (var_rec 3 : V 4 - V 3 = _); rw [v3, h3] at this; linarith
  have v5 : V 5 = 512 / 243 := by have := (var_rec 4 : V 5 - V 4 = _); rw [v4, h4] at this; linarith
  have v6 : V 6 = 1726 / 729 := by have := (var_rec 5 : V 6 - V 5 = _); rw [v5, h5] at this; linarith
  have v7 : V 7 = 5726 / 2187 := by have := (var_rec 6 : V 7 - V 6 = _); rw [v6, h6] at this; linarith
  have v8 : V 8 = 18802 / 6561 := by have := (var_rec 7 : V 8 - V 7 = _); rw [v7, h7] at this; linarith
  exact ⟨v2, v3, v4, v5, v6, v7, v8⟩

/-- The exact break from the naive guess `R_k = 1/3 + 3^{-k}` at `k = 4`, through
`C_3(2,1) = 26/27` and `C_3(8,5) = 8/27`. -/
theorem C3_values : ∑ u ∈ range 27, Zk 3 u * Zk 3 (2 * u + 1) = 26 ∧
    ∑ u ∈ range 27, Zk 3 u * Zk 3 (8 * u + 5) = 8 := by
  constructor <;> decide +kernel

/-- Exact extinction counts `#{y < 3^k : Z_k(y) = 0} = 3^k · P(Z_k = 0)`. -/
theorem extinction_table :
    ((range 3).filter (fun y => Zk 1 y = 0)).card = 1 ∧
    ((range 9).filter (fun y => Zk 2 y = 0)).card = 4 ∧
    ((range 27).filter (fun y => Zk 3 y = 0)).card = 14 ∧
    ((range 81).filter (fun y => Zk 4 y = 0)).card = 47 ∧
    ((range 243).filter (fun y => Zk 5 y = 0)).card = 152 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end CollatzConjecture.No000SuperAtoms
