import Mathlib

/-!
# Root-form injectivity and abstract tiling equivalence

Abstract core of n-93696afb18 §§1–2. A root form `A + 3^K t` evolves
along the bits of a cylinder `r mod 2^d` by the shortcut step
(`A₁ = A + b·3^K`; even: `(A₁/2, K)`, odd: `((3A₁+1)/2, K+1)`).
We prove the affine formula, the `c`-bound, injectivity of
`r ↦ (A_d, K_d)` when `2^d ≤ 2·3^K0` (in particular `d ≤ 39` for
`K0 = 24`), and the abstract tiling equivalence under explicit
hypotheses.
-/

namespace RootFormInjectivity

/-- State `(A, K, o, c)` after `d` steps along bits of `r`,
starting from root `(a, K0)`. -/
def form : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, a, K0, _ => (a, K0, 0, 0)
  | d + 1, a, K0, r =>
    let (A, K, o, c) := form d a K0 r
    let b := (r / 2 ^ d) % 2
    let A1 := A + b * 3 ^ K
    if Even A1 then (A1 / 2, K, o, c)
    else ((3 * A1 + 1) / 2, K + 1, o + 1, 3 * c + 2 ^ d)

theorem form_zero (a K0 r : ℕ) : form 0 a K0 r = (a, K0, 0, 0) := rfl

/-- Invariants: `K = K0 + o`, affine formula, and `c`-bound
`2c ≤ 2^d (3^o - 1)` stated without subtraction. -/
theorem form_invariants (d a K0 r : ℕ) :
    let (A, K, o, c) := form d a K0 r
    K = K0 + o ∧
    2 ^ d * A = 3 ^ o * a + c + 3 ^ (K0 + o) * (r % 2 ^ d) ∧
    2 * c + 2 ^ d ≤ 2 ^ d * 3 ^ o := by
  induction d with
  | zero => simp [form_zero, Nat.mod_one]
  | succ d ih =>
    generalize hform : form d a K0 r = s at ih ⊢
    obtain ⟨A, K, o, c⟩ := s
    simp only [] at ih
    obtain ⟨hK, hformula, hbound⟩ := ih
    have hb : (r / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hrmod : r % 2 ^ (d + 1) = r % 2 ^ d + ((r / 2 ^ d) % 2) * 2 ^ d := by
      have hpow : (2:ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
      have hlt : r % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
      have hdecomp : r = (r % 2 ^ d + ((r / 2 ^ d) % 2) * 2 ^ d)
          + 2 ^ (d + 1) * (r / 2 ^ d / 2) := by
        have h1 : r = 2 ^ d * (r / 2 ^ d) + r % 2 ^ d := (Nat.div_add_mod r _).symm
        have h2 : r / 2 ^ d = 2 * (r / 2 ^ d / 2) + (r / 2 ^ d) % 2 :=
          (Nat.div_add_mod _ _).symm
        have e1 : 2 ^ d * (r / 2 ^ d)
            = ((r / 2 ^ d) % 2) * 2 ^ d + 2 ^ (d + 1) * (r / 2 ^ d / 2) := by
          rw [hpow]
          have h3 : 2 ^ d * (r / 2 ^ d)
              = 2 ^ d * (2 * (r / 2 ^ d / 2) + (r / 2 ^ d) % 2) := by
            conv_lhs => rw [h2]
          have e2 : 2 ^ d * (2 * (r / 2 ^ d / 2) + (r / 2 ^ d) % 2)
              = ((r / 2 ^ d) % 2) * 2 ^ d + (2 * 2 ^ d) * (r / 2 ^ d / 2) := by ring
          omega
        omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hb2 : ((r / 2 ^ d) % 2) * 2 ^ d ≤ 2 ^ d := by
        calc ((r / 2 ^ d) % 2) * 2 ^ d ≤ 1 * 2 ^ d :=
              Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ d := by ring
      omega
    show (let (A', K', o', c') := form (d + 1) a K0 r
      K' = K0 + o' ∧
      2 ^ (d + 1) * A' = 3 ^ o' * a + c' + 3 ^ (K0 + o') * (r % 2 ^ (d + 1)) ∧
      2 * c' + 2 ^ (d + 1) ≤ 2 ^ (d + 1) * 3 ^ o')
    unfold form
    rw [hform]
    simp only []
    by_cases hev : Even (A + ((r / 2 ^ d) % 2) * 3 ^ K)
    · rw [if_pos hev]
      show K = K0 + o ∧
        2 ^ (d + 1) * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2)
          = 3 ^ o * a + c + 3 ^ (K0 + o) * (r % 2 ^ (d + 1)) ∧
        2 * c + 2 ^ (d + 1) ≤ 2 ^ (d + 1) * 3 ^ o
      refine ⟨hK, ?_, ?_⟩
      · have hA1 : A + ((r / 2 ^ d) % 2) * 3 ^ K
            = 2 * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2) := by
          have h := Nat.div_two_mul_two_of_even hev
          omega
        have hpow : (2:ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        have h3K : (3:ℕ) ^ K = 3 ^ (K0 + o) := by rw [hK]
        have e1 : 2 ^ d * (((r / 2 ^ d) % 2) * 3 ^ K)
            = 3 ^ (K0 + o) * (((r / 2 ^ d) % 2) * 2 ^ d) := by
          rw [h3K]; ring
        have e2 : 2 ^ (d + 1) * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2)
            = 2 ^ d * (A + ((r / 2 ^ d) % 2) * 3 ^ K) := by
          rw [hpow]
          have h := hA1
          have e : (2 * 2 ^ d) * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2)
              = 2 ^ d * (2 * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2)) := by ring
          have e' : 2 ^ d * (A + ((r / 2 ^ d) % 2) * 3 ^ K)
              = 2 ^ d * (2 * ((A + ((r / 2 ^ d) % 2) * 3 ^ K) / 2)) :=
            congrArg (2 ^ d * ·) hA1
          omega
        have e3 : 2 ^ d * (A + ((r / 2 ^ d) % 2) * 3 ^ K)
            = 2 ^ d * A + 2 ^ d * (((r / 2 ^ d) % 2) * 3 ^ K) := by ring
        rw [hrmod]
        have e4 : 3 ^ (K0 + o) * (r % 2 ^ d + ((r / 2 ^ d) % 2) * 2 ^ d)
            = 3 ^ (K0 + o) * (r % 2 ^ d)
              + 3 ^ (K0 + o) * (((r / 2 ^ d) % 2) * 2 ^ d) := by ring
        omega
      · have hpow : (2:ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        have e1 : 2 ^ (d + 1) * 3 ^ o = 2 * (2 ^ d * 3 ^ o) := by
          rw [hpow]; ring
        have e2 : 2 ^ d ≤ 2 ^ d * 3 ^ o := by
          calc 2 ^ d = 2 ^ d * 1 := by ring
          _ ≤ 2 ^ d * 3 ^ o := Nat.mul_le_mul_left _ (Nat.one_le_pow o 3 (by norm_num))
        omega
    · rw [if_neg hev]
      show K + 1 = K0 + (o + 1) ∧
        2 ^ (d + 1) * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)
          = 3 ^ (o + 1) * a + (3 * c + 2 ^ d)
            + 3 ^ (K0 + (o + 1)) * (r % 2 ^ (d + 1)) ∧
        2 * (3 * c + 2 ^ d) + 2 ^ (d + 1) ≤ 2 ^ (d + 1) * 3 ^ (o + 1)
      refine ⟨by omega, ?_, ?_⟩
      · have hA1 : 2 * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)
            = 3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1 := by
          rw [Nat.even_iff] at hev
          omega
        have hpow : (2:ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        have h3K : (3:ℕ) ^ K = 3 ^ (K0 + o) := by rw [hK]
        have e1 : 2 ^ d * (((r / 2 ^ d) % 2) * 3 ^ K)
            = 3 ^ (K0 + o) * (((r / 2 ^ d) % 2) * 2 ^ d) := by
          rw [h3K]; ring
        have e2 : (3:ℕ) ^ (o + 1) = 3 * 3 ^ o := by rw [pow_succ]; ring
        have e3 : (3:ℕ) ^ (K0 + (o + 1)) = 3 * 3 ^ (K0 + o) := by
          rw [show K0 + (o + 1) = (K0 + o) + 1 by ring, pow_succ]; ring
        have e4 : 2 ^ (d + 1) * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)
            = 2 ^ d * (3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) := by
          rw [hpow]
          have e : (2 * 2 ^ d) * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)
              = 2 ^ d * (2 * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)) := by ring
          have e' : 2 ^ d * (3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1)
              = 2 ^ d * (2 * ((3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1) / 2)) :=
            congrArg (2 ^ d * ·) hA1.symm
          omega
        have e6 : 2 ^ d * (3 * (A + ((r / 2 ^ d) % 2) * 3 ^ K) + 1)
            = 3 * (2 ^ d * A) + 3 * (2 ^ d * (((r / 2 ^ d) % 2) * 3 ^ K)) + 2 ^ d := by
          ring
        have e7 : (3:ℕ) ^ (o + 1) * a = 3 * (3 ^ o * a) := by
          rw [e2]; ring
        rw [hrmod]
        have e5 : 3 ^ (K0 + (o + 1)) * (r % 2 ^ d + ((r / 2 ^ d) % 2) * 2 ^ d)
            = 3 * (3 ^ (K0 + o) * (r % 2 ^ d))
              + 3 * (3 ^ (K0 + o) * (((r / 2 ^ d) % 2) * 2 ^ d)) := by
          rw [e3]; ring
        omega
      · have hpow : (2:ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
        have e1 : 2 ^ (d + 1) * 3 ^ (o + 1) = 6 * (2 ^ d * 3 ^ o) := by
          rw [hpow, pow_succ]; ring
        have e2 : 2 ^ d ≤ 2 ^ d * 3 ^ o := by
          calc 2 ^ d = 2 ^ d * 1 := by ring
          _ ≤ 2 ^ d * 3 ^ o := Nat.mul_le_mul_left _ (Nat.one_le_pow o 3 (by norm_num))
        omega

/-- Injectivity: if `2^d ≤ 2·3^K0` (e.g. `d ≤ 39`, `K0 = 24`),
distinct cylinders give distinct `(A, K)`. -/
theorem form_injective {d a K0 : ℕ} (hd : 2 ^ d ≤ 2 * 3 ^ K0)
    {r r' : ℕ} (hr : r < 2 ^ d) (hr' : r' < 2 ^ d)
    (h : (form d a K0 r).1 = (form d a K0 r').1 ∧
         (form d a K0 r).2.1 = (form d a K0 r').2.1) :
    r = r' := by
  have hinv := form_invariants d a K0 r
  have hinv' := form_invariants d a K0 r'
  generalize hform : form d a K0 r = s at hinv h
  generalize hform' : form d a K0 r' = s' at hinv' h
  obtain ⟨A, K, o, c⟩ := s
  obtain ⟨A', K', o', c'⟩ := s'
  simp only [] at hinv hinv' h
  obtain ⟨hK, hformula, hbound⟩ := hinv
  obtain ⟨hK', hformula', hbound'⟩ := hinv'
  obtain ⟨hA, hKeq⟩ := h
  have ho : o = o' := by omega
  subst ho
  have hM : 0 < 3 ^ (K0 + o) := by positivity
  have h2d : 0 < 2 ^ d := by positivity
  have hc_lt : c < 3 ^ (K0 + o) := by
    have e1 : (3:ℕ) ^ (K0 + o) = 3 ^ K0 * 3 ^ o := by rw [pow_add]
    have e2 : 2 ^ d * 3 ^ o ≤ 2 * (3 ^ K0 * 3 ^ o) := by
      calc 2 ^ d * 3 ^ o ≤ (2 * 3 ^ K0) * 3 ^ o :=
            Nat.mul_le_mul_right _ hd
      _ = 2 * (3 ^ K0 * 3 ^ o) := by ring
    omega
  have hc'_lt : c' < 3 ^ (K0 + o) := by
    have e1 : (3:ℕ) ^ (K0 + o) = 3 ^ K0 * 3 ^ o := by rw [pow_add]
    have e2 : 2 ^ d * 3 ^ o ≤ 2 * (3 ^ K0 * 3 ^ o) := by
      calc 2 ^ d * 3 ^ o ≤ (2 * 3 ^ K0) * 3 ^ o :=
            Nat.mul_le_mul_right _ hd
      _ = 2 * (3 ^ K0 * 3 ^ o) := by ring
    omega
  have heq : c + 3 ^ (K0 + o) * r = c' + 3 ^ (K0 + o) * r' := by
    have hrmod : r % 2 ^ d = r := Nat.mod_eq_of_lt hr
    have hrmod' : r' % 2 ^ d = r' := Nat.mod_eq_of_lt hr'
    rw [hrmod] at hformula
    rw [hrmod'] at hformula'
    have eA : 2 ^ d * A = 2 ^ d * A' := by rw [hA]
    omega
  have hc_eq : c = c' := by
    have h1 : (c + 3 ^ (K0 + o) * r) % 3 ^ (K0 + o) = c := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc_lt
    have h2 : (c' + 3 ^ (K0 + o) * r') % 3 ^ (K0 + o) = c' := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc'_lt
    have hcong := congrArg (· % 3 ^ (K0 + o)) heq
    omega
  have : 3 ^ (K0 + o) * r = 3 ^ (K0 + o) * r' := by omega
  exact Nat.mul_left_cancel hM this

/-- Depth-39 instance for `K0 = 24`: `2^39 ≤ 2·3^24`. -/
theorem depth39_bound : 2 ^ 39 ≤ 2 * 3 ^ 24 := by norm_num

/-- Abstract tiling equivalence: under the explicit hypothesis
`T ⊆ N`, "every point of `N` is covered by (equal to) a tabulated
point" iff `N = T`. The geometric content (open cylinders,
heredity, compactness, isolation) enters through the covering
hypothesis, which must be supplied by the pool analysis. -/
theorem tiling_iff {α : Type*} {N T : Set α} (hTN : T ⊆ N) :
    (∀ x ∈ N, ∃ t ∈ T, x = t) ↔ N = T := by
  constructor
  · intro hcover
    apply Set.Subset.antisymm _ hTN
    intro x hx
    obtain ⟨t, ht, rfl⟩ := hcover x hx
    exact ht
  · intro hNT x hx
    exact ⟨x, hNT ▸ hx, rfl⟩

end RootFormInjectivity
