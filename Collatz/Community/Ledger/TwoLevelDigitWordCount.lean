import Mathlib

/-!
# The two-level digit language has exactly `7^g 3^(n-2g)` words

Companion to `TwoLevelDigitLanguage` (Lemma 1 of n-d1d914da98); positional form of @svenullrich's `TwoLevelDigitCount.lists_card`.  Letters `0,1,2 : Fin 3`
stand for digits `-1,0,1`.  A word of length `n` is valid when no gap-1 date `i`
(`G i`, `i+1<n`) carries one of the two forbidden pairs `(1,-1)`, `(-1,1)`.  With isolated
gap-1 dates the number of valid words `N` satisfies `N * 9^g = 7^g * 3^n`, where `g` is the
number of gap-1 dates with a successor inside the word; i.e. `N = 7^g 3^(n-2g)`.  This is the
count that `TwoLevelNoCycleLam` uses as an upper bound, so that bound is attained.
-/

namespace CollatzConjecture.TwoLevelDigitWordCount

open Classical

/-- The forbidden pairs `(1,-1)` and `(-1,1)` in the `Fin 3` encoding. -/
def Bad (a b : Fin 3) : Prop := (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2)

instance (a b : Fin 3) : Decidable (Bad a b) := by unfold Bad; infer_instance

/-- Validity of a digit word of length `n` on the template with gap-1 dates `G`. -/
def Ok (G : ℕ → Prop) (n : ℕ) (c : Fin n → Fin 3) : Prop :=
  ∀ i : ℕ, ∀ h : i + 1 < n, G i → ¬ Bad (c ⟨i, by omega⟩) (c ⟨i + 1, h⟩)

/-- Number of gap-1 dates with a successor inside a word of length `n`. -/
noncomputable def gaps (G : ℕ → Prop) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n - 1), if G i then 1 else 0

lemma gaps_zero (G : ℕ → Prop) : gaps G 0 = 0 := by simp [gaps]

lemma gaps_one (G : ℕ → Prop) : gaps G 1 = 0 := by simp [gaps]

lemma gaps_succ_succ (G : ℕ → Prop) (n : ℕ) :
    gaps G (n + 2) = gaps (fun i => G (i + 1)) (n + 1) + if G 0 then 1 else 0 := by
  simp only [gaps]
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, Finset.sum_range_succ']

lemma card_good_pairs : Nat.card {p : Fin 3 × Fin 3 // ¬ Bad p.1 p.2} = 7 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Peel one free letter off the front. -/
def peel1 (G : ℕ → Prop) (n : ℕ) (hG : ¬ G 0) :
    {c : Fin (n + 1) → Fin 3 // Ok G (n + 1) c} ≃
      Fin 3 × {c : Fin n → Fin 3 // Ok (fun i => G (i + 1)) n c} where
  toFun c := ⟨c.1 0, ⟨Fin.tail c.1, fun i h g => by
    have := c.2 (i + 1) (by omega) g
    simpa [Fin.tail] using this⟩⟩
  invFun p := ⟨Fin.cons p.1 p.2.1, by
    intro i h g
    cases i with
    | zero => exact absurd g hG
    | succ j =>
      have := p.2.2 j (by omega) g
      show ¬ Bad ((Fin.cons p.1 p.2.1 : Fin (n + 1) → Fin 3) (Fin.succ (⟨j, by omega⟩ : Fin n)))
        ((Fin.cons p.1 p.2.1 : Fin (n + 1) → Fin 3) (Fin.succ (⟨j + 1, by omega⟩ : Fin n)))
      simpa only [Fin.cons_succ] using this⟩
  left_inv c := by ext1; simp
  right_inv p := by rcases p with ⟨a, c, hc⟩; simp

/-- Peel a gap-1 pair off the front (isolation: position 1 is not a gap-1 date). -/
def peel2 (G : ℕ → Prop) (n : ℕ) (hG : G 0) (hG1 : ¬ G 1) :
    {c : Fin (n + 2) → Fin 3 // Ok G (n + 2) c} ≃
      {p : Fin 3 × Fin 3 // ¬ Bad p.1 p.2} ×
        {c : Fin n → Fin 3 // Ok (fun i => G (i + 2)) n c} where
  toFun c := ⟨⟨(c.1 0, c.1 1), by simpa using c.2 0 (by omega) hG⟩,
    ⟨Fin.tail (Fin.tail c.1), fun i h g => by
      have := c.2 (i + 2) (by omega) g
      simpa [Fin.tail] using this⟩⟩
  invFun p := ⟨Fin.cons p.1.1.1 (Fin.cons p.1.1.2 p.2.1), by
    intro i h g
    match i, h, g with
    | 0, _, _ => simpa using p.1.2
    | 1, _, g => exact absurd g hG1
    | j + 2, h, g =>
      have := p.2.2 j (by omega) g
      show ¬ Bad ((Fin.cons p.1.1.1 (Fin.cons p.1.1.2 p.2.1 : Fin (n + 1) → Fin 3) : Fin (n + 2) → Fin 3) (Fin.succ (Fin.succ (⟨j, by omega⟩ : Fin n))))
        ((Fin.cons p.1.1.1 (Fin.cons p.1.1.2 p.2.1 : Fin (n + 1) → Fin 3) : Fin (n + 2) → Fin 3) (Fin.succ (Fin.succ (⟨j + 1, by omega⟩ : Fin n))))
      simpa only [Fin.cons_succ] using this⟩
  left_inv c := by
    ext1; funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k <;> simp [Fin.tail]
  right_inv p := by rcases p with ⟨⟨⟨a, b⟩, hab⟩, c, hc⟩; simp

lemma card_ok_zero (G : ℕ → Prop) : Nat.card {c : Fin 0 → Fin 3 // Ok G 0 c} = 1 := by
  have : ∀ c : Fin 0 → Fin 3, Ok G 0 c := fun c i h => by omega
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨Fin.elim0, this _⟩⟩⟩

lemma card_ok_one (G : ℕ → Prop) : Nat.card {c : Fin 1 → Fin 3 // Ok G 1 c} = 3 := by
  have e : {c : Fin 1 → Fin 3 // Ok G 1 c} ≃ (Fin 1 → Fin 3) :=
    Equiv.subtypeUnivEquiv (fun c i h => by omega)
  rw [Nat.card_congr e]; simp

/-- **Exact count.** With isolated gap-1 dates, `N * 9^g = 7^g * 3^n`. -/
theorem card_ok (n : ℕ) : ∀ G : ℕ → Prop, (∀ i, G i → ¬ G (i + 1)) →
    Nat.card {c : Fin n → Fin 3 // Ok G n c} * 9 ^ gaps G n = 7 ^ gaps G n * 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hiso
    match n, ih with
    | 0, _ => rw [card_ok_zero, gaps_zero]; simp
    | 1, _ => rw [card_ok_one, gaps_one]; simp
    | m + 2, ih =>
      by_cases h0 : G 0
      · have h1 : ¬ G 1 := hiso 0 h0
        have hiso2 : ∀ i, G (i + 2) → ¬ G (i + 2 + 1) := fun i => hiso (i + 2)
        have hm := ih m (by omega) (fun i => G (i + 2)) hiso2
        have hg : gaps G (m + 2) = gaps (fun i => G (i + 2)) m + 1 := by
          rw [gaps_succ_succ]; simp only [h0, ↓reduceIte]
          congr 1
          cases m with
          | zero => simp [gaps]
          | succ k =>
            rw [gaps_succ_succ]; simp only [h1, ↓reduceIte]
            simp
        rw [Nat.card_congr (peel2 G m h0 h1), Nat.card_prod, card_good_pairs, hg]
        calc 7 * Nat.card {c : Fin m → Fin 3 // Ok (fun i => G (i + 2)) m c} *
              9 ^ (gaps (fun i => G (i + 2)) m + 1)
            = 7 * 9 * (Nat.card {c : Fin m → Fin 3 // Ok (fun i => G (i + 2)) m c} *
              9 ^ gaps (fun i => G (i + 2)) m) := by ring
          _ = 7 * 9 * (7 ^ gaps (fun i => G (i + 2)) m * 3 ^ m) := by rw [hm]
          _ = 7 ^ (gaps (fun i => G (i + 2)) m + 1) * 3 ^ (m + 2) := by ring
      · have hiso1 : ∀ i, G (i + 1) → ¬ G (i + 1 + 1) := fun i => hiso (i + 1)
        have hm := ih (m + 1) (by omega) (fun i => G (i + 1)) hiso1
        have hg : gaps G (m + 2) = gaps (fun i => G (i + 1)) (m + 1) := by
          rw [gaps_succ_succ]; simp [h0]
        rw [Nat.card_congr (peel1 G (m + 1) h0), Nat.card_prod, hg]
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hm ⊢
        calc 3 * Fintype.card {c : Fin (m + 1) → Fin 3 // Ok (fun i => G (i + 1)) (m + 1) c} *
              9 ^ gaps (fun i => G (i + 1)) (m + 1)
            = 3 * (Fintype.card {c : Fin (m + 1) → Fin 3 // Ok (fun i => G (i + 1)) (m + 1) c} *
              9 ^ gaps (fun i => G (i + 1)) (m + 1)) := by ring
          _ = 3 * (7 ^ gaps (fun i => G (i + 1)) (m + 1) * 3 ^ (m + 1)) := by rw [hm]
          _ = 7 ^ gaps (fun i => G (i + 1)) (m + 1) * 3 ^ (m + 2) := by ring

end CollatzConjecture.TwoLevelDigitWordCount
