import Collatz.Ledger.RankSign
import Collatz.Ledger.CatalanSidonCode

/-!
# Recovering a cyclic comparison through a nonunit forcing coefficient

On a family of aligned shifts the offset is 1 or 2^d. A difference of
differences sees the factor C = 2^d - 1, possibly zero modulo 3. Every
factor of 3 in C can first be removed on the entire cycle. This gives a
backward implication for all C > 0. A short word can therefore be packed
as soon as the full traces separate ordered differences.
-/

namespace CollatzConjecture.OddResidueClock

variable {ι : Type} {σ : ι ≃ ι} {b : ι → ℕ} {C : ℕ} {J H : ι → ℤ}

def Step (σ : ι ≃ ι) (b : ι → ℕ) (C : ℕ) (J H : ι → ℤ) : Prop :=
  ∀ i, (2 : ℤ) ^ b i * J (σ i) = 3 * J i + (C : ℤ) * H i

/-- Remove one common factor at every date, including the wraparound. -/
theorem divide (h : Step σ b (3 * C) J H) :
    ∃ Z, (∀ i, J i = 3 * Z i) ∧ Step σ b C Z H := by
  have hm (i : ι) : (3 : ℤ) ∣ J i := by
    have hc : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hp : IsCoprime (3 : ℤ) (2 ^ b (σ.symm i)) := hc.pow_right
    apply hp.dvd_of_dvd_mul_left
    have k := h (σ.symm i)
    rw [σ.apply_symm_apply] at k
    rw [k]
    push_cast
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  choose Z hz using hm
  refine ⟨Z, hz, ?_⟩
  intro i
  have k := h i
  rw [hz (σ i), hz i] at k
  push_cast at k
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
  linear_combination k

/-- A zero comparison tomorrow forces both comparisons to vanish today. -/
theorem step_back (pos : 0 < C) (h : Step σ b C J H)
    (s : ∀ i, |H i| ≤ 2) (i : ι) (z : J (σ i) = 0) :
    J i = 0 ∧ H i = 0 := by
  induction C using Nat.strong_induction_on generalizing J with
  | ind C ih =>
    by_cases u : 3 ∣ C
    · obtain ⟨a, rfl⟩ := u
      obtain ⟨Z, hz, hZ⟩ := divide h
      have he := hz (σ i)
      obtain ⟨h₀, h₁⟩ := ih a (by omega) (by omega) hZ (by omega)
      exact ⟨by rw [hz i, h₀, mul_zero], h₁⟩
    · have k := h i
      rw [z, mul_zero] at k
      have bnd := abs_le.mp (s i)
      generalize H i = t at k bnd ⊢
      obtain ⟨lb, ub⟩ := bnd
      interval_cases t <;> norm_num at k <;> omega

theorem propagate (pos : 0 < C) (h : Step σ b C J H)
    (s : ∀ i, |H i| ≤ 2) (cyc : ∀ i j, ∃ n : ℕ, (σ : ι → ι)^[n] i = j)
    (a : ι) (e : J a = 0) : (∀ i, J i = 0) ∧ (∀ i, H i = 0) := by
  have aux (i : ι) (n : ℕ) (z : J ((σ : ι → ι)^[n] i) = 0) : J i = 0 := by
    induction n generalizing i with
    | zero => exact z
    | succ n ih =>
      rw [Function.iterate_succ_apply] at z
      exact (step_back pos h s i (ih _ z)).1
  have all (i : ι) : J i = 0 := by
    obtain ⟨n, hn⟩ := cyc i a
    exact aux i n (by rw [hn, e])
  exact ⟨all, fun i => (step_back pos h s i (all _)).2⟩

/-- With offsets 1 and 4 the reduced forcing also propagates order. -/
theorem sign (h : Step σ b 3 J H) (s : ∀ i, |H i| ≤ 2)
    (cyc : ∀ i j, ∃ n : ℕ, (σ : ι → ι)^[n] i = j) :
    (∀ i, J i = 0) ∨ (∀ i, 0 < J i) ∨ (∀ i, J i < 0) := by
  obtain ⟨Z, hz, hZ⟩ := divide (C := 1) h
  have r : RankSign.Recurrence σ (fun i => 2 ^ b i) Z H := by
    intro i
    simpa using hZ i
  rcases r.sign_trichotomy (fun i => by positivity) cyc s with z | p | n
  · exact Or.inl fun i => by rw [hz i, z i, mul_zero]
  · exact Or.inr (Or.inl fun i => by rw [hz i]; have := p i; omega)
  · exact Or.inr (Or.inr fun i => by rw [hz i]; have := n i; omega)

/-- A vanishing forcing word determines the initial value up to its binary cost. -/
theorem recover (h : Step σ b C J H) (a : ι) (D : ℕ → ℕ) (L : ℕ)
    (hd₀ : D 0 = 0) (hd : ∀ t, D (t + 1) = D t + b ((σ : ι → ι)^[t] a))
    (hf : ∀ t < L, H ((σ : ι → ι)^[t] a) = 0)
    (hs : |J a| < (2 : ℤ) ^ D L) : J a = 0 := by
  have aux (t : ℕ) (ht : t ≤ L) :
      (2 : ℤ) ^ D t * J ((σ : ι → ι)^[t] a) = 3 ^ t * J a := by
    induction t with
    | zero => simp [hd₀]
    | succ t ih =>
      rw [hd, Function.iterate_succ_apply', pow_add, mul_assoc, h, hf t ht,
        mul_zero, add_zero, mul_left_comm, ih (by omega), pow_succ', mul_assoc]
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hp : IsCoprime ((2 : ℤ) ^ D L) (3 ^ L) := hc.pow_left.pow_right
  have dvd : (2 : ℤ) ^ D L ∣ J a :=
    hp.dvd_of_dvd_mul_left (by rw [← aux L le_rfl]; exact dvd_mul_right _ _)
  by_contra hn
  apply (not_le.mpr hs)
  apply Int.le_of_dvd (abs_pos.mpr hn)
  rcases le_or_gt 0 (J a) with u | u
  · rwa [abs_of_nonneg u]
  · rw [abs_of_neg u]
    exact dvd_neg.mpr dvd

/-- Full-trace uniqueness suffices for the small-word head and tail bound. -/
theorem packed {α : Type} [Fintype α] [Nonempty α] {P Q : ℕ}
    (pos : 0 < C) (cyc : ∀ i j, ∃ n : ℕ, (σ : ι → ι)^[n] i = j)
    (a : ι) (D : ℕ → ℕ) (L : ℕ)
    (hd₀ : D 0 = 0) (hd : ∀ t, D (t + 1) = D t + b ((σ : ι → ι)^[t] a))
    (f Y : α → ι → ℤ) (bin : ∀ x i, 0 ≤ f x i ∧ f x i ≤ 1)
    (hy : ∀ x i, (2 : ℤ) ^ b i * Y x (σ i) = 3 * Y x i + 1 + (C : ℤ) * f x i)
    (sep : ∀ x y z w, x ≠ y → z ≠ w →
      (∀ i, f x i - f y i = f z i - f w i) → x = z)
    {X : ℤ} (box : ∀ x, 0 ≤ Y x a ∧ Y x a ≤ X) (size : 2 * X < 2 ^ D L)
    (p : CatalanSidon.Packs (fun x t => f x ((σ : ι → ι)^[t] a)) 0 L P Q) :
    Fintype.card α ≤ P + Q := by
  apply p.bound
  intro x y z w hxy hzw hh
  let J := fun i => (Y x i - Y y i) - (Y z i - Y w i)
  let H := fun i => (f x i - f y i) - (f z i - f w i)
  have r : Step σ b C J H := by
    intro i
    dsimp [J, H]
    linear_combination hy x i - hy y i - hy z i + hy w i
  have s (i : ι) : |H i| ≤ 2 := by
    have h₁ := bin x i
    have h₂ := bin y i
    have h₃ := bin z i
    have h₄ := bin w i
    dsimp [H]
    rw [abs_le]
    omega
  have bound : |J a| < 2 ^ D L := by
    have h₁ := box x
    have h₂ := box y
    have h₃ := box z
    have h₄ := box w
    dsimp [J]
    rw [abs_lt]
    omega
  have ha := recover r a D L hd₀ hd (fun t ht => sub_eq_zero.mpr (hh t ht)) bound
  exact sep x y z w hxy hzw fun i => sub_eq_zero.mp ((propagate pos r s cyc a ha).2 i)

#print axioms divide
#print axioms step_back
#print axioms propagate
#print axioms sign
#print axioms recover
#print axioms packed

end CollatzConjecture.OddResidueClock
