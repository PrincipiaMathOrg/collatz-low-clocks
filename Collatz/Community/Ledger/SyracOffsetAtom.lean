import Mathlib

/-!
# Atoms of the Syracuse offset modulo `3^n` are at most `(2/3)^n`

Tao (arXiv 1909.03562) studies `Syrac(ℤ/3^n) = Σ_{i=1}^n 3^{i-1} 2^{-(a_1+⋯+a_i)} mod 3^n`
with `a_i` iid `Geom(2)` (`P(a = e) = 2^{-e}`, `e ≥ 1`).  Clearing denominators,
`2^{|a|} · Syrac = Q a := Σ_i 3^{i-1} 2^{a_{i+1}+⋯+a_n}`, which satisfies
`Q (b :: a') = 2^{|a'|} + 3 · Q a'`.  So `Syrac ≡ Y (mod 3^n)` iff `3^n ∣ Q a - 2^{|a|} Y`.

Main theorem `atom_le`: for every `Y : ℤ`, every truncation `B`, and every `n`,
the `Geom(2)` mass of `{a ∈ [1,B]^n : Syrac(a) ≡ Y mod 3^n}` is at most `(2/3)^n`.
(Each new ternary digit is decided by the parity of one valuation, and the heavier
parity has mass at most `2/3`.)  This is the pointwise input that bounds the
single-point term `Z({q})` in Tao's approximate first-passage formula.
-/

namespace CollatzConjecture.SyracOffsetAtom

open Finset

def tot {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, v i

/-- `Q a = 2^{|a|} · Σ_{i} 3^{i-1} 2^{-(a_1+⋯+a_i)}`, defined by peeling `a_1`. -/
def Q : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, a => 2 ^ tot (Fin.tail a) + 3 * Q n (Fin.tail a)

/-- Geometric weight of the event `Syrac ≡ Y (mod 3^n)`, valuations truncated to `[1, B]`. -/
noncomputable def mass (B n : ℕ) (Y : ℤ) : ℚ :=
  ∑ a : Fin n → Fin B,
    (1 / 2 : ℚ) ^ tot (fun i => (a i : ℕ) + 1) *
      if (3 : ℤ) ^ n ∣ (Q n (fun i => (a i : ℕ) + 1) : ℤ) - 2 ^ tot (fun i => (a i : ℕ) + 1) * Y
      then 1 else 0

lemma tot_cons {n : ℕ} (x : ℕ) (w : Fin n → ℕ) : tot (Fin.cons x w : Fin (n+1) → ℕ) = x + tot w := by
  simp [tot, Fin.sum_univ_succ]

/-- Peeling one digit: the condition at level `n+1` for `b :: a'` is
`3 ∣ 2^b Y - 1` together with the level-`n` condition for `Y' = (2^b Y - 1)/3`. -/
lemma step_iff (n T q b : ℕ) (Y : ℤ) :
    (3 : ℤ) ^ (n + 1) ∣ ((2 ^ T + 3 * q : ℕ) : ℤ) - 2 ^ (b + T) * Y ↔
      (3 : ℤ) ∣ 2 ^ b * Y - 1 ∧ (3 : ℤ) ^ n ∣ (q : ℤ) - 2 ^ T * ((2 ^ b * Y - 1) / 3) := by
  have h3 : ((2 ^ T + 3 * q : ℕ) : ℤ) - 2 ^ (b + T) * Y = 3 * q - 2 ^ T * (2 ^ b * Y - 1) := by
    push_cast; rw [pow_add]; ring
  rw [h3]
  constructor
  · intro h
    have h1 : (3 : ℤ) ∣ 2 ^ T * (2 ^ b * Y - 1) := by
      have : (3:ℤ) ∣ 3 * q - 2 ^ T * (2 ^ b * Y - 1) := (dvd_pow_self 3 (by omega)).trans h
      have := dvd_sub (dvd_mul_right 3 (q:ℤ)) this
      simpa using this
    have hc : (3 : ℤ) ∣ 2 ^ b * Y - 1 := by
      rcases (Int.prime_three.dvd_or_dvd h1) with h2 | h2
      · have := Int.prime_three.dvd_of_dvd_pow h2; omega
      · exact h2
    obtain ⟨k, hk⟩ := hc
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [hk, pow_succ] at h
    have : (3:ℤ) * q - 2 ^ T * (3 * k) = 3 * ((q:ℤ) - 2 ^ T * k) := by ring
    rw [this, mul_comm ((3:ℤ)^n)] at h
    exact (mul_dvd_mul_iff_left (by norm_num)).1 h
  · rintro ⟨⟨k, hk⟩, h⟩
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)] at h
    rw [hk, pow_succ, mul_comm ((3:ℤ)^n)]
    have : (3:ℤ) * q - 2 ^ T * (3 * k) = 3 * ((q:ℤ) - 2 ^ T * k) := by ring
    rw [this]; exact mul_dvd_mul_left 3 h

/-- Consecutive exponents cannot both satisfy `3 ∣ 2^e Y - 1`. -/
lemma not_both (e : ℕ) (Y : ℤ) : ¬ ((3:ℤ) ∣ 2 ^ e * Y - 1 ∧ (3:ℤ) ∣ 2 ^ (e+1) * Y - 1) := by
  rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
  rw [pow_succ] at hl
  have : (2:ℤ) ^ e * 2 * Y = 2 * (2 ^ e * Y) := by ring
  rw [this] at hl
  omega

/-- Geometric sum over exponents `1..2B` with no two consecutive hits. -/
lemma geom_pairs (c : ℕ → Prop) [DecidablePred c] (hc : ∀ e, ¬ (c e ∧ c (e+1))) (B : ℕ) :
    ∑ e ∈ range (2 * B), (1/2 : ℚ) ^ (e + 1) * (if c (e + 1) then 1 else 0)
      ≤ 2/3 * (1 - (1/4) ^ B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have hpair : (1/2 : ℚ) ^ (2*B + 1) * (if c (2*B+1) then 1 else 0)
        + (1/2 : ℚ) ^ (2*B + 1 + 1) * (if c (2*B+1+1) then 1 else 0) ≤ (1/2) ^ (2*B+1) := by
      have := hc (2*B+1)
      have hp : (1/2:ℚ) ^ (2*B+1+1) ≤ (1/2) ^ (2*B+1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hq : (0:ℚ) ≤ (1/2) ^ (2*B+1+1) := by positivity
      by_cases h1 : c (2*B+1) <;> by_cases h2 : c (2*B+1+1)
      · exact absurd ⟨h1, h2⟩ this
      · simp only [h1, h2, if_true, if_false]; simp
      · simp only [h1, h2, if_true, if_false]; simpa using hp
      · simp only [h1, h2, if_true, if_false]; simp
    have h4 : (1/2:ℚ) ^ (2*B+1) = 2/3 * ((1/4)^B - (1/4)^(B+1)) := by
      rw [pow_succ, pow_mul]; ring
    nlinarith [hpair, h4]

lemma digit_le (B : ℕ) (Y : ℤ) :
    ∑ b : Fin B, (1/2 : ℚ) ^ ((b:ℕ) + 1) * (if (3:ℤ) ∣ 2 ^ ((b:ℕ)+1) * Y - 1 then 1 else 0)
      ≤ 2/3 := by
  rw [Fin.sum_univ_eq_sum_range (fun e => (1/2 : ℚ) ^ (e + 1) *
      (if (3:ℤ) ∣ 2 ^ (e+1) * Y - 1 then 1 else 0))]
  calc _ ≤ ∑ e ∈ range (2 * B), (1/2 : ℚ) ^ (e + 1) *
        (if (3:ℤ) ∣ 2 ^ (e+1) * Y - 1 then 1 else 0) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e; simp; omega
        · intros; positivity
    _ ≤ 2/3 * (1 - (1/4)^B) := geom_pairs (fun e => (3:ℤ) ∣ 2 ^ e * Y - 1) (not_both · Y) B
    _ ≤ 2/3 := by have : (0:ℚ) ≤ (1/4)^B := by positivity
                  linarith

theorem atom_le (B : ℕ) : ∀ n : ℕ, ∀ Y : ℤ, mass B n Y ≤ (2/3 : ℚ) ^ n := by
  intro n
  induction n with
  | zero => intro Y; simp [mass, Q, tot]
  | succ n ih =>
    intro Y
    unfold mass
    rw [← (Fin.consEquiv fun _ => Fin B).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (b : Fin B) (a : Fin n → Fin B),
        (fun i => (((Fin.consEquiv fun _ => Fin B) (b, a) : Fin (n+1) → Fin B) i : ℕ) + 1)
          = Fin.cons ((b:ℕ)+1) (fun i => (a i : ℕ) + 1) := by
      intro b a; funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.consEquiv]
    simp_rw [key]
    simp only [Q, Fin.tail_cons, tot_cons]
    simp_rw [step_iff, ite_and]
    calc _ = ∑ b : Fin B, (1/2:ℚ) ^ ((b:ℕ)+1) *
          (if (3:ℤ) ∣ 2 ^ ((b:ℕ)+1) * Y - 1 then mass B n ((2 ^ ((b:ℕ)+1) * Y - 1) / 3) else 0) := by
          refine sum_congr rfl fun b _ => ?_
          unfold mass
          split_ifs with h
          · rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
            simp only [tot, pow_add]; ring
          · simp
      _ ≤ ∑ b : Fin B, (1/2:ℚ) ^ ((b:ℕ)+1) *
          ((if (3:ℤ) ∣ 2 ^ ((b:ℕ)+1) * Y - 1 then 1 else 0) * (2/3)^n) := by
          refine sum_le_sum fun b _ => ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          split_ifs
          · simpa using ih _
          · simp
      _ = (∑ b : Fin B, (1/2:ℚ) ^ ((b:ℕ)+1) *
          (if (3:ℤ) ∣ 2 ^ ((b:ℕ)+1) * Y - 1 then 1 else 0)) * (2/3)^n := by
          rw [sum_mul]; refine sum_congr rfl fun b _ => by ring
      _ ≤ 2/3 * (2/3)^n := mul_le_mul_of_nonneg_right (digit_le B Y) (by positivity)
      _ = (2/3)^(n+1) := by ring

/-- Non-vacuity: with one valuation in `{1,2}`, `Syrac ≡ 1 (mod 3)` exactly when `a₁ = 2`,
so the mass is `1/4` (and `≤ 2/3` is the bound). -/
example : mass 2 1 1 = 1/4 := by
  simp only [mass]
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Q, tot, Fin.tail, Fin.sum_univ_two]
  norm_num

end CollatzConjecture.SyracOffsetAtom
