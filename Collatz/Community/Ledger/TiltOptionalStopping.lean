import Mathlib
import Collatz.Community.Ledger.FirstFailureCriteria

/-!
# Tilt identity and finite optional stopping for `L_I` (n-8a38acdf16 §§1–2)

* `tilt` : for `0 < p < 1`, `h = -p ln p - (1-p) ln(1-p)`, `λ = ln(p/(1-p))`, a word of length
  `t` with `o ≤ t` ones and `S_t = o - p t` has `exp(-h t + λ S_t) = p^o (1-p)^(t-o)`;
  `tilt_log32` instantiates `p = log₃ 2`.
* Words are `List Bool`; `P σ = p^{o} (1-p)^{t-o}`, `z σ = c + o - p t` (reference height with
  forced offset `c`).  `mart` : `M = 1 + z` is a `P`-martingale.
* `optional_stopping` : for a finite prefix-free family `F` whose members have all proper
  prefixes surviving (`z > 0`), `∑_{σ ∈ F} P σ (1 + z σ) ≤ 1 + c` (`0 ≤ p ≤ 1`, `c ≥ 0`).
* `LI_bound` : with the explicit hypothesis `V x ≤ C_V (1 + x)` for `x ≥ 0` and `z ≥ 0` on `F`,
  `∑_{σ ∈ F} e^{λ c} P σ V(z σ) ≤ C_V e^{λ c} (1 + c)`.
-/

namespace CollatzConjecture.TiltOptionalStopping

open Real

theorem tilt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t o : ℕ) (ho : o ≤ t) :
    exp (-(-p * log p - (1 - p) * log (1 - p)) * t + log (p / (1 - p)) * (o - p * t)) =
      p ^ o * (1 - p) ^ (t - o) := by
  have hq : 0 < 1 - p := by linarith
  rw [log_div hp0.ne' hq.ne']
  have e : -(-p * log p - (1 - p) * log (1 - p)) * t + (log p - log (1 - p)) * (o - p * t) =
      o * log p + ((t : ℝ) - o) * log (1 - p) := by ring
  have e1 : exp (o * log p) = p ^ o := by rw [← log_pow, exp_log (pow_pos hp0 _)]
  have e2 : exp (((t : ℝ) - o) * log (1 - p)) = (1 - p) ^ (t - o) := by
    rw [← Nat.cast_sub ho, ← log_pow, exp_log (pow_pos hq _)]
  rw [e, exp_add, e1, e2]

theorem tilt_log32 (t o : ℕ) (ho : o ≤ t) :
    exp (-(-logb 3 2 * log (logb 3 2) - (1 - logb 3 2) * log (1 - logb 3 2)) * t +
        log (logb 3 2 / (1 - logb 3 2)) * (o - logb 3 2 * t)) =
      logb 3 2 ^ o * (1 - logb 3 2) ^ (t - o) :=
  tilt _ FirstFailureCriteria.p_pos (by linarith [FirstFailureCriteria.p_lt]) t o ho

section Stopping

variable (p c : ℝ)

/-- number of odd letters -/
def ones (σ : List Bool) : ℕ := σ.count true

/-- `P_p(σ) = p^o (1-p)^(t-o)` -/
noncomputable def P (σ : List Bool) : ℝ := p ^ ones σ * (1 - p) ^ (σ.length - ones σ)

/-- reference height `z = c + o - p t` -/
noncomputable def z (σ : List Bool) : ℝ := c + ones σ - p * σ.length

theorem ones_le (σ : List Bool) : ones σ ≤ σ.length := List.count_le_length

theorem ones_true (σ : List Bool) : ones (σ ++ [true]) = ones σ + 1 := by simp [ones]

theorem ones_false (σ : List Bool) : ones (σ ++ [false]) = ones σ := by simp [ones]

theorem P_true (σ : List Bool) : P p (σ ++ [true]) = P p σ * p := by
  unfold P
  rw [ones_true, List.length_append, List.length_singleton,
    show σ.length + 1 - (ones σ + 1) = σ.length - ones σ by omega, pow_succ]
  ring

theorem P_false (σ : List Bool) : P p (σ ++ [false]) = P p σ * (1 - p) := by
  unfold P
  rw [ones_false, List.length_append, List.length_singleton,
    show σ.length + 1 - ones σ = σ.length - ones σ + 1 by have := ones_le σ; omega, pow_succ]
  ring

theorem z_true (σ : List Bool) : z p c (σ ++ [true]) = z p c σ + 1 - p := by
  unfold z
  rw [ones_true, List.length_append, List.length_singleton]
  push_cast
  ring

theorem z_false (σ : List Bool) : z p c (σ ++ [false]) = z p c σ - p := by
  unfold z
  rw [ones_false, List.length_append, List.length_singleton]
  push_cast
  ring

theorem mart (σ : List Bool) :
    P p (σ ++ [true]) * (1 + z p c (σ ++ [true])) + P p (σ ++ [false]) * (1 + z p c (σ ++ [false])) =
      P p σ * (1 + z p c σ) := by
  rw [P_true, P_false, z_true, z_false]
  ring

theorem P_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (σ : List Bool) : 0 ≤ P p σ :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

theorem split_prefix {τ σ : List Bool} (h : τ <+: σ) (hne : σ ≠ τ) : ∃ b, τ ++ [b] <+: σ := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | nil => simp at hne
  | cons b r => exact ⟨b, r, by simp⟩

theorem stop (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) : ∀ (τ : List Bool) (F : Finset (List Bool)),
    0 ≤ 1 + z p c τ →
    (∀ σ ∈ F, τ <+: σ ∧ σ.length ≤ τ.length + n) →
    (∀ σ ∈ F, ∀ σ' ∈ F, σ <+: σ' → σ = σ') →
    (∀ σ ∈ F, ∀ ρ, τ <+: ρ → ρ <+: σ → ρ ≠ σ → 0 < z p c ρ) →
    ∑ σ ∈ F, P p σ * (1 + z p c σ) ≤ P p τ * (1 + z p c τ) := by
  classical
  induction n with
  | zero =>
    intro τ F hM hF hpf hsurv
    have hsub : ∀ σ ∈ F, σ = τ := fun σ hσ =>
      ((hF σ hσ).1.eq_of_length (by have := (hF σ hσ).1.length_le; have := (hF σ hσ).2; omega)).symm
    rcases F.eq_empty_or_nonempty with rfl | ⟨σ0, hσ0⟩
    · simpa using mul_nonneg (P_nonneg p hp0 hp1 τ) hM
    · have hF1 : F = {τ} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hsub σ0 hσ0 ▸ hσ0, hsub⟩
      subst hF1
      simp
  | succ n ih =>
    intro τ F hM hF hpf hsurv
    by_cases hτ : τ ∈ F
    · have hF1 : F = {τ} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hτ, fun σ hσ => (hpf τ hτ σ hσ (hF σ hσ).1).symm⟩
      subst hF1
      simp
    rcases F.eq_empty_or_nonempty with rfl | ⟨σ0, hσ0⟩
    · simpa using mul_nonneg (P_nonneg p hp0 hp1 τ) hM
    have hne : ∀ σ ∈ F, σ ≠ τ := fun σ hσ h => hτ (h ▸ hσ)
    have hzτ : 0 < z p c τ :=
      hsurv σ0 hσ0 τ (List.prefix_refl τ) (hF σ0 hσ0).1 (fun h => hne σ0 hσ0 h.symm)
    have h0pre : ∀ σ ∈ F.filter (fun σ => ¬ (τ ++ [true] <+: σ)), τ ++ [false] <+: σ := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨b, hb⟩ := split_prefix (hF σ hσ.1).1 (hne σ hσ.1)
      cases b
      · exact hb
      · exact absurd hb hσ.2
    have hrec : ∀ (b : Bool) (G : Finset (List Bool)), G ⊆ F → (∀ σ ∈ G, τ ++ [b] <+: σ) →
        ∑ σ ∈ G, P p σ * (1 + z p c σ) ≤ P p (τ ++ [b]) * (1 + z p c (τ ++ [b])) := by
      intro b G hGF hG
      apply ih
      · cases b
        · rw [z_false]; linarith
        · rw [z_true]; linarith
      · intro σ hσ
        refine ⟨hG σ hσ, ?_⟩
        have := (hF σ (hGF hσ)).2
        rw [List.length_append, List.length_singleton]
        omega
      · intro σ hσ σ' hσ'
        exact hpf σ (hGF hσ) σ' (hGF hσ')
      · intro σ hσ ρ h1 h2 h3
        exact hsurv σ (hGF hσ) ρ ((List.prefix_append τ [b]).trans h1) h2 h3
    calc ∑ σ ∈ F, P p σ * (1 + z p c σ)
        = ∑ σ ∈ F.filter (fun σ => τ ++ [true] <+: σ), P p σ * (1 + z p c σ) +
            ∑ σ ∈ F.filter (fun σ => ¬ (τ ++ [true] <+: σ)), P p σ * (1 + z p c σ) :=
          (Finset.sum_filter_add_sum_filter_not F _ _).symm
      _ ≤ P p (τ ++ [true]) * (1 + z p c (τ ++ [true])) +
            P p (τ ++ [false]) * (1 + z p c (τ ++ [false])) :=
          add_le_add
            (hrec true _ (Finset.filter_subset _ _) (fun σ hσ => (Finset.mem_filter.mp hσ).2))
            (hrec false _ (Finset.filter_subset _ _) h0pre)
      _ = P p τ * (1 + z p c τ) := mart p c τ

theorem optional_stopping (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) (F : Finset (List Bool))
    (hpf : ∀ σ ∈ F, ∀ σ' ∈ F, σ <+: σ' → σ = σ')
    (hsurv : ∀ σ ∈ F, ∀ ρ, ρ <+: σ → ρ ≠ σ → 0 < z p c ρ) :
    ∑ σ ∈ F, P p σ * (1 + z p c σ) ≤ 1 + c := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ σ ∈ F, σ.length ≤ n :=
    ⟨F.sup List.length, fun σ hσ => Finset.le_sup (f := List.length) hσ⟩
  have h := stop p c hp0 hp1 n [] F (by simp [z, ones]; linarith)
    (fun σ hσ => ⟨⟨σ, rfl⟩, by simpa using hn σ hσ⟩) hpf
    (fun σ hσ ρ _ h2 h3 => hsurv σ hσ ρ h2 h3)
  simpa [P, z, ones] using h

theorem LI_bound (V : ℝ → ℝ) (CV lam : ℝ) (hCV0 : 0 ≤ CV)
    (hV : ∀ x, 0 ≤ x → V x ≤ CV * (1 + x))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c) (F : Finset (List Bool))
    (hpf : ∀ σ ∈ F, ∀ σ' ∈ F, σ <+: σ' → σ = σ')
    (hsurv : ∀ σ ∈ F, ∀ ρ, ρ <+: σ → ρ ≠ σ → 0 < z p c ρ)
    (hz : ∀ σ ∈ F, 0 ≤ z p c σ) :
    ∑ σ ∈ F, exp (lam * c) * P p σ * V (z p c σ) ≤ CV * exp (lam * c) * (1 + c) := by
  calc ∑ σ ∈ F, exp (lam * c) * P p σ * V (z p c σ)
      ≤ ∑ σ ∈ F, CV * exp (lam * c) * (P p σ * (1 + z p c σ)) := by
        apply Finset.sum_le_sum
        intro σ hσ
        have h1 := hV _ (hz σ hσ)
        have h2 : 0 ≤ exp (lam * c) * P p σ := mul_nonneg (exp_pos _).le (P_nonneg p hp0 hp1 σ)
        calc exp (lam * c) * P p σ * V (z p c σ)
            ≤ exp (lam * c) * P p σ * (CV * (1 + z p c σ)) := mul_le_mul_of_nonneg_left h1 h2
          _ = CV * exp (lam * c) * (P p σ * (1 + z p c σ)) := by ring
    _ = CV * exp (lam * c) * ∑ σ ∈ F, P p σ * (1 + z p c σ) := by rw [Finset.mul_sum]
    _ ≤ CV * exp (lam * c) * (1 + c) :=
        mul_le_mul_of_nonneg_left (optional_stopping p c hp0 hp1 hc F hpf hsurv)
          (mul_nonneg hCV0 (exp_pos _).le)

end Stopping

end CollatzConjecture.TiltOptionalStopping
