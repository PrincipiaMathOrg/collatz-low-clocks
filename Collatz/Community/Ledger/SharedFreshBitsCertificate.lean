import Mathlib

/-!
# Shared-fresh-bits certificates: abstract soundness

This file is the number-free soundness layer behind the posted mode-1
"shared fresh bits" certificate (note 9bce8387).

**Set-up.** There is a state type `σ`. Each state `x` has a finite set of fresh-bit
choices `E x`. A choice `e` has a finite index set `C x e` of children, and child `i`
is the state `c x e i`. A value function obeys the max-plus/sum recursion

  `F_t(x) = max_{e ∈ E x} Σ_{i ∈ C x e} F_{t+1}(c x e i)`, with `F_n ≤ κ₀ · w`.

Every row below `x` reads the same choice `e`; this is what "shared" means.

**Certificate.** A weight `w` with `max_e Σ_i w(c x e i) ≤ λ · w(x)` for all `x`.

**Soundness** (`le_of_certificate`): `F_t(x) ≤ κ₀ · λ^(n-t) · w(x)` for `t ≤ n`.
The proof is downward induction on `t`. Only the one-sided inequality
`F_t(x) ≤ max_e …` is used, so any upper bound for the true recursion works as well.
Neither `σ` nor `F` needs to be finite or nonnegative. We need only `0 ≤ κ₀` and `0 ≤ λ`.

`iterate_le` is the same statement for the explicit operator `bellman`, using `Finset.sup'`.

**Shared vs per-row** (`sup'_sum_le_sum_sup'`, `bellman_le_perRow`). Suppose the rows
`s ∈ S` of a node share one choice `e`. Then `max_e Σ_s f_s(e) ≤ Σ_s max_e f_s(e)`.
So the mode-1 operator (shared choice) lies below the mode-0 operator (each row picks
its own choice), and any mode-0 certificate is also a mode-1 certificate
(`certificate_of_perRow`). In this sense mode 1 is a sharper relaxation.

**Reciprocity** (`reciprocity`, `reciprocity_zmod`). For coprime positive `A, B`:
`(A⁻¹ mod B)/B + (B⁻¹ mod A)/A − 1/(AB) ∈ ℤ`. This is used in struct-tail item 1.
-/

namespace CollatzConjecture.SharedFreshBitsCertificate

open Finset

variable {σ ε ι : Type*}

/-- **Certificate-to-bound lemma** (one-sided recursion form). -/
theorem le_of_certificate (E : σ → Finset ε) (C : σ → ε → Finset ι) (c : σ → ε → ι → σ)
    (F : ℕ → σ → ℝ) (w : σ → ℝ) (n : ℕ) (κ₀ lam : ℝ) (hκ : 0 ≤ κ₀) (hlam : 0 ≤ lam)
    (hstep : ∀ t < n, ∀ x, ∃ e ∈ E x, F t x ≤ ∑ i ∈ C x e, F (t + 1) (c x e i))
    (hterm : ∀ x, F n x ≤ κ₀ * w x)
    (hw : ∀ x, ∀ e ∈ E x, ∑ i ∈ C x e, w (c x e i) ≤ lam * w x) :
    ∀ t ≤ n, ∀ x, F t x ≤ κ₀ * lam ^ (n - t) * w x := by
  -- induction on k = n - t
  suffices h : ∀ k, k ≤ n → ∀ x, F (n - k) x ≤ κ₀ * lam ^ k * w x by
    intro t ht x
    have := h (n - t) (Nat.sub_le n t) x
    rwa [Nat.sub_sub_self ht] at this
  intro k
  induction k with
  | zero => intro _ x; simpa using hterm x
  | succ k ih =>
    intro hk x
    have hlt : n - (k + 1) < n := by omega
    obtain ⟨e, he, hFx⟩ := hstep _ hlt x
    have heq : n - (k + 1) + 1 = n - k := by omega
    rw [heq] at hFx
    have hK : 0 ≤ κ₀ * lam ^ k := mul_nonneg hκ (pow_nonneg hlam k)
    calc F (n - (k + 1)) x ≤ ∑ i ∈ C x e, F (n - k) (c x e i) := hFx
      _ ≤ ∑ i ∈ C x e, κ₀ * lam ^ k * w (c x e i) :=
          sum_le_sum fun i _ => ih (by omega) _
      _ = κ₀ * lam ^ k * ∑ i ∈ C x e, w (c x e i) := by rw [mul_sum]
      _ ≤ κ₀ * lam ^ k * (lam * w x) := mul_le_mul_of_nonneg_left (hw x e he) hK
      _ = κ₀ * lam ^ (k + 1) * w x := by ring

/-- The mode-1 (shared choice) max-plus/sum operator. -/
noncomputable def bellman (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty) (C : σ → ε → Finset ι)
    (c : σ → ε → ι → σ) (f : σ → ℝ) (x : σ) : ℝ :=
  (E x).sup' (hE x) fun e => ∑ i ∈ C x e, f (c x e i)

theorem bellman_mono (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty) (C : σ → ε → Finset ι)
    (c : σ → ε → ι → σ) {f g : σ → ℝ} (hfg : ∀ y, f y ≤ g y) (x : σ) :
    bellman E hE C c f x ≤ bellman E hE C c g x := by
  unfold bellman
  exact sup'_mono_fun fun e _ => sum_le_sum fun i _ => hfg _

theorem exists_bellman_eq (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty) (C : σ → ε → Finset ι)
    (c : σ → ε → ι → σ) (f : σ → ℝ) (x : σ) :
    ∃ e ∈ E x, bellman E hE C c f x = ∑ i ∈ C x e, f (c x e i) :=
  exists_mem_eq_sup' (hE x) _

/-- The certificate condition `(H w)(x) ≤ λ w(x)` for the explicit operator. -/
theorem bellman_le_iff (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty) (C : σ → ε → Finset ι)
    (c : σ → ε → ι → σ) (f : σ → ℝ) (x : σ) (b : ℝ) :
    bellman E hE C c f x ≤ b ↔ ∀ e ∈ E x, ∑ i ∈ C x e, f (c x e i) ≤ b :=
  sup'_le_iff _ _

/-- **Certificate-to-bound lemma** for the explicit operator: if
`V (k+1) = bellman (V k)`, `V 0 ≤ κ₀ w` and `bellman w ≤ λ w`, then `V k ≤ κ₀ λ^k w`.
Here `V k` is `F_{n-k}`. -/
theorem iterate_le (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty) (C : σ → ε → Finset ι)
    (c : σ → ε → ι → σ) (V : ℕ → σ → ℝ) (w : σ → ℝ) (κ₀ lam : ℝ) (hκ : 0 ≤ κ₀)
    (hlam : 0 ≤ lam) (hV : ∀ k x, V (k + 1) x = bellman E hE C c (V k) x)
    (h0 : ∀ x, V 0 x ≤ κ₀ * w x) (hw : ∀ x, bellman E hE C c w x ≤ lam * w x) :
    ∀ k x, V k x ≤ κ₀ * lam ^ k * w x := by
  intro k
  induction k with
  | zero => intro x; simpa using h0 x
  | succ k ih =>
    intro x
    have hK : 0 ≤ κ₀ * lam ^ k := mul_nonneg hκ (pow_nonneg hlam k)
    rw [hV]
    calc bellman E hE C c (V k) x ≤ bellman E hE C c (fun y => κ₀ * lam ^ k * w y) x :=
          bellman_mono E hE C c ih x
      _ ≤ κ₀ * lam ^ (k + 1) * w x := by
          rw [bellman_le_iff]
          intro e he
          rw [← mul_sum]
          have := (bellman_le_iff E hE C c w x _).1 (hw x) e he
          calc κ₀ * lam ^ k * ∑ i ∈ C x e, w (c x e i) ≤ κ₀ * lam ^ k * (lam * w x) :=
                mul_le_mul_of_nonneg_left this hK
            _ = κ₀ * lam ^ (k + 1) * w x := by ring

/-- **Shared vs per-row.** One choice shared by all rows `s ∈ S` is at most the sum of the
per-row maxima. -/
theorem sup'_sum_le_sum_sup' {ρ : Type*} (S : Finset ρ) (E : Finset ε) (hE : E.Nonempty)
    (f : ρ → ε → ℝ) :
    E.sup' hE (fun e => ∑ s ∈ S, f s e) ≤ ∑ s ∈ S, E.sup' hE (f s) :=
  sup'_le _ _ fun _ he => sum_le_sum fun s _ => le_sup' (f s) he

/-- The mode-0 (per-row) operator. Rows `s ∈ R x` each choose their own `e`, and row `s`
under choice `e` has children `C x s e`. -/
noncomputable def perRow {ρ : Type*} (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty)
    (R : σ → Finset ρ) (C : σ → ρ → ε → Finset ι) (c : σ → ρ → ε → ι → σ) (f : σ → ℝ)
    (x : σ) : ℝ :=
  ∑ s ∈ R x, (E x).sup' (hE x) fun e => ∑ i ∈ C x s e, f (c x s e i)

/-- The shared-choice operator with the same rows. -/
noncomputable def sharedRow {ρ : Type*} (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty)
    (R : σ → Finset ρ) (C : σ → ρ → ε → Finset ι) (c : σ → ρ → ε → ι → σ) (f : σ → ℝ)
    (x : σ) : ℝ :=
  (E x).sup' (hE x) fun e => ∑ s ∈ R x, ∑ i ∈ C x s e, f (c x s e i)

/-- **Mode 1 ≤ mode 0**: the shared operator is pointwise below the per-row operator. -/
theorem bellman_le_perRow {ρ : Type*} (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty)
    (R : σ → Finset ρ) (C : σ → ρ → ε → Finset ι) (c : σ → ρ → ε → ι → σ) (f : σ → ℝ)
    (x : σ) : sharedRow E hE R C c f x ≤ perRow E hE R C c f x :=
  sup'_sum_le_sum_sup' (R x) (E x) (hE x) _

/-- A mode-0 certificate `perRow w ≤ λ w` is also a mode-1 certificate. -/
theorem certificate_of_perRow {ρ : Type*} (E : σ → Finset ε) (hE : ∀ x, (E x).Nonempty)
    (R : σ → Finset ρ) (C : σ → ρ → ε → Finset ι) (c : σ → ρ → ε → ι → σ) (w : σ → ℝ)
    (lam : ℝ) (h : ∀ x, perRow E hE R C c w x ≤ lam * w x) :
    ∀ x, sharedRow E hE R C c w x ≤ lam * w x :=
  fun x => (bellman_le_perRow E hE R C c w x).trans (h x)

/-- **Reciprocity.** Let `A, B` be coprime and nonzero, with `A a ≡ 1 (mod B)` and
`B b ≡ 1 (mod A)`. Then `a/B + b/A − 1/(AB)` is an integer. -/
theorem reciprocity (A B a b : ℤ) (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B)
    (ha : A * a ≡ 1 [ZMOD B]) (hb : B * b ≡ 1 [ZMOD A]) :
    ∃ k : ℤ, (a : ℚ) / B + (b : ℚ) / A - 1 / ((A : ℚ) * B) = k := by
  have h1 : A ∣ A * a + B * b - 1 := by
    have := (Int.ModEq.dvd hb.symm)
    have h2 : A * a + B * b - 1 = (B * b - 1) + A * a := by ring
    rw [h2]; exact dvd_add this (dvd_mul_right A a)
  have h2 : B ∣ A * a + B * b - 1 := by
    have := (Int.ModEq.dvd ha.symm)
    have h3 : A * a + B * b - 1 = (A * a - 1) + B * b := by ring
    rw [h3]; exact dvd_add this (dvd_mul_right B b)
  obtain ⟨k, hk⟩ := hcop.mul_dvd h1 h2
  refine ⟨k, ?_⟩
  have hA' : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hB' : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hk' : ((A : ℚ) * a + B * b - 1) = A * B * k := by exact_mod_cast hk
  field_simp
  linear_combination hk'

/-- **Reciprocity, residue form.** For coprime positive naturals `A, B`:
`(A⁻¹ mod B)/B + (B⁻¹ mod A)/A − 1/(AB) ∈ ℤ`. Here `A⁻¹ mod B` is `((A : ZMod B)⁻¹).val`. -/
theorem reciprocity_zmod (A B : ℕ) (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B) :
    ∃ k : ℤ, (((A : ZMod B)⁻¹).val : ℚ) / B + (((B : ZMod A)⁻¹).val : ℚ) / A
      - 1 / ((A : ℚ) * B) = k := by
  have key : ∀ (P Q : ℕ), 0 < Q → Nat.Coprime P Q →
      (P : ℤ) * (((P : ZMod Q)⁻¹).val : ℤ) ≡ 1 [ZMOD Q] := by
    intro P Q hQ hPQ
    have : NeZero Q := ⟨hQ.ne'⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one P hPQ
  have := reciprocity A B (((A : ZMod B)⁻¹).val) (((B : ZMod A)⁻¹).val)
    (by exact_mod_cast hA.ne') (by exact_mod_cast hB.ne')
    (Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd_natCast_natCast] using hcop))
    (key A B hB hcop) (key B A hA hcop.symm)
  simpa using this

end CollatzConjecture.SharedFreshBitsCertificate
