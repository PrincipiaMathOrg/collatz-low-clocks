import Mathlib

/-!
# Variable 3-power menu selector: definitions and conditional selector core

Formalizes the pinned selector statement (note n-555e1192e9) honestly:
the merge and exceptional predicates are defined here, and the selector
conclusion is proved from an explicit bad-count hypothesis.

What is NOT proved here (unproved inputs, named in the part summary):
* that the exceptional set for families `B_i(j) = 82 + 288 * (a_i + s_i * 3^j)`
  with `v2 (s_i) ≤ R` actually satisfies the bad-count hypothesis below
  (the dyadic density-zero input from the pinned note);
* the funded Row314 path that would consume a synchronous window.

So this is a conditional interface, not proof progress on its own.
-/

namespace CollatzConjecture.VariableMenuSelector

/-- The ordinary Collatz step. -/
def step (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

/-- Two starting values merge when their forward orbits meet. -/
def Merge (a b : ℕ) : Prop := ∃ m n, step^[m] a = step^[n] b

theorem merge_refl (a : ℕ) : Merge a a := ⟨0, 0, rfl⟩

theorem merge_symm {a b : ℕ} (h : Merge a b) : Merge b a := by
  obtain ⟨m, n, h⟩ := h
  exact ⟨n, m, h.symm⟩

theorem merge_step (a : ℕ) : Merge a (step a) :=
  ⟨1, 0, by simp⟩

theorem merge_trans {a b c : ℕ} (hab : Merge a b) (hbc : Merge b c) :
    Merge a c := by
  obtain ⟨m, n, h1⟩ := hab
  obtain ⟨p, q, h2⟩ := hbc
  rcases le_total n p with hnp | hpn
  · refine ⟨(p - n) + m, q, ?_⟩
    rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hnp]
    exact h2
  · refine ⟨m, (n - p) + q, ?_⟩
    rw [Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hpn]
    exact h1

/-- The residual-family parent value, with signed coefficients. -/
def Bval (a s : ℤ) (j : ℕ) : ℤ := 82 + 288 * (a + s * 3 ^ j)

/-- The parent value as a natural number (meaningful when `Bval` is positive). -/
def Bnat (a s : ℤ) (j : ℕ) : ℕ := (Bval a s j).toNat

theorem Bval_mod_288 (a s : ℤ) (j : ℕ) : Bval a s j % 288 = 82 := by
  unfold Bval
  omega

theorem Bval_mod_nine (a s : ℤ) (j : ℕ) : Bval a s j % 9 = 1 := by
  unfold Bval
  omega

theorem nine_mul_Bval_sub_one (a s : ℤ) (j : ℕ) :
    9 * Bval a s j - 1 = 737 + 2592 * (a + s * 3 ^ j) := by
  unfold Bval
  ring

/-- Index `j` is exceptional for the family when some member fails to merge
synchronously with its `9 * B - 1` partner. -/
def Bad {L : ℕ} (a s : Fin L → ℤ) (j : ℕ) : Prop :=
  ∃ i, ¬ Merge (Bnat (a i) (s i) j) (9 * Bnat (a i) (s i) j - 1)

/-- A synchronous window: every family member merges with its partner
at every index in `[J, J + K)`. -/
def SyncWindow {L : ℕ} (a s : Fin L → ℤ) (J K : ℕ) : Prop :=
  ∀ j, J ≤ j → j < J + K → ∀ i,
    Merge (Bnat (a i) (s i) j) (9 * Bnat (a i) (s i) j - 1)

theorem not_bad_iff {L : ℕ} {a s : Fin L → ℤ} {j : ℕ} :
    (¬ Bad a s j) ↔ ∀ i,
      Merge (Bnat (a i) (s i) j) (9 * Bnat (a i) (s i) j - 1) := by
  unfold Bad
  push_neg
  rfl

/-- Conditional selector core. If the exceptional indices below `K * T`
can be covered by a finset of card `< T`, then some block window of
length `K` is synchronous. The bad-count hypothesis is the explicit
unproved input; in the pinned note it is supposed to come from a dyadic
density-zero estimate using `v2 (s_i) ≤ R`, which is not proved here. -/
theorem exists_sync_window_of_bad_card_lt {L K T : ℕ} (a s : Fin L → ℤ)
    (badset : Finset ℕ)
    (hcover : ∀ j, j < K * T → Bad a s j → j ∈ badset)
    (hcard : badset.card < T) :
    ∃ J, SyncWindow a s J K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · exact ⟨0, by intro j hj1 hj2; omega⟩
  by_contra hcon
  push_neg at hcon
  -- Every block `[K * t, K * t + K)` contains an exceptional index.
  have hex : ∀ t : Fin T, ∃ j, K * (t : ℕ) ≤ j ∧ j < K * (t : ℕ) + K ∧
      Bad a s j := by
    intro t
    have ht := hcon (K * (t : ℕ))
    unfold SyncWindow at ht
    push_neg at ht
    obtain ⟨j, hj1, hj2, i, hi⟩ := ht
    exact ⟨j, hj1, hj2, i, hi⟩
  choose f hf1 hf2 hf3 using hex
  have hinj : Function.Injective f := by
    intro t₁ t₂ h
    by_contra hne
    rcases lt_trichotomy (t₁ : ℕ) (t₂ : ℕ) with hlt | heq | hgt
    · have h1 : f t₁ < K * (t₂ : ℕ) := by
        have := hf2 t₁
        have hle : K * (t₁ : ℕ) + K ≤ K * (t₂ : ℕ) := by
          have : (t₁ : ℕ) + 1 ≤ (t₂ : ℕ) := hlt
          calc K * (t₁ : ℕ) + K = K * ((t₁ : ℕ) + 1) := by ring
            _ ≤ K * (t₂ : ℕ) := Nat.mul_le_mul_left K this
        omega
      have h2 := hf1 t₂
      omega
    · exact hne (Fin.ext heq)
    · have h1 : f t₂ < K * (t₁ : ℕ) := by
        have := hf2 t₂
        have hle : K * (t₂ : ℕ) + K ≤ K * (t₁ : ℕ) := by
          have : (t₂ : ℕ) + 1 ≤ (t₁ : ℕ) := hgt
          calc K * (t₂ : ℕ) + K = K * ((t₂ : ℕ) + 1) := by ring
            _ ≤ K * (t₁ : ℕ) := Nat.mul_le_mul_left K this
        omega
      have h2 := hf1 t₁
      omega
  have hsub : Finset.image f Finset.univ ⊆ badset := by
    intro j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hj
    apply hcover
    · have h1 := hf2 t
      have h2 : K * (t : ℕ) + K ≤ K * T := by
        have ht : (t : ℕ) + 1 ≤ T := t.isLt
        calc K * (t : ℕ) + K = K * ((t : ℕ) + 1) := by ring
          _ ≤ K * T := Nat.mul_le_mul_left K ht
      omega
    · exact hf3 t
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at hle
  omega

end CollatzConjecture.VariableMenuSelector
