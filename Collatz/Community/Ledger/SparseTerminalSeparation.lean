import Collatz.Community.Ledger.SparseBalancedGate
namespace CollatzConjecture.SparseTerminalSeparation
open Function SparseReverseBlocks SparseMixedGate SparseBalancedGate

/-- Two residues equal modulo `2^n` meet on their progressions. -/
theorem meet {n v₀ v₀' : ℕ} (h : v₀ ≡ v₀' [MOD 2^n]) :
    ∃ j j', v₀ + 2^n*j = v₀' + 2^n*j' := by
  refine ⟨v₀'/2^n, v₀/2^n, ?_⟩
  have a := Nat.mod_add_div v₀ (2^n)
  have b := Nat.mod_add_div v₀' (2^n)
  unfold Nat.ModEq at h
  rw [h] at a
  linarith

/-- A progression step of size `3^m` is invisible modulo `3^e` when `e ≤ m`. -/
theorem shift {e m A j : ℕ} (hem : e ≤ m) : A + 3^m*j ≡ A [MOD 3^e] := by
  obtain ⟨c, hc⟩ := pow_dvd_pow 3 hem
  unfold Nat.ModEq
  rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

/-- Abstract separation: a deterministic map sending `v₀+2^n j` to `G (A+3^m j)` with `G`
injective cannot give two source classes, distinct modulo `3^e`, the same residue mod `2^n`. -/
theorem separate {F G : ℕ → ℕ} (hG : Injective G) {n m e A A' v₀ v₀' : ℕ} (hem : e ≤ m)
    (hk : ∀ j, F (v₀ + 2^n*j) = G (A + 3^m*j))
    (hk' : ∀ j, F (v₀' + 2^n*j) = G (A' + 3^m*j))
    (hv : v₀ ≡ v₀' [MOD 2^n]) : A ≡ A' [MOD 3^e] := by
  obtain ⟨j, j', eq⟩ := meet hv
  have same : A + 3^m*j = A' + 3^m*j' := hG (by rw [← hk, eq, hk'])
  have h1 : A + 3^m*j ≡ A [MOD 3^e] := shift hem
  have h2 : A' + 3^m*j' ≡ A' [MOD 3^e] := shift hem
  rw [same] at h1
  exact h1.symm.trans h2

theorem X_injective : Injective X := by
  intro x y h
  unfold X buyer at h
  omega

/-- The concrete form: progressions of `Link`s at a common clock `p+(q+4)` (common `e,q`)
separate source classes modulo `3^e` by their binary residues modulo `2^(p+(q+4))`. -/
theorem link_separate {p q m e A A' v₀ v₀' a a' : ℕ} (hem : e ≤ m)
    (hl : ∀ j, ∃ w, Link (A + 3^m*j) p q w (v₀ + 2^(p+(q+4))*j))
    (hl' : ∀ j, ∃ w, Link (A' + 3^m*j) p q w (v₀' + 2^(p+(q+4))*j))
    (ha : A ≡ a [MOD 3^e]) (ha' : A' ≡ a' [MOD 3^e]) (hne : ¬ a ≡ a' [MOD 3^e]) :
    ¬ v₀ ≡ v₀' [MOD 2^(p+(q+4))] := by
  intro hv
  let F : ℕ → ℕ := fun v => shortcutStep^[p+(q+4)] (9*buyer v - 1)
  have bridge (B v : ℕ) (h : ∀ j, ∃ w, Link (B + 3^m*j) p q w (v + 2^(p+(q+4))*j)) (j : ℕ) :
      F (v + 2^(p+(q+4))*j) = X (B + 3^m*j) := by
    obtain ⟨w, hw⟩ := h j
    exact hw.bridge
  exact hne (ha.symm.trans ((separate X_injective hem (bridge A v₀ hl)
    (bridge A' v₀' hl') hv).trans ha'))

/-- Finite-list form: on any source set separated modulo `3^e`, the terminal residues
`v₀ i mod 2^n` are pairwise distinct, so they fill exactly `s.card` classes mod `2^n`. -/
theorem residues_card {ι : Type*} [DecidableEq ι] (s : Finset ι) {F G : ℕ → ℕ}
    (hG : Injective G) {n m e : ℕ} (hem : e ≤ m) (A v₀ a : ι → ℕ)
    (hk : ∀ i ∈ s, ∀ j, F (v₀ i + 2^n*j) = G (A i + 3^m*j))
    (ha : ∀ i ∈ s, A i ≡ a i [MOD 3^e])
    (sep : ∀ i ∈ s, ∀ i' ∈ s, a i ≡ a i' [MOD 3^e] → i = i') :
    Set.InjOn (fun i => v₀ i % 2^n) s ∧ (s.image (fun i => v₀ i % 2^n)).card = s.card := by
  have inj : Set.InjOn (fun i => v₀ i % 2^n) s := by
    intro i hi i' hi' h
    exact sep i hi i' hi' ((ha i hi).symm.trans
      ((separate hG hem (hk i hi) (hk i' hi') h).trans (ha i' hi')))
  exact ⟨inj, Finset.card_image_of_injOn inj⟩

#print axioms separate
#print axioms link_separate
#print axioms residues_card
end CollatzConjecture.SparseTerminalSeparation
