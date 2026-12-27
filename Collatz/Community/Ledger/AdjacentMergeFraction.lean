import Mathlib
import Collatz.Community.Ledger.BalancedGapCylinder

/-!
# Adjacent starts that merge: an explicit fraction, and a finite criterion for density one

`Merges d x` says that the shortcut orbits of `x` and `x + d` agree at some common time.

* `merge_fraction`: at least `1476` of every `4096` consecutive starts have `Merges 1 x`, so more than
  36% of all adjacent pairs merge.
* `label_fraction`: for a set invariant under the shortcut map, `x` and `x + 1` carry the same label at
  least that often.
* `every_gap_positive`: for each `d`, the starts with `Merges d x` have positive lower density.
* `density_one_of_classes`: if the fraction of residues `r < 2^k` with `ClassMerges k r` gets
  arbitrarily close to `1`, then almost every adjacent pair merges, in natural density. The hypothesis
  is NOT proved here. It is the coupling statement (10) of the note n-11bdcbd5b3, pages 8-9.

Nothing here excludes a cycle or a divergent orbit.
-/

namespace CollatzConjecture.AdjacentMergeFraction

def Merges (d x : ℕ) : Prop := ∃ k, shortcutStep^[k] x = shortcutStep^[k] (x + d)

/-- The pair `r, r + 1` merges by time `k`, and so does the next pair of the class mod `2^k`. -/
def ClassMerges (k r : ℕ) : Prop :=
  shortcutStep^[k] r = shortcutStep^[k] (r + 1) ∧
    shortcutStep^[k] (r + 2 ^ k) = shortcutStep^[k] (r + 2 ^ k + 1)

theorem iterate_affine (k : ℕ) : ∀ r, ∃ a : ℕ, ∀ n,
    shortcutStep^[k] (2 ^ k * n + r) = 3 ^ a * n + shortcutStep^[k] r := by
  induction k with
  | zero => exact fun r => ⟨0, fun n => by simp⟩
  | succ k ih =>
    intro r
    rcases Nat.even_or_odd r with h | h
    · obtain ⟨a, ha⟩ := ih (shortcutStep r)
      refine ⟨a, fun n => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ha]
      congr 1
      have e : Even (2 ^ (k + 1) * n + r) := by
        rw [pow_succ]; exact (((even_two.mul_left _).mul_right n)).add h
      simp only [shortcutStep, if_pos h, if_pos e]
      obtain ⟨m, rfl⟩ := h
      rw [show 2 ^ (k + 1) * n + (m + m) = 2 * (2 ^ k * n + m) by ring,
        show m + m = 2 * m by ring, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
    · obtain ⟨a, ha⟩ := ih (shortcutStep r)
      refine ⟨a + 1, fun n => ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show 3 ^ (a + 1) * n = 3 ^ a * (3 * n) by ring, ← ha]
      congr 1
      have e : ¬ Even (2 ^ (k + 1) * n + r) := by
        rw [Nat.not_even_iff_odd, pow_succ]; exact (((even_two.mul_left _).mul_right n)).add_odd h
      simp only [shortcutStep, if_neg (Nat.not_even_iff_odd.mpr h), if_neg e]
      obtain ⟨m, rfl⟩ := h
      rw [show 3 * (2 ^ (k + 1) * n + (2 * m + 1)) + 1 = 2 * (2 ^ k * (3 * n) + (3 * m + 2)) by ring,
        show 3 * (2 * m + 1) + 1 = 2 * (3 * m + 2) by ring,
        Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]

theorem ClassMerges.merges {k r : ℕ} (h : ClassMerges k r) (n : ℕ) : Merges 1 (2 ^ k * n + r) := by
  obtain ⟨a, ha⟩ := iterate_affine k r
  obtain ⟨b, hb⟩ := iterate_affine k (r + 1)
  refine ⟨k, ?_⟩
  have h1 := h.1
  have h2 := h.2
  rw [show r + 2 ^ k = 2 ^ k * 1 + r by ring] at h2
  rw [add_assoc (2 ^ k * 1), ha, hb, h1] at h2
  have e : 3 ^ a = 3 ^ b := by omega
  rw [add_assoc (2 ^ k * n), ha, hb, h1, e]

open Classical in
/-- Counting whole residue classes. -/
theorem card_ge (Q : ℕ → Prop) (M : ℕ) (R : Finset ℕ) (hR : ∀ r ∈ R, r < M)
    (hQ : ∀ r ∈ R, ∀ n, Q (M * n + r)) (N : ℕ) :
    R.card * (N / M) ≤ ((Finset.range N).filter Q).card := by
  rw [← Finset.card_range (N / M), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => M * p.2 + p.1) ?_ ?_
  · rintro ⟨r, n⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h2 := Finset.mem_range.mp h2
    have h3 := hR r h1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hQ r h1 n⟩)
    have : M * (n + 1) ≤ M * (N / M) := Nat.mul_le_mul_left _ h2
    have := Nat.mul_div_le N M
    simp only at *
    nlinarith
  · rintro ⟨r, n⟩ hp ⟨r', n'⟩ hp' e
    have h1 := hR r (Finset.mem_product.mp hp).1
    have h2 := hR r' (Finset.mem_product.mp hp').1
    simp only at e
    have a : r = r' := by
      have := congrArg (· % M) e
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    subst a
    have : M * n = M * n' := by omega
    rw [Nat.eq_of_mul_eq_mul_left (by omega) this]

/-- A fast copy of the iterate, for the kernel. -/
def run : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => run k (cond (Nat.beq (x % 2) 0) (x / 2) ((3 * x + 1) / 2))

theorem run_eq (k : ℕ) : ∀ x, run k x = shortcutStep^[k] x := by
  induction k with
  | zero => exact fun x => rfl
  | succ k ih =>
    intro x
    rw [run, ih, Function.iterate_succ_apply]
    congr 1
    rcases Nat.even_or_odd x with h | h
    · simp [shortcutStep, h, Nat.even_iff.mp h]
    · simp [shortcutStep, Nat.not_even_iff_odd.mpr h, Nat.odd_iff.mp h]

def ok (r : ℕ) : Bool :=
  Nat.beq (run 12 r) (run 12 (r + 1)) && Nat.beq (run 12 (r + 4096)) (run 12 (r + 4097))

theorem ok_class {r : ℕ} (h : ok r = true) : ClassMerges 12 r := by
  simp only [ok, Bool.and_eq_true, run_eq] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem count_ok : Nat.count (fun r => ok r = true) 4096 = 1476 := by decide +kernel

open Classical in
/-- More than 36% of adjacent pairs merge. -/
theorem merge_fraction (N : ℕ) :
    1476 * (N / 4096) ≤ ((Finset.range N).filter (Merges 1)).card := by
  have := card_ge (Merges 1) 4096 ((Finset.range 4096).filter fun r => ok r = true)
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    (fun r hr n => (ok_class (Finset.mem_filter.mp hr).2).merges n) N
  rwa [← Nat.count_eq_card_filter_range, count_ok] at this

theorem Merges.label {d x : ℕ} (h : Merges d x) {P : ℕ → Prop}
    (hP : ∀ m, P m ↔ P (shortcutStep m)) : P x ↔ P (x + d) := by
  have it : ∀ k m, P m ↔ P (shortcutStep^[k] m) := fun k => by
    induction k with
    | zero => exact fun m => Iff.rfl
    | succ k ih => exact fun m => by rw [Function.iterate_succ_apply]; exact (hP m).trans (ih _)
  obtain ⟨k, hk⟩ := h
  rw [it k x, hk, ← it k]

open Classical in
theorem label_fraction (P : ℕ → Prop) (hP : ∀ m, P m ↔ P (shortcutStep m)) (N : ℕ) :
    1476 * (N / 4096) ≤ ((Finset.range N).filter fun x => P x ↔ P (x + 1)).card :=
  (merge_fraction N).trans (Finset.card_le_card fun x hx => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨a, b.label hP⟩)

open Classical in
/-- Every fixed gap merges for a positive proportion of starts. -/
theorem every_gap_positive (d : ℕ) : ∃ k : ℕ, ∀ N,
    N / 2 ^ k ≤ ((Finset.range N).filter (Merges d)).card := by
  obtain ⟨k, r, hr, h⟩ := BalancedGapCylinder.balancedGap d
  refine ⟨k, fun N => ?_⟩
  simpa using card_ge (Merges d) (2 ^ k) {r} (by simpa using hr)
    (fun s hs n => by rw [Finset.mem_singleton.mp hs]; exact ⟨k, h n⟩) N

open Classical in
/-- The finite criterion: near-full merging classes give merging in natural density one. -/
theorem density_one_of_classes
    (H : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      (1 - ε) * 2 ^ k ≤ (((Finset.range (2 ^ k)).filter (ClassMerges k)).card : ℝ))
    (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      (((Finset.range N).filter fun x => ¬ Merges 1 x).card : ℝ) ≤ ε * N := by
  obtain ⟨k, hk⟩ := H (ε / 2) (half_pos hε)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * 2 ^ k / ε)
  refine ⟨N0, fun N hN => ?_⟩
  set R := (Finset.range (2 ^ k)).filter (ClassMerges k)
  have c := card_ge (Merges 1) (2 ^ k) R
    (fun r hr => Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    (fun r hr n => (Finset.mem_filter.mp hr).2.merges n) N
  have s := Finset.card_filter_add_card_filter_not (s := Finset.range N) (Merges 1)
  rw [Finset.card_range] at s
  have R1 : R.card ≤ 2 ^ k := (Finset.card_filter_le _ _).trans (by simp)
  have d : N < 2 ^ k * (N / 2 ^ k + 1) := Nat.lt_mul_div_succ N (by positivity)
  have c' : (R.card : ℝ) * (N / 2 ^ k : ℕ) ≤ ((Finset.range N).filter (Merges 1)).card := by
    exact_mod_cast c
  have s' : (((Finset.range N).filter (Merges 1)).card : ℝ) +
      ((Finset.range N).filter fun x => ¬ Merges 1 x).card = N := by exact_mod_cast s
  have d' : (N : ℝ) < 2 ^ k * ((N / 2 ^ k : ℕ) + 1) := by exact_mod_cast d
  have q : (2 : ℝ) ^ k * (N / 2 ^ k : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2 ^ k)
  have e : 2 * 2 ^ k < ε * N := by
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    have := hN0.trans_le this
    rwa [div_lt_iff₀ hε, mul_comm (N : ℝ)] at this
  have m := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (N / 2 ^ k))
  have m2 := mul_le_mul_of_nonneg_left q (half_pos hε).le
  nlinarith

end CollatzConjecture.AdjacentMergeFraction
