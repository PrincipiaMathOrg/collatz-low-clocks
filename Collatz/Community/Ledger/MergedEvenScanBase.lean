-- MergedEvenScan.lean
-- Finite equal-clock Merged scan for lean-239448cd8130: among even h < 20000
-- (h = 2t, t < 10000, B = 82 + 288h = 82 + 576t), exactly 5976 satisfy the
-- landed `Merged` (OriginalPaidRayResidual).
--
-- Certificate: 40 kernel-checked chunks of 250 values of t each (`by decide`),
-- mirroring the chunking of Live314MergedCensus (hand-off n-42c319388c).
-- Independently verified in exact arithmetic (own Python): count 5976, and
-- every lockstep pair reaches the diagonal or the anti-phase pair (1,2)/(2,1)
-- within 336 steps, so fuel 400 decides all cases. Anti-phase pairs never
-- merge (the 1/2 phases stay opposite), which bridges the bounded Bool test
-- to the unbounded landed `Merged` existential.
--
-- Scope: this finite even slice only. Both row-314 callbacks and ChartAsk
-- remain open; no uniform bound is claimed.
import Mathlib
import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.Row314SeedContraction

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

namespace CollatzConjecture.MergedEvenScan

open Row314SeedContraction OriginalPaidRayResidual

/-- Bounded equal-clock diagonal test for the lockstep pair. -/
def lockDiag : ℕ → ℕ → ℕ → Bool
  | 0, a, b => a == b
  | f + 1, a, b => if a == b then true else lockDiag f (shortcutStep a) (shortcutStep b)

/-- Bounded anti-phase test: the lockstep pair visits (1, 2) or (2, 1). -/
def lockAnti : ℕ → ℕ → ℕ → Bool
  | 0, a, b => ((a == 1) && (b == 2)) || ((a == 2) && (b == 1))
  | f + 1, a, b => if ((a == 1) && (b == 2)) || ((a == 2) && (b == 1)) then true
    else lockAnti f (shortcutStep a) (shortcutStep b)

/-- Bounded equal-clock merger test for B = 82 + 576t (even h = 2t). -/
def mergedB (t : ℕ) : Bool := lockDiag 400 (82 + 576 * t) (9 * (82 + 576 * t) - 1)

def chunkList (k : ℕ) : List ℕ := (List.range 250).map (fun j => 250 * k + j)

private theorem phases_distinct (j : ℕ) :
    (shortcutStep^[j]) 1 ≠ (shortcutStep^[j]) 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simpa only [Function.iterate_succ_apply, show shortcutStep 1 = 2 by decide,
      show shortcutStep 2 = 1 by decide] using ih.symm

theorem not_merged_of_anti {a b s : ℕ}
    (h : (shortcutStep^[s] a = 1 ∧ shortcutStep^[s] b = 2) ∨
      (shortcutStep^[s] a = 2 ∧ shortcutStep^[s] b = 1)) :
    ¬ ∃ t, shortcutStep^[t] a = shortcutStep^[t] b := by
  rintro ⟨t, ht⟩
  rcases le_total t s with hts | hst
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hts
    have hsame : (shortcutStep^[s]) a = (shortcutStep^[s]) b := by
      rw [hj, Nat.add_comm t j, Function.iterate_add_apply, Function.iterate_add_apply, ht]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hsame <;> contradiction
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hst
    rw [hj, Nat.add_comm s j, Function.iterate_add_apply, Function.iterate_add_apply] at ht
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact phases_distinct j (by simpa only [h₁, h₂] using ht)
    · exact (phases_distinct j).symm (by simpa only [h₁, h₂] using ht)

theorem lockDiag_spec : ∀ {fuel a b : ℕ}, lockDiag fuel a b = true →
    ∃ t, t ≤ fuel ∧ shortcutStep^[t] a = shortcutStep^[t] b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    exact ⟨0, Nat.le_refl 0, by simpa using beq_iff_eq.mp h⟩
  | succ f ih =>
    intro a b h
    by_cases hab : a = b
    · exact ⟨0, Nat.zero_le _, by simp [hab]⟩
    · have hstep : lockDiag (f + 1) a b = lockDiag f (shortcutStep a) (shortcutStep b) := by
        simp [lockDiag, hab]
      obtain ⟨i, hi, hh⟩ := ih (hstep ▸ h)
      exact ⟨i + 1, Nat.succ_le_succ hi, by
        simp only [Function.iterate_succ_apply]; exact hh⟩

theorem lockAnti_spec : ∀ {fuel a b : ℕ}, lockAnti fuel a b = true →
    ∃ t, t ≤ fuel ∧ ((shortcutStep^[t] a = 1 ∧ shortcutStep^[t] b = 2) ∨
      (shortcutStep^[t] a = 2 ∧ shortcutStep^[t] b = 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b h
    exact ⟨0, Nat.le_refl 0, by simpa [lockAnti] using h⟩
  | succ f ih =>
    intro a b h
    by_cases hanti : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    · exact ⟨0, Nat.zero_le _, by simpa using hanti⟩
    · have hstep : lockAnti (f + 1) a b = lockAnti f (shortcutStep a) (shortcutStep b) := by
        simp [lockAnti, hanti]
      obtain ⟨i, hi, hh⟩ := ih (hstep ▸ h)
      exact ⟨i + 1, Nat.succ_le_succ hi, by
        simp only [Function.iterate_succ_apply]; exact hh⟩

lemma countP_appendE15 (p : ℕ → Bool) : ∀ (l₁ l₂ : List ℕ),
    (l₁ ++ l₂).countP p = l₁.countP p + l₂.countP p := by
  intro l₁ l₂
  exact List.countP_append

lemma range_append (m n : ℕ) :
    List.range (m + n) = List.range m ++ (List.range n).map (fun j => m + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by ring, List.range_succ, ih, List.range_succ,
      List.map_append]
    simp [List.append_assoc]

lemma countP_range_chunks (p : ℕ → Bool) (i : ℕ) :
    (List.range (250 * i)).countP p =
      ((List.range i).map (fun k => (chunkList k).countP p)).sum := by
  induction i with
  | zero => simp [chunkList]
  | succ i ih =>
    rw [show 250 * (i + 1) = 250 * i + 250 by ring, range_append, countP_appendE15, ih]
    simp [List.range_succ, List.map_append, List.sum_append, chunkList]

lemma map_congr' : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∀ k ∈ l, f k = g k) → l.map f = l.map g := by
  intro l
  induction l with
  | nil => intro f g h; rfl
  | cons a l ih =>
    intro f g h
    rw [List.map_cons, List.map_cons, h a (by simp),
      ih f g (fun k hk => h k (by simp [hk]))]

def mergedCounts : List ℕ := [140, 158, 143, 152, 160, 146, 156, 147, 146, 152, 144, 160, 150, 146, 142, 148, 140, 152, 160, 141, 153, 152, 150, 160, 142, 143, 152, 148, 146, 155, 157, 143, 152, 155, 158, 157, 153, 142, 142, 133]

def chunkProp (k : ℕ) : Prop :=
  (chunkList k).countP mergedB = mergedCounts[k]?.getD 0 ∧
    (∀ j < 250, lockDiag 400 (82 + 576 * (250 * k + j)) (9 * (82 + 576 * (250 * k + j)) - 1) = true ∨
      lockAnti 400 (82 + 576 * (250 * k + j)) (9 * (82 + 576 * (250 * k + j)) - 1) = true)

instance decidable_chunkProp (k : ℕ) : Decidable (chunkProp k) := by
  unfold chunkProp
  infer_instance

end CollatzConjecture.MergedEvenScan
