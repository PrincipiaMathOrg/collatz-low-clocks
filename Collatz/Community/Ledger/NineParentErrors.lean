import Collatz.Community.Ledger.ForcedParentConflict

/-!
# Prediction of incoming parity from the target modulo nine

A true prediction multiplies the weight by 32768. A wrong prediction
leaves it unchanged. The finite inequality applies on any set of starts
separated modulo the full dyadic clock, with one initial unit residue.
-/

namespace CollatzConjecture.NineParentErrors

open Finset

/-- Select either, both, or neither of target residues 2 and 8 for an odd parent. -/
def pick (a : Fin 4) (y : ℕ) : Bool :=
  decide ((y = 2 ∧ a.val % 2 = 1) ∨ (y = 8 ∧ 2 ≤ a.val))

def gain (a : Fin 4) (y : ℕ) (b : Bool) : ℕ :=
  if pick a y = b then 32768 else 1

def weight (a : Fin 4) (r : ℕ) : ℕ :=
  match a.val with
  | 0 => 1
  | 1 => if r = 1 ∨ r = 7 then 3 else 2
  | 2 => if r = 7 then 1 else if r = 1 ∨ r = 4 then 2 else 3
  | _ => if r = 1 ∨ r = 2 then 465 else if r = 4 ∨ r = 7 then 265 else 351

def nxt (r : ℕ) (b : Bool) : ℕ := (5 * (if b then 3*r+1 else r)) % 9

def bit (x : ℕ) : Bool := decide (¬ Even x)

/-- Product along the actual shortcut orbit. -/
def score (a : Fin 4) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, x => gain a (shortcutStep x % 9) (bit x) * score a k (shortcutStep x)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem rows : ∀ a : Fin 4, ∀ r : Fin 9, r.val % 3 ≠ 0 →
    1 ≤ weight a r.val ∧ weight a r.val ≤ 465 ∧
    200 * (gain a (nxt r.val false) false * weight a (nxt r.val false) +
           gain a (nxt r.val true) true * weight a (nxt r.val true)) ≤
      (351 * 32768) * weight a r.val := by
  decide +kernel

private theorem step_mod (x : ℕ) : shortcutStep x % 9 = nxt (x%9) (bit x) := by
  have h1 : Nat.ModEq 9 (shortcutStep x) (5 * (2 * shortcutStep x)) := by
    rw [← mul_assoc]
    simpa only [one_mul] using
      (show Nat.ModEq 9 1 (5*2) by decide).mul_right (shortcutStep x)
  have hx : Nat.ModEq 9 x (x%9) := by simp only [Nat.ModEq, Nat.mod_mod]
  change Nat.ModEq 9 (shortcutStep x) (5 * (if bit x then 3*(x%9)+1 else x%9))
  apply h1.trans
  apply Nat.ModEq.mul_left 5
  by_cases he : Even x
  · have hm : 2 * shortcutStep x = x := by
      rw [shortcutStep, ite_eq_left he]
      have := Nat.even_iff.mp he
      omega
    have hb : bit x = false := by simp [bit, he]
    rw [hm, hb]
    exact hx
  · have hm : 2 * shortcutStep x = 3*x+1 := by
      rw [shortcutStep, ite_eq_right he]
      have : x%2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
      omega
    have hb : bit x = true := by simp [bit, he]
    rw [hm, hb]
    exact (hx.mul_left 3).add_right 1

private theorem bit_iff (x y : ℕ) (h : bit x = bit y) : Even x ↔ Even y := by
  by_cases hx : Even x <;> by_cases hy : Even y
  · exact iff_of_true hx hy
  · simp [bit, hx, hy] at h
  · simp [bit, hx, hy] at h
  · exact iff_of_false hx hy

/-- Multiplicity counts actual starts. Indices stay fixed as f advances. -/
theorem sum_bound (a : Fin 4) (k : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (r : ℕ)
    (hr : r < 9) (hu : r % 3 ≠ 0) (hf : ∀ i ∈ s, f i % 9 = r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, Nat.ModEq (2^k) (f i) (f j) → i = j) :
    200^k * (∑ i ∈ s, score a k (f i)) ≤ (351*32768)^k * weight a r := by
  induction k generalizing s f r with
  | zero =>
    have hc : s.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
      hd i hi j hj (by simp [Nat.ModEq, Nat.mod_one])
    have hw : 1 ≤ weight a r := (rows a ⟨r,hr⟩ hu).1
    simpa [score] using hc.trans hw
  | succ k ih =>
    have branch (b : Bool) (t : Finset ℕ) (ht : ∀ i ∈ t, i ∈ s ∧ bit (f i) = b) :
        200^k * (∑ i ∈ t, score a (k+1) (f i)) ≤
        (351*32768)^k * (gain a (nxt r b) b * weight a (nxt r b)) := by
      have hn : ∀ i ∈ t, shortcutStep (f i) % 9 = nxt r b := by
        intro i hi
        rw [step_mod, hf i (ht i hi).1, (ht i hi).2]
      have hr' : nxt r b < 9 := Nat.mod_lt _ (by decide)
      have hu' : nxt r b % 3 ≠ 0 := by
        cases b <;> simp [nxt] <;> omega
      have hz := ih t (fun i => shortcutStep (f i)) (nxt r b) hr' hu' hn (by
        intro i hi j hj hij
        have he := bit_iff (f i) (f j) ((ht i hi).2.trans (ht j hj).2.symm)
        apply hd i (ht i hi).1 j (ht j hj).1
        rw [pow_succ']
        exact ForcedParentConflict.lift_one ((by decide : Nat.Coprime 2 3).pow_left k)
          hij he)
      have heq : (∑ i ∈ t, score a (k+1) (f i)) =
          gain a (nxt r b) b * (∑ i ∈ t, score a k (shortcutStep (f i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [score, hn i hi, (ht i hi).2]
      rw [heq, mul_left_comm (200^k), mul_left_comm ((351*32768)^k)]
      exact Nat.mul_le_mul_left _ hz
    let P := fun i => bit (f i) = false
    have h0 := branch false (s.filter P) (fun i hi => Finset.mem_filter.mp hi)
    have h1 := branch true (s.filter (fun i => ¬ P i)) (by
      intro i hi
      obtain ⟨his,hb⟩ := Finset.mem_filter.mp hi
      exact ⟨his, by simpa [P] using hb⟩)
    have hs := Nat.add_le_add h0 h1
    rw [← mul_add, Finset.sum_filter_add_sum_filter_not, ← mul_add] at hs
    have hw := (rows a ⟨r,hr⟩ hu).2.2
    rw [pow_succ' 200, mul_assoc, pow_succ (351*32768), mul_assoc]
    apply le_trans (Nat.mul_le_mul_left 200 hs)
    rw [mul_left_comm 200]
    exact Nat.mul_le_mul_left _ hw

/-- A lower threshold on the number of correct predictions throughout
a finite set gives a cardinality bound for that set. -/
theorem card_bound (a : Fin 4) (k R : ℕ) (s : Finset ℕ) (r : ℕ)
    (hr : r < 9) (hu : r % 3 ≠ 0) (hf : ∀ i ∈ s, i % 9 = r)
    (hd : ∀ i ∈ s, ∀ j ∈ s, Nat.ModEq (2^k) i j → i = j)
    (hR : ∀ i ∈ s, 32768^R ≤ score a k i) :
    200^k * (s.card * 32768^R) ≤ (351*32768)^k * weight a r := by
  apply le_trans _ (sum_bound a k s id r hr hu hf hd)
  apply Nat.mul_le_mul_left
  simpa using Finset.sum_le_sum hR

end CollatzConjecture.NineParentErrors
