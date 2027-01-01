import Mathlib
import Collatz.Community.Ledger.TaoExitTime
import Collatz.Community.Ledger.TaoPaths

/-! # Crossing times in path space (input to Tao, Lemma 7.10)

`pS t h` is the height gained in the first `t` steps of the history `h` (newest first), and
`Cross L y t h` says the walk started at height `y` first exceeds `L` at step `t`. Since the
column advances by one per step, *where* the walk crosses is decided by *when* it crosses.
* `cross_prob`: `P(cross at step t+2) ≤ 8/√(2t+2)` (from `exit_time_le`), on any horizon `K`.
* `cross_union`: `P(cross at a step of T) ≤ Σ_{t ∈ T} 8/√(2t+2)`. -/

namespace CollatzConjecture.TaoWalk
open Real Classical

/-- `PE` only sees histories of exactly `k` more steps. -/
lemma PE_congr_len : ∀ {k : ℕ} {F G : List ℕ → ℝ} {h : List ℕ},
    (∀ l : List ℕ, l.length = k → F (l ++ h) = G (l ++ h)) → PE k F h = PE k G h := by
  intro k
  induction k with
  | zero => intro F G h hFG; rw [PE_zero, PE_zero]; simpa using hFG [] rfl
  | succ k ih =>
    intro F G h hFG
    rw [PE_succ, PE_succ]; congr 1; funext b
    exact ih (fun l hl => by
      have := hFG (l ++ [b]) (by simp [hl]); simpa using this)

lemma PE_old {k : ℕ} {F : List ℕ → ℝ} {h : List ℕ} {c : ℝ}
    (hF : ∀ l : List ℕ, l.length = k → F (l ++ h) = c) : PE k F h = c := by
  rw [PE_congr_len (G := fun _ => c) (fun l hl => hF l hl), PE_const]

/-- Height gained in the first `t` steps. -/
def pS (t : ℕ) (h : List ℕ) : ℕ := (h.drop (h.length - t)).sum

lemma pS_app (l h : List ℕ) {t : ℕ} (ht : t ≤ h.length) : pS t (l ++ h) = pS t h := by
  unfold pS
  rw [List.length_append, show l.length + h.length - t = l.length + (h.length - t) by omega,
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]

lemma pS_len (h : List ℕ) : pS h.length h = h.sum := by simp [pS]

lemma pS_cons (b : ℕ) (h : List ℕ) : pS h.length (b :: h) = h.sum := by
  simp [pS]

/-- The walk from height `y` first exceeds `L` at step `t`. -/
def Cross (L y : ℤ) (t : ℕ) (h : List ℕ) : Prop := y + pS (t - 1) h ≤ L ∧ L < y + pS t h

theorem cross_prob (L y : ℤ) (t K : ℕ) (hK : t + 2 ≤ K) :
    PE K (fun h => if Cross L y (t + 2) h then 1 else 0) [] ≤ 8 / sqrt (2 * t + 2) := by
  set G : List ℕ → ℝ := fun h => if Cross L y (t + 2) h then 1 else 0
  rw [show K = (t + 2) + (K - (t + 2)) by omega, PE_add]
  rw [PE_congr_len (G := G) (fun l hl => by
    rw [List.append_nil]
    refine PE_old (fun l' hl' => ?_)
    refine if_congr ?_ rfl rfl
    unfold Cross
    rw [pS_app l' l (by omega), pS_app l' l (by omega)])]
  rw [show t + 2 = (t + 1) + 1 by omega, PE_add]
  rw [PE_congr_len (G := fun h => if y + (h.sum : ℤ) ≤ L then
      Ex (fun b : ℕ => if L < y + (h.sum : ℤ) + b then (1:ℝ) else 0) else 0) (fun l hl => by
    rw [List.append_nil, show (1 : ℕ) = 0 + 1 from rfl, PE_succ]
    simp only [PE_zero]
    have e1 : ∀ b, pS (t + 2 - 1) (b :: l) = l.sum := fun b => by
      rw [show t + 2 - 1 = l.length by omega, pS_cons]
    have e2 : ∀ b, pS (t + 2) (b :: l) = b + l.sum := fun b => by
      rw [show t + 2 = (b :: l).length by simp [hl], pS_len]; simp
    split_ifs with h1
    · congr 1; funext b
      refine if_congr ?_ rfl rfl
      unfold Cross; rw [e1, e2, Nat.cast_add]
      constructor
      · rintro ⟨-, h⟩; linarith
      · intro h; exact ⟨h1, by linarith⟩
    · rw [show (fun b => G (b :: l)) = fun _ => (0:ℝ) from funext fun b => by
        simp only [G]; rw [if_neg]; unfold Cross; rw [e1]; exact fun hc => h1 hc.1]
      exact Ex_const 0)]
  have hx := exit_time_le L t 0 y
  rw [Qrec_eq_hist] at hx
  unfold PE
  convert hx using 2
  funext h
  simp [pos]

theorem cross_union (L y : ℤ) (T : Finset ℕ) (K : ℕ) (hK : ∀ t ∈ T, t + 2 ≤ K) :
    PE K (fun h => if ∃ t ∈ T, Cross L y (t + 2) h then 1 else 0) [] ≤
      ∑ t ∈ T, 8 / sqrt (2 * t + 2) := by
  have hb : ∀ t (h : List ℕ), |(if Cross L y (t + 2) h then (1:ℝ) else 0)| ≤ 1 := fun t h => by
    split_ifs <;> simp
  calc _ ≤ PE K (fun h => ∑ t ∈ T, if Cross L y (t + 2) h then (1:ℝ) else 0) [] := by
        refine PE_mono (C := T.card + 1) (fun h => ?_) (fun h => ?_) (fun h => ?_) []
        · split_ifs <;> simp; positivity
        · rw [abs_of_nonneg (Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num)]
          calc _ ≤ ∑ t ∈ T, (1:ℝ) := Finset.sum_le_sum fun t _ => by split_ifs <;> norm_num
            _ ≤ _ := by simp
        · split_ifs with h1
          · obtain ⟨t, ht, hc⟩ := h1
            calc (1:ℝ) = if Cross L y (t + 2) h then 1 else 0 := by rw [if_pos hc]
              _ ≤ _ := Finset.single_le_sum (f := fun t => if Cross L y (t + 2) h then (1:ℝ) else 0)
                  (fun t _ => by split_ifs <;> norm_num) ht
          · exact Finset.sum_nonneg fun t _ => by split_ifs <;> norm_num
    _ = ∑ t ∈ T, PE K (fun h => if Cross L y (t + 2) h then 1 else 0) [] :=
        PE_sum T (fun t h => hb t h) K []
    _ ≤ _ := Finset.sum_le_sum fun t ht => cross_prob L y t K (hK t ht)

end CollatzConjecture.TaoWalk
