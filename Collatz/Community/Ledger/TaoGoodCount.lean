import Mathlib
import Collatz.Community.Ledger.TaoWalkCases
import Collatz.Community.Ledger.TaoPaths

/-! # White visits control the damping (martingale step of Tao's §7, Case 3)

`ρ = 1 - (1 - e^{-λ})/4` is the expected damping at a white test point. Along any walk,
`E ∏ w ≤ ρ^{g₀} + P(fewer than g₀ white test points visited)` (`good_count`, `Qrec_good_count`):
the walk's damping is converted into a counting problem for white visits. -/

namespace CollatzConjecture.TaoWalk
open Real

section
variable (W : ℤ → ℤ → Prop) (x y : ℤ)

open Classical in
/-- Number of white test points visited along the history `h` (newest first). -/
noncomputable def Gc : List ℕ → ℕ
  | [] => 0
  | _ :: h => Gc h + if W ((pos x y h).1 + 1) ((pos x y h).2 + 3) then 1 else 0

open Classical in
/-- **Damping vs. white visits.** -/
theorem good_count {lam : ℝ} (hlam : 0 ≤ lam) (g0 : ℕ) : ∀ k (h : List ℕ),
    Vrec nxH (fun h b => wt W lam (pos x y h).1 (pos x y h).2 b) (fun _ => 1) k h ≤
      (1 - (1 - exp (-lam)) / 4) ^ (g0 - Gc W x y h) +
        PE k (fun h => if Gc W x y h < g0 then 1 else 0) h := by
  set ρ := 1 - (1 - exp (-lam)) / 4 with hρ
  have he : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith [exp_pos (-lam)]
  have hρ1 : ρ ≤ 1 := by rw [hρ]; linarith
  have hI : ∀ h : List ℕ, |(if Gc W x y h < g0 then (1:ℝ) else 0)| ≤ 1 := fun h => by
    split_ifs <;> simp
  intro k
  induction k with
  | zero =>
    intro h
    rw [Vrec_zero, PE_zero]
    by_cases hc : Gc W x y h < g0
    · rw [if_pos hc]; have := pow_nonneg hρ0 (g0 - Gc W x y h); linarith
    · rw [if_neg hc, show g0 - Gc W x y h = 0 by omega, pow_zero]; norm_num
  | succ k ih =>
    intro h
    rw [Vrec_succ, PE_succ]
    set p := pos x y h
    set δ : ℕ := if W (p.1 + 1) (p.2 + 3) then 1 else 0 with hδ
    have hG : ∀ b, Gc W x y (b :: h) = Gc W x y h + δ := fun b => rfl
    set e' := g0 - (Gc W x y h + δ)
    have hw0 := wt_nonneg W lam p.1 p.2
    have hw1 := wt_le_one W hlam p.1 p.2
    have hP : ∀ b, |PE k (fun h => if Gc W x y h < g0 then 1 else 0) (b :: h)| ≤ 1 :=
      fun b => PE_abs_le hI _
    have hP0 : ∀ b, 0 ≤ PE k (fun h => if Gc W x y h < g0 then 1 else 0) (b :: h) :=
      fun b => PE_nonneg (fun h => by split_ifs <;> norm_num) _
    have hstep : ∀ b, wt W lam p.1 p.2 b * Vrec nxH (fun h b => wt W lam (pos x y h).1
        (pos x y h).2 b) (fun _ => 1) k (b :: h) ≤ ρ ^ e' * wt W lam p.1 p.2 b +
          PE k (fun h => if Gc W x y h < g0 then 1 else 0) (b :: h) := fun b => by
      have := ih (b :: h); rw [hG] at this
      calc _ ≤ wt W lam p.1 p.2 b * (ρ ^ e' + PE k (fun h => if Gc W x y h < g0 then 1 else 0)
            (b :: h)) := mul_le_mul_of_nonneg_left this (hw0 b)
        _ ≤ _ := by
          rw [mul_add, mul_comm]
          have := mul_le_of_le_one_left (hP0 b) (hw1 b)
          linarith
    have hpe : |ρ ^ e'| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hρ0 _)]; exact pow_le_one₀ hρ0 hρ1
    have hA : ∀ b, |ρ ^ e' * wt W lam p.1 p.2 b| ≤ 1 := fun b => by
      rw [abs_mul, abs_of_nonneg (hw0 b)]
      exact mul_le_one₀ hpe (hw0 b) (hw1 b)
    have hVb : ∀ b, |wt W lam p.1 p.2 b * Vrec nxH (fun h b => wt W lam (pos x y h).1
        (pos x y h).2 b) (fun _ => 1) k (b :: h)| ≤ 1 := fun b => by
      have hv := Vrec_abs_le (nx := nxH) (w := fun h b => wt W lam (pos x y h).1 (pos x y h).2 b)
        (g := fun _ => (1:ℝ)) (Cw := 1) (C := 1) (fun _ _ => wt_nonneg _ _ _ _ _)
        (fun _ _ => wt_le_one _ hlam _ _ _) (fun _ => by norm_num) k (b :: h)
      rw [one_pow, one_mul] at hv
      rw [abs_mul, abs_of_nonneg (hw0 b)]
      exact mul_le_one₀ (hw1 b) (abs_nonneg _) hv
    calc _ ≤ Ex (fun b => ρ ^ e' * wt W lam p.1 p.2 b +
          PE k (fun h => if Gc W x y h < g0 then 1 else 0) (b :: h)) :=
          Ex_mono (C := 2) hstep (fun b => (hVb b).trans (by norm_num)) (fun b =>
            (abs_add_le _ _).trans (by linarith [hA b, hP b]))
      _ = ρ ^ e' * Ex (wt W lam p.1 p.2) +
          Ex (fun b => PE k (fun h => if Gc W x y h < g0 then 1 else 0) (b :: h)) := by
          rw [Ex_add hA hP, Ex_smul]
      _ ≤ _ := by
          have key : ρ ^ e' * Ex (wt W lam p.1 p.2) ≤ ρ ^ (g0 - Gc W x y h) := by
            by_cases hW : W (p.1 + 1) (p.2 + 3)
            · rw [Ex_wt_white W lam hW, ← hρ]
              have hδ1 : δ = 1 := by rw [hδ, if_pos hW]
              by_cases hc : Gc W x y h < g0
              · rw [show e' = g0 - Gc W x y h - 1 by simp only [e', hδ1]; omega, ← pow_succ,
                  show g0 - Gc W x y h - 1 + 1 = g0 - Gc W x y h by omega]
              · rw [show e' = 0 by simp only [e', hδ1]; omega,
                  show g0 - Gc W x y h = 0 by omega, pow_zero, one_mul]; exact hρ1
            · have hδ0 : δ = 0 := by rw [hδ, if_neg hW]
              have : wt W lam p.1 p.2 = fun _ => 1 := by
                funext b; unfold wt; rw [if_neg (by tauto)]
              rw [this, Ex_const, mul_one, show e' = g0 - Gc W x y h by simp only [e', hδ0]; omega]
          linarith

/-- **`E ∏ w ≤ ρ^{g₀} + P(fewer than g₀ white visits)`.** -/
theorem Qrec_good_count {lam : ℝ} (hlam : 0 ≤ lam) (g0 k : ℕ) :
    Qrec (wt W lam) (fun _ _ => 1) k x y ≤ (1 - (1 - exp (-lam)) / 4) ^ g0 +
      PE k (fun h => by classical exact if Gc W x y h < g0 then 1 else 0) [] := by
  classical
  rw [Qrec_eq_hist]
  have := good_count W x y hlam g0 k []
  simpa [Gc] using this

end

end CollatzConjecture.TaoWalk
