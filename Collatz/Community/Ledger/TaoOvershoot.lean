import Mathlib
import Collatz.Community.Ledger.TaoCrossTime

/-! # Overshoot at the first crossing, in path space

`Over L y₀ d h`: the walk from height `y₀` first exceeds `L` at some step and then lands above
`L + d`. For `y₀ ≤ L`, `P(Over) ≤ (2d+4) 2^{-d}` on every horizon (`over_prob`): the walk visits
each level at most once (steps are `≥ 2`), and from level `L - r` the jump overshoots by more
than `d` with probability `(r+d+1) 2^{-(r+d)}`; the potential
`U(r) = Σ_{i ≤ r} (i+d+1) 2^{-(i+d)}` is a supersolution. -/

namespace CollatzConjecture.TaoWalk
open Real Classical

/-- Overshoot weights. -/
noncomputable def gO (d i : ℕ) : ℝ := ((i : ℝ) + d + 1) * (1 / 2) ^ (i + d)

/-- Overshoot potential. -/
noncomputable def UO (d : ℕ) (r : ℤ) : ℝ := ∑ i ∈ Finset.range (r + 1).toNat, gO d i

lemma gO_nonneg (d i : ℕ) : 0 ≤ gO d i := by unfold gO; positivity

lemma UO_nonneg (d : ℕ) (r : ℤ) : 0 ≤ UO d r := Finset.sum_nonneg fun i _ => gO_nonneg d i

lemma UO_mono (d : ℕ) {r r' : ℤ} (h : r ≤ r') : UO d r ≤ UO d r' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Int.toNat_le_toNat (by omega)))
    (fun i _ _ => gO_nonneg d i)

lemma UO_le (d : ℕ) (r : ℤ) : UO d r ≤ (2 * d + 4) * (1 / 2) ^ d := by
  unfold UO gO
  set N := (r + 1).toNat
  have e : ∀ i : ℕ, ((i : ℝ) + d + 1) * (1 / 2) ^ (i + d) =
      (1 / 2) ^ d * (((i : ℝ) + 1) * (1 / 2) ^ i + d * (1 / 2) ^ i) := fun i => by
    rw [pow_add]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_tail_le N
  have h2 : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le N
  have : (0:ℝ) ≤ d := by positivity
  calc (1 / 2 : ℝ) ^ d * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * (1 / 2) ^ i +
        d * ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i) ≤ (1 / 2) ^ d * (4 + d * 2) := by gcongr
    _ = _ := by ring

lemma UO_succ (d : ℕ) (r : ℕ) : UO d r = UO d ((r : ℤ) - 1) + gO d r := by
  unfold UO
  rw [show ((r : ℤ) + 1).toNat = r + 1 by omega, show ((r : ℤ) - 1 + 1).toNat = r by omega,
    Finset.sum_range_succ]

lemma Ex_two {f g : ℕ → ℝ} (h : ∀ b, 2 ≤ b → f b = g b) : Ex f = Ex g := by
  unfold Ex; congr 1; funext b
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> simp [pas_zero, pas_one]
  · rw [h b hb]

lemma UO_step (d r : ℕ) :
    Ex (fun b : ℕ => if r < b then (if r + d < b then (1:ℝ) else 0) else UO d ((r : ℤ) - b)) ≤
      UO d r := by
  set f := fun b : ℕ => if r < b then (if r + d < b then (1:ℝ) else 0) else UO d ((r : ℤ) - b)
  set f' := fun b : ℕ => if b < 2 then 0 else f b
  have hU := UO_le d
  have hU0 := UO_nonneg d
  have e : Ex f = Ex f' := Ex_two (fun b hb => by simp only [f']; rw [if_neg (by omega)])
  rw [e]
  have hbd : ∀ b, |f' b| ≤ 1 + (2 * d + 4) * (1 / 2) ^ d := fun b => by
    simp only [f', f]
    have := hU0 ((r : ℤ) - b); have := hU ((r : ℤ) - b)
    have : (0:ℝ) ≤ (2 * d + 4) * (1 / 2) ^ d := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  calc Ex f' ≤ Ex (fun b : ℕ => (if r + d < b then (1:ℝ) else 0) + UO d ((r : ℤ) - 2)) := by
        refine Ex_mono (C := 2 + 2 * ((2 * d + 4) * (1 / 2) ^ d)) (fun b => ?_)
          (fun b => (hbd b).trans (by have : (0:ℝ) ≤ (2 * d + 4) * (1 / 2) ^ d := by positivity
                                      linarith)) (fun b => ?_)
        · simp only [f', f]
          have h0 := hU0 ((r : ℤ) - 2)
          split_ifs with h1 h2 h3 h3 <;> first | linarith |
            (have := UO_mono d (show (r : ℤ) - b ≤ (r : ℤ) - 2 by omega); linarith)
        · have h0 := hU0 ((r : ℤ) - 2); have h1 := hU ((r : ℤ) - 2)
          rw [abs_le]; constructor <;> split_ifs <;> linarith
    _ = gO d r + UO d ((r : ℤ) - 2) := by
        rw [Ex_add (C := 1) (D := |UO d ((r : ℤ) - 2)|) (fun b => by split_ifs <;> simp)
          (fun b => le_rfl), Ex_const, Ex_tail]
        unfold gO; push_cast; ring_nf
    _ ≤ _ := by
        rw [UO_succ d r]
        have := UO_mono d (show (r : ℤ) - 2 ≤ (r : ℤ) - 1 by omega)
        linarith

/-- The first crossing of `L` overshoots `L + d`. -/
def Over (L y0 : ℤ) (d : ℕ) (h : List ℕ) : Prop :=
  ∃ s, 1 ≤ s ∧ s ≤ h.length ∧ y0 + pS (s - 1) h ≤ L ∧ L + d < y0 + pS s h

lemma pS_cons_le (b : ℕ) (h : List ℕ) {s : ℕ} (hs : s ≤ h.length) : pS s (b :: h) = pS s h := by
  have := pS_app [b] h hs; simpa using this

lemma pS_mono (h : List ℕ) {s s' : ℕ} (hs : s ≤ s') : pS s h ≤ pS s' h := by
  unfold pS
  set n := h.length - s'
  set m := h.length - s
  have hnm : n ≤ m := by omega
  have : h.drop n = (h.drop n).take (m - n) ++ h.drop m := by
    conv_lhs => rw [← List.take_append_drop (m - n) (h.drop n)]
    rw [List.drop_drop]; congr 2; omega
  rw [this, List.sum_append]; omega

lemma pS_le_sum (h : List ℕ) (s : ℕ) : pS s h ≤ h.sum := by
  have := pS_mono h (show s ≤ s + h.length by omega)
  unfold pS at this ⊢
  rw [show h.length - (s + h.length) = 0 by omega, List.drop_zero] at this
  exact this

lemma over_cons (L y0 : ℤ) (d b : ℕ) (h : List ℕ) :
    Over L y0 d (b :: h) ↔ Over L y0 d h ∨ (y0 + h.sum ≤ L ∧ L + d < y0 + h.sum + b) := by
  have e1 : pS h.length (b :: h) = h.sum := pS_cons b h
  have e2 : pS (h.length + 1) (b :: h) = h.sum + b := by
    rw [show h.length + 1 = (b :: h).length by simp, pS_len]; simp [add_comm]
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    simp only [List.length_cons] at h2
    rcases Nat.lt_or_ge s (h.length + 1) with hs | hs
    · left
      refine ⟨s, h1, by omega, ?_, ?_⟩
      · rwa [pS_cons_le b h (by omega)] at h3
      · rwa [pS_cons_le b h (by omega)] at h4
    · right
      have : s = h.length + 1 := by omega
      subst this
      rw [show h.length + 1 - 1 = h.length by omega, e1] at h3
      rw [e2, Nat.cast_add] at h4
      exact ⟨h3, by linarith⟩
  · rintro (⟨s, h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · refine ⟨s, h1, by simp; omega, ?_, ?_⟩
      · rwa [pS_cons_le b h (by omega)]
      · rwa [pS_cons_le b h (by omega)]
    · refine ⟨h.length + 1, by omega, by simp, ?_, ?_⟩
      · rw [show h.length + 1 - 1 = h.length by omega, e1]; exact h3
      · rw [e2, Nat.cast_add]; linarith

lemma not_over_of (L y0 : ℤ) (d : ℕ) (h : List ℕ) (hc : y0 + h.sum ≤ L) : ¬ Over L y0 d h := by
  rintro ⟨s, -, -, -, h4⟩
  have := pS_le_sum h s
  have : (pS s h : ℤ) ≤ h.sum := by exact_mod_cast this
  omega

theorem over_prob (L y0 : ℤ) (hy : y0 ≤ L) (d K : ℕ) :
    PE K (fun h => if Over L y0 d h then 1 else 0) [] ≤ (2 * d + 4) * (1 / 2) ^ d := by
  set I : List ℕ → ℝ := fun h => if Over L y0 d h then 1 else 0
  set V : List ℕ → ℝ := fun h => if L < y0 + h.sum then I h else UO d (L - y0 - h.sum)
  have hB : (0:ℝ) ≤ (2 * d + 4) * (1 / 2) ^ d := by positivity
  have hI : ∀ h, |I h| ≤ 1 := fun h => by simp only [I]; split_ifs <;> simp
  have hV : ∀ h, |V h| ≤ 1 + (2 * d + 4) * (1 / 2) ^ d := fun h => by
    simp only [V]
    split_ifs
    · linarith [hI h]
    · rw [abs_of_nonneg (UO_nonneg _ _)]; linarith [UO_le d (L - y0 - h.sum)]
  have claim : ∀ k h, PE k I h ≤ V h := by
    intro k
    induction k with
    | zero =>
      intro h; rw [PE_zero]; simp only [V]
      split_ifs with hc
      · exact le_rfl
      · simp only [I]; rw [if_neg (not_over_of L y0 d h (by omega))]; exact UO_nonneg _ _
    | succ k ih =>
      intro h; rw [PE_succ]
      refine (Ex_mono (C := 1 + (2 * d + 4) * (1 / 2) ^ d) (fun b => ih (b :: h))
        (fun b => (PE_abs_le hI _).trans (by linarith)) (fun b => hV (b :: h))).trans ?_
      by_cases hc : L < y0 + h.sum
      · have : (fun b => V (b :: h)) = fun _ => I h := by
          funext b; simp only [V, I]
          rw [if_pos (by simp only [List.sum_cons, Nat.cast_add]; omega)]
          refine if_congr ?_ rfl rfl
          rw [over_cons]; constructor
          · rintro (h1 | ⟨h1, -⟩); exacts [h1, absurd h1 (by omega)]
          · exact Or.inl
        rw [this, Ex_const]; simp only [V]; rw [if_pos hc]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = L - y0 - h.sum := ⟨(L - y0 - h.sum).toNat, by omega⟩
        have : (fun b => V (b :: h)) = fun b : ℕ => if r < b then (if r + d < b then (1:ℝ) else 0)
            else UO d ((r : ℤ) - b) := by
          funext b; simp only [V, I, List.sum_cons, Nat.cast_add]
          by_cases hb : r < b
          · rw [if_pos (by omega), if_pos hb]
            refine if_congr ?_ rfl rfl
            rw [over_cons]; constructor
            · rintro (h1 | ⟨-, h1⟩)
              · exact absurd h1 (not_over_of L y0 d h (by omega))
              · omega
            · intro h1; right; exact ⟨by omega, by omega⟩
          · rw [if_neg (by omega), if_neg hb]; congr 1; omega
        rw [this]
        refine (UO_step d r).trans (le_of_eq ?_)
        simp only [V]; rw [if_neg hc, hr]
  refine (claim K []).trans ?_
  simp only [V, List.sum_nil, Nat.cast_zero, add_zero]
  rw [if_neg (by omega)]
  exact UO_le d _

end CollatzConjecture.TaoWalk
