import Mathlib
import Collatz.Community.Ledger.TaoWalkCases
import Collatz.Community.Ledger.TaoPaths

/-! # Many block exits force many white landings (Tao, Lemma 7.9, block form)

Abstract setting: a predicate `good` on states; every non-good state `z` (column `≤ X₁`) lies in a
*block* `B z` of non-good states, all at rows `≤ L z`, and the block, its top row and its
non-goodness are the same for every point of the block. A step out of the block that does not
overshoot the row `L z + R` lands on a good state (the white collar of Tao's Lemma 7.4).

An *episode* is a stay in one block; it ends when the walk leaves the block, and it *ends well*
if the walk lands on a good state. By the overshoot bound, each episode ends badly with
probability at most `p = (R+1) 2^{-R}`, whatever its entry point; hence
`P(at least m episodes end, fewer than g end well) ≤ α^{-m} β^g` whenever
`α/β + α p ≤ 1` and `α, β ≥ 1` (`episodes_good`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical

section
variable (good : ℤ → ℤ → Prop) (B : ℤ → ℤ → ℤ → ℤ → Prop) (x y : ℤ)

/-- Completed episodes along a history. -/
noncomputable def Ep : List ℕ → ℕ
  | [] => 0
  | b :: h => Ep h + if ¬ good (pos x y h).1 (pos x y h).2 ∧
      ¬ B (pos x y h).1 (pos x y h).2 ((pos x y h).1 + 1) ((pos x y h).2 + b) then 1 else 0

/-- Episodes that end on a good state. -/
noncomputable def Ew : List ℕ → ℕ
  | [] => 0
  | b :: h => Ew h + if ¬ good (pos x y h).1 (pos x y h).2 ∧
      ¬ B (pos x y h).1 (pos x y h).2 ((pos x y h).1 + 1) ((pos x y h).2 + b) ∧
      good ((pos x y h).1 + 1) ((pos x y h).2 + b) then 1 else 0

end

/-- Exit payoff of an episode in a block with top row `Lz`. -/
noncomputable def exF (Lz : ℤ) (R : ℕ) (α β : ℝ) : ℕ → ℤ → ℤ → ℝ :=
  fun _ _ y => α / β + α * (if Lz + R < y then 1 else 0)

/-- Pending-episode potential. -/
noncomputable def psiE (good : ℤ → ℤ → Prop) (B : ℤ → ℤ → ℤ → ℤ → Prop) (L : ℤ → ℤ → ℤ) (R : ℕ)
    (α β : ℝ) (k : ℕ) (a c : ℤ) : ℝ :=
  if good a c then 1 else Srec (fun a' c' => ¬ B a c a' c') (exF (L a c) R α β) k a c

/-- Counting weight. -/
noncomputable def Aw (g : ℕ) (α β : ℝ) (e w : ℕ) : ℝ := if g ≤ w then 0 else α ^ e / β ^ w

lemma Aw_nonneg {g : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (e w : ℕ) : 0 ≤ Aw g α β e w := by
  unfold Aw; split_ifs; exacts [le_rfl, by positivity]

lemma Aw_le {g : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (e w : ℕ) : Aw g α β e w ≤ α ^ e := by
  unfold Aw; split_ifs
  · positivity
  · exact div_le_self (by positivity) (one_le_pow₀ hβ)

lemma Aw_good {g : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (e w : ℕ) :
    Aw g α β (e + 1) (w + 1) ≤ Aw g α β e w * (α / β) := by
  unfold Aw; split_ifs with h1 h2 h2
  · simp
  · positivity
  · omega
  · rw [pow_succ, pow_succ]; field_simp; exact le_rfl

lemma Aw_bad {g : ℕ} {α β : ℝ} (e w : ℕ) : Aw g α β (e + 1) w = Aw g α β e w * α := by
  unfold Aw; split_ifs
  · simp
  · rw [pow_succ]; ring

section
variable {good : ℤ → ℤ → Prop} {B : ℤ → ℤ → ℤ → ℤ → Prop} {L : ℤ → ℤ → ℤ} {R : ℕ} {X1 : ℤ}

theorem episodes_good (x y : ℤ) (hin : ∀ a c, a ≤ X1 → ¬ good a c → B a c a c)
    (hcons : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' →
      ¬ good a' c' ∧ B a' c' = B a c ∧ L a' c' = L a c)
    (htop : ∀ a c a' c', a ≤ X1 → ¬ good a c → B a c a' c' → c' ≤ L a c)
    (hexit : ∀ a c (b : ℕ), a < X1 → ¬ good a c → ¬ B a c (a + 1) (c + b) →
      c + b ≤ L a c + R → good (a + 1) (c + b))
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α / β + α * ((R + 1) * (1 / 2) ^ R) ≤ 1)
    (m g k : ℕ) (hk : x + k ≤ X1) :
    PE k (fun h => if m ≤ Ep good B x y h ∧ Ew good B x y h < g then 1 else 0) [] ≤
      (α⁻¹) ^ m * β ^ g := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hp0 : (0:ℝ) ≤ (R + 1) * (1 / 2) ^ R := by positivity
  have hab0 : 0 ≤ α / β := by positivity
  have hab1 : α / β ≤ 1 := by nlinarith
  set φ := psiE good B L R α β with hφ
  have hexF0 : ∀ Lz k a c, 0 ≤ exF Lz R α β k a c := fun Lz k a c => by
    unfold exF; split_ifs <;> positivity
  have hexF1 : ∀ Lz k a c, exF Lz R α β k a c ≤ α / β + α := fun Lz k a c => by
    unfold exF; split_ifs <;> linarith
  have phi_nonneg : ∀ k a c, 0 ≤ φ k a c := by
    intro k a c; rw [hφ]; unfold psiE; split_ifs
    · norm_num
    · exact (Srec_bounds _ (hexF0 _) (hexF1 _) k a c).1
  have phi_le : ∀ k a c, a ≤ X1 → φ k a c ≤ 1 := by
    intro k a c ha; rw [hφ]; unfold psiE; split_ifs with hg
    · exact le_rfl
    · have hlin := Srec_lin (fun a' c' => ¬ B a c a' c') (C := 1)
        (F := fun _ _ _ => (1:ℝ)) (G := fun _ _ y => if L a c + R < y then (1:ℝ) else 0)
        (fun _ _ _ => by simp) (fun _ _ y => by split_ifs <;> simp) (α / β) α k a c
      have hov := overshoot (fun a' c' => ¬ B a c a' c') (L := L a c)
        (fun a' c' h => htop a c a' c' ha hg (not_not.mp h)) R k a c
        (not_not.mpr (hin a c ha hg))
      have he : exF (L a c) R α β = fun k x y => α / β * (fun _ _ _ => (1:ℝ)) k x y +
          α * (fun _ _ y => if L a c + R < y then (1:ℝ) else 0) k x y := by
        funext k x y; simp [exF]
      rw [he, hlin, Srec_const]
      have : α * Srec (fun a' c' => ¬ B a c a' c')
          (fun _ _ y => if L a c + R < y then (1:ℝ) else 0) k a c ≤
          α * ((R + 1) * (1 / 2) ^ R) := mul_le_mul_of_nonneg_left hov hα0.le
      linarith
  have phi_ge : ∀ a c, α / β ≤ φ 0 a c := by
    intro a c; rw [hφ]; unfold psiE; split_ifs with hg
    · exact hab1
    · simp only [Srec, exF]; split_ifs <;> linarith
  set cc := (α⁻¹) ^ m * β ^ g with hcc
  have hcc0 : 0 ≤ cc := by positivity
  set I : List ℕ → ℝ := fun h => if m ≤ Ep good B x y h ∧ Ew good B x y h < g then 1 else 0
  have hI : ∀ h, |I h| ≤ 1 := fun h => by simp only [I]; split_ifs <;> simp
  set V : ℕ → List ℕ → ℝ := fun k h => cc * Aw g α β (Ep good B x y h) (Ew good B x y h) *
    φ k (pos x y h).1 (pos x y h).2 with hV
  have claim : ∀ (k : ℕ) (h : List ℕ), x + h.length + k ≤ X1 → PE k I h ≤ V k h := by
    intro k
    induction k with
    | zero =>
      intro h _
      rw [PE_zero]
      simp only [I, V]
      split_ifs with hc
      · obtain ⟨hm, hw⟩ := hc
        have hA : Aw g α β (Ep good B x y h) (Ew good B x y h) =
            α ^ (Ep good B x y h) / β ^ (Ew good B x y h) := by unfold Aw; rw [if_neg (by omega)]
        rw [hA]
        have hP : 1 ≤ (α⁻¹) ^ m * α ^ (Ep good B x y h) := by
          calc (1:ℝ) = (α⁻¹) ^ m * α ^ m := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]
            _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hα hm) (by positivity)
        have hQ : β ≤ β ^ g / β ^ (Ew good B x y h) := by
          rw [le_div_iff₀ (by positivity), ← pow_succ']
          exact pow_le_pow_right₀ hβ hw
        have hψ := phi_ge (pos x y h).1 (pos x y h).2
        calc (1:ℝ) ≤ 1 * β * (α / β) := by field_simp; linarith
          _ ≤ ((α⁻¹) ^ m * α ^ (Ep good B x y h)) * (β ^ g / β ^ (Ew good B x y h)) *
              φ 0 (pos x y h).1 (pos x y h).2 := by gcongr
          _ = _ := by rw [hcc]; ring
      · exact mul_nonneg (mul_nonneg hcc0 (Aw_nonneg hα0.le hβ0.le _ _)) (phi_nonneg _ _ _)
    | succ k ih =>
      intro h hlen
      rw [PE_succ]
      set a := (pos x y h).1 with ha
      set c := (pos x y h).2 with hc
      set e := Ep good B x y h
      set w := Ew good B x y h
      have haX : a ≤ X1 := by rw [ha]; simp only [pos]; omega
      have haX' : a < X1 := by rw [ha]; simp only [pos]; omega
      have haX1 : a + 1 ≤ X1 := by rw [ha]; simp only [pos]; omega
      have hpc : ∀ b, pos x y (b :: h) = (a + 1, c + b) := fun b => pos_cons x y b h
      have hEp : ∀ b, Ep good B x y (b :: h) = e +
          if ¬ good a c ∧ ¬ B a c (a + 1) (c + b) then 1 else 0 := fun b => rfl
      have hEw : ∀ b, Ew good B x y (b :: h) = w +
          if ¬ good a c ∧ ¬ B a c (a + 1) (c + b) ∧ good (a + 1) (c + b) then 1 else 0 :=
        fun b => rfl
      have hVb : ∀ b, 0 ≤ V k (b :: h) ∧ V k (b :: h) ≤ cc * α ^ (e + 1) := fun b => by
        simp only [V]
        have h1 := Aw_le (g := g) hα0.le hβ (Ep good B x y (b :: h)) (Ew good B x y (b :: h))
        have h2 : α ^ (Ep good B x y (b :: h)) ≤ α ^ (e + 1) :=
          pow_le_pow_right₀ hα (by rw [hEp]; split_ifs <;> omega)
        have h3 := phi_le k (pos x y (b :: h)).1 (pos x y (b :: h)).2
          (by rw [hpc]; exact haX1)
        have h4 := phi_nonneg k (pos x y (b :: h)).1 (pos x y (b :: h)).2
        have h5 := Aw_nonneg (g := g) hα0.le hβ0.le (Ep good B x y (b :: h)) (Ew good B x y (b :: h))
        refine ⟨by positivity, ?_⟩
        calc _ ≤ cc * α ^ (e + 1) * 1 := by gcongr; exact h1.trans h2
          _ = _ := by ring
      have hstep1 : Ex (fun b => PE k I (b :: h)) ≤ Ex (fun b => V k (b :: h)) :=
        Ex_mono (C := 1 + cc * α ^ (e + 1))
          (fun b => ih (b :: h) (by simp only [List.length_cons]; push_cast; omega))
          (fun b => (PE_abs_le hI _).trans (by have := hVb b; nlinarith))
          (fun b => by rw [abs_of_nonneg (hVb b).1]; linarith [(hVb b).2])
      refine hstep1.trans ?_
      have hA0 := Aw_nonneg (g := g) hα0.le hβ0.le e w
      by_cases hg : good a c
      · -- no episode in progress
        have hφ1 : φ (k + 1) a c = 1 := by rw [hφ]; unfold psiE; rw [if_pos hg]
        simp only [V]
        rw [← ha, ← hc, hφ1, mul_one]
        refine Ex_le_const (fun b => ?_) (fun b => ?_)
        · rw [hEp, hEw, if_neg (by tauto), if_neg (by tauto), Nat.add_zero, Nat.add_zero]
          calc _ ≤ cc * Aw g α β e w * 1 := mul_le_mul_of_nonneg_left
                (by rw [hpc]; exact phi_le _ _ _ haX1) (mul_nonneg hcc0 hA0)
            _ = _ := by ring
        · have := hVb b; simp only [V] at this
          rw [abs_of_nonneg this.1, abs_of_nonneg (mul_nonneg hcc0 hA0)]
          rw [hEp, hEw, if_neg (by tauto), if_neg (by tauto), Nat.add_zero, Nat.add_zero]
          calc _ ≤ cc * Aw g α β e w * 1 := mul_le_mul_of_nonneg_left
                (by rw [hpc]; exact phi_le _ _ _ haX1) (mul_nonneg hcc0 hA0)
            _ ≤ _ := by have := mul_nonneg hcc0 hA0; linarith
      · -- inside an episode
        have hφS : φ (k + 1) a c = Srec (fun a' c' => ¬ B a c a' c') (exF (L a c) R α β) (k + 1) a c := by
          rw [hφ]; unfold psiE; rw [if_neg hg]
        simp only [V]
        rw [← ha, ← hc, hφS, show Ep good B x y h = e from rfl, show Ew good B x y h = w from rfl]
        simp only [Srec]
        rw [mul_assoc, ← Ex_smul, ← Ex_smul]
        set S := Srec (fun a' c' => ¬ B a c a' c') (exF (L a c) R α β)
        have hSb : ∀ a' c', 0 ≤ S k a' c' ∧ S k a' c' ≤ α / β + α :=
          fun a' c' => Srec_bounds _ (hexF0 _) (hexF1 _) k a' c'
        have hD : 0 ≤ α / β + α := by positivity
        have hE0 : 0 ≤ cc * α ^ (e + 1) := by positivity
        refine Ex_mono (C := cc * α ^ (e + 1) * (1 + (α / β + α))) (fun b => ?_) (fun b => ?_)
          (fun b => ?_)
        · rw [hpc, hEp, hEw]
          simp only
          by_cases hB : B a c (a + 1) (c + b)
          · rw [if_neg (show ¬(¬good a c ∧ ¬B a c (a + 1) (c + b)) by tauto),
              if_neg (show ¬(¬good a c ∧ ¬B a c (a + 1) (c + b) ∧ good (a + 1) (c + b)) by tauto),
              Nat.add_zero, Nat.add_zero, if_neg (show ¬¬B a c (a + 1) (c + b) by tauto)]
            obtain ⟨hng, hBe, hLe⟩ := hcons a c (a + 1) (c + b) haX hg hB
            have : φ k (a + 1) (c + b) = S k (a + 1) (c + b) := by
              rw [hφ]; unfold psiE; rw [if_neg hng, hBe, hLe]
            rw [this]; apply le_of_eq; ring
          · rw [if_pos (show ¬B a c (a + 1) (c + b) from hB),
              if_pos (show ¬good a c ∧ ¬B a c (a + 1) (c + b) from ⟨hg, hB⟩)]
            by_cases hg' : good (a + 1) (c + b)
            · rw [if_pos (show ¬good a c ∧ ¬B a c (a + 1) (c + b) ∧ good (a + 1) (c + b) from
                ⟨hg, hB, hg'⟩)]
              have hψ : φ k (a + 1) (c + b) = 1 := by rw [hφ]; unfold psiE; rw [if_pos hg']
              rw [hψ, mul_one]
              have h1 := Aw_good (g := g) hα0.le hβ0 e w
              have h2 : α / β ≤ exF (L a c) R α β k (a + 1) (c + b) := by
                unfold exF; split_ifs <;> linarith
              calc cc * Aw g α β (e + 1) (w + 1) ≤ cc * (Aw g α β e w * (α / β)) :=
                    mul_le_mul_of_nonneg_left h1 hcc0
                _ ≤ cc * (Aw g α β e w * exF (L a c) R α β k (a + 1) (c + b)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA0) hcc0
            · rw [if_neg (show ¬(¬good a c ∧ ¬B a c (a + 1) (c + b) ∧ good (a + 1) (c + b)) by
                tauto), Nat.add_zero, Aw_bad]
              have hover : L a c + R < c + b := by
                by_contra hle; exact hg' (hexit a c b haX' hg hB (by omega))
              have h2 : exF (L a c) R α β k (a + 1) (c + b) = α / β + α := by
                unfold exF; rw [if_pos hover]; ring
              have h3 := phi_le k (a + 1) (c + b) haX1
              rw [h2]
              have h5 : 0 ≤ cc * (Aw g α β e w * α) := by positivity
              have h6 : 0 ≤ cc * (Aw g α β e w * (α / β)) := by positivity
              calc cc * (Aw g α β e w * α) * φ k (a + 1) (c + b) ≤ cc * (Aw g α β e w * α) * 1 :=
                    mul_le_mul_of_nonneg_left h3 h5
                _ ≤ cc * (Aw g α β e w * α) + cc * (Aw g α β e w * (α / β)) := by linarith
                _ = _ := by ring
        · have := hVb b; simp only [V] at this; rw [abs_of_nonneg this.1]
          calc _ ≤ cc * α ^ (e + 1) := this.2
            _ ≤ _ := le_mul_of_one_le_right hE0 (by linarith)
        · have hAe : Aw g α β e w ≤ α ^ (e + 1) := (Aw_le hα0.le hβ e w).trans
            (pow_le_pow_right₀ hα (by omega))
          have key : ∀ X : ℝ, 0 ≤ X → X ≤ α / β + α →
              |cc * (Aw g α β e w * X)| ≤ cc * α ^ (e + 1) * (1 + (α / β + α)) := by
            intro X hX0 hX1
            rw [abs_of_nonneg (mul_nonneg hcc0 (mul_nonneg hA0 hX0))]
            calc _ ≤ cc * (α ^ (e + 1) * (α / β + α)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hAe hX1 hX0 (by positivity)) hcc0
              _ ≤ _ := by nlinarith
          apply key
          · split_ifs
            first | exact hexF0 _ _ _ _ | exact (hSb _ _).1
            first | exact hexF0 _ _ _ _ | exact (hSb _ _).1
          · split_ifs
            first | exact hexF1 _ _ _ _ | exact (hSb _ _).2
            first | exact hexF1 _ _ _ _ | exact (hSb _ _).2
  have := claim k [] (by simpa using hk)
  refine this.trans ?_
  simp only [V]
  have hp : pos x y [] = (x, y) := by simp [pos]
  rw [hp]
  have hφx := phi_le k x y (by omega)
  have hφ0 := phi_nonneg k x y
  have hA : Aw g α β (Ep good B x y []) (Ew good B x y []) ≤ 1 := by
    unfold Aw; split_ifs <;> simp [Ep, Ew]
  calc cc * Aw g α β (Ep good B x y []) (Ew good B x y []) * φ k x y ≤ cc * 1 * 1 := by
        gcongr
    _ = _ := by rw [hcc]; ring

end

end CollatzConjecture.TaoWalk
