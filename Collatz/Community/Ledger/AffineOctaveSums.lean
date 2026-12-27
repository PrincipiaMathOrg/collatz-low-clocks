import Collatz.Community.Ledger.HartFinalTransfer

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Cumulative transfer for arbitrary affine disagreements

Based on Matthew Hart, A square-root test for every affine pair,
n-68676185e9 Part II, and the community's #501 formalization.
We adapt proofs from HartChargeSum (Pandoro332), HartLeafWindowSum
(Pandoro336), HartOctaveExplicit (Pandoro338), HartFinalTransfer
(Pandoro341) by @mali's coordinator, as indicated in the text.

* mace_transfer. Charge each test to a short backward interval, using a
  summable convolution in place of a maximum over a proportional window.
* mace_prefix. For every finitely defective binary label g and every
  pair P, Q with distinct normalizations, the sum of adjacent change
  rates is at most B plus W times the sum of unsigned discrepancy rates
  over the very same octaves, for every cutoff. No decay hypothesis.
* mace_adj and mace_unsigned. By AffineCriterionBasin the discrepancy
  rates cannot be summable if each colour has positive upper density.

No claim of a divergent sum for a constant colouring or of Collatz.
-/

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Retain the test number in each local octave price. Index 0 and
index 1 share the same loss. Later tests pay by using a smaller
failure probability in Hart's two-arm estimate. -/
noncomputable def macePrice (ε : ℝ) (i : ℕ) := ε * 1024^(i-1)

lemma mace_fac (ε lam M : ℝ) (i : ℕ) :
    macePrice ε i * qfac (lam/1024) M i = ε * qfac lam M i := by
  cases i with
  | zero => simp [macePrice,qfac]
  | succ i =>
    simp only [macePrice,Nat.add_sub_cancel,qfac,div_pow]
    have t : (1024:ℝ)^i ≠ 0 := by positivity
    rw [← mul_div_assoc,← mul_div_assoc]
    congr 1
    field_simp

lemma mace_fail (lam M : ℝ) (n : ℕ) (h : 0 < lam) (u : 1 ≤ M) :
    (lam/1024)^n * (2 * EV0Const) / M ≤ lam^n * (2 * EV0Const) / M := by
  have := EV0Const_nonneg
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith : lam/1024 ≤ lam) n)
      (by positivity)) (by linarith)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

set_option maxHeartbeats 1400000 in
/-- Local version of HartChargeSum, Pandoro332 (#501 L5d).
Each test uses its own lower octave and its own price. -/
theorem mace_charge {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {u : ℤ}
    (hu : 0 < u) (huo : Odd u) {h₁ h₂ B : ℕ} (hh₁ : h₁ ≤ B) (hh₂ : h₂ ≤ B) (c₁ c₂ : ℤ)
    (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B)
    {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + B) ^ 2 ≤ T₀) (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ (lam/1024) / 2)
    (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n lo L : ℕ) (l₀ : ℕ → ℕ) (l₁ : ℕ)
    (hbig : ∀ z ∈ Finset.Ico lo (lo + L), ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₁ * z + c₁ ∧
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₂ * z + c₂)
    (hW0 : ∀ i ≤ n, ∀ j ∈ band B T₀ M i, (3 : ℝ) ^ j * u ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ band B T₀ M (i + 1),
      (3 : ℝ) ^ j * u * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ i ≤ n, ∀ l, l₀ i ≤ l → l ≤ l₁ → (octChanges g l : ℝ) ≤ macePrice ε i * 2 ^ l)
    (hlow : ∀ i ≤ n, ∀ j ∈ band B T₀ M i,
      2 ^ l₀ i + E + 1 ≤ vfl ((u : ℝ) * lo / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ i ≤ n, ∀ j ∈ band B T₀ M i,
      3 * vfl ((u : ℝ) * (lo + L : ℕ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    (((Finset.Ico lo (lo + L)).filter
        (fun z : ℕ => g (u * 3 ^ h₁ * z + c₁).toNat ≠ g (u * 3 ^ h₂ * z + c₂).toNat)).card : ℝ) ≤
      ((L : ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * (lam ^ n * (2 * EV0Const) / M) +
      ∑ i ∈ Finset.range (n + 1), ((band B T₀ M i).card : ℝ) * ((siteTypes E).card : ℝ) *
        (8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) := by
  have hT0pos : 0 < T₀ := by
    have : 1 ≤ (1 + B) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hcc := charge_card (M := M) hdef hu hh₁ hh₂ c₁ c₂ hT0pos hME n lo L hbig
  have hcc' := (Nat.cast_le (α := ℝ)).mpr hcc
  push_cast at hcc'
  refine hcc'.trans (add_le_add ?_ ?_)
  · have hodd3 : ∀ h : ℕ, Odd (u * 3 ^ h) := fun h => huo.mul (Odd.pow (by decide))
    have hb₁ : |((h₁ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₁
    have hb₂ : |((h₂ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₂
    refine le_trans (sample_fail_card (hodd3 h₁) (hodd3 h₂) c₁ c₂ (h₁ : ℝ) (h₂ : ℝ) hC₀ hρ hT₀ hb₁ hb₂
      hc₁ hc₂ (show 0 < lam/1024 by positivity) hθ hM1 hM n (32 ^ n * T₀) le_rfl lo L) ?_
    exact mul_le_mul_of_nonneg_left (mace_fail lam M n hlam hM1) (by positivity)
  · refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set t := 32 ^ i * T₀ with ht
    set K : ℝ := 8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * 2 ^ t) with hK
    have hterm : ∀ j ∈ band B T₀ M i, ∀ τ ∈ siteTypes E,
        (((Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ t) j + τ.2.1 - τ.2.2))).card : ℝ) ≤ K := by
      intro j hj τ hτ
      obtain ⟨hf1, hf3, ho, hs⟩ := siteTypes_bounds hτ
      set α : ℝ := (3 : ℝ) ^ j * u / 2 ^ t with hαdef
      have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have h3j : (1 : ℝ) ≤ (3 : ℝ) ^ j * u := by
        have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h2t : (0 : ℝ) < 2 ^ t := by positivity
      have hα : 0 < α := by positivity
      have hα1 : α ≤ 1 := by rw [hαdef, div_le_one h2t]; exact hW0 i hin j hj
      have hinv : 1 / α = 2 ^ t / ((3 : ℝ) ^ j * u) := by rw [hαdef]; field_simp
      have hinv_le : 1 / α ≤ 2 ^ t := by
        rw [hinv, div_le_iff₀ (by linarith)]
        nlinarith
      have hfilt : (Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ t) j + τ.2.1 - τ.2.2)) =
          (Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * ⌊α * z⌋₊ + τ.2.1 - τ.2.2)) := by
        apply Finset.filter_congr
        intro z _
        rw [vfl_eq_floor (u : ℝ) z t j]
      have hlow' : 2 ^ l₀ i + E + 1 ≤ ⌊α * lo⌋₊ := by
        have := hlow i hin j hj
        rwa [vfl_eq_floor (u : ℝ) lo t j] at this
      have hhigh' : 3 * ⌊α * (lo + L : ℕ)⌋₊ + 2 * E + 1 < 2 ^ (l₁ + 1) := by
        have := hhigh i hin j hj
        rwa [vfl_eq_floor (u : ℝ) (lo + L) t j] at this
      have hWi : ∀ i', i = i' + 1 → (2 : ℝ) ^ (32 ^ i' * T₀) ≤ 1 / α := by
        intro i' hi'
        subst hi'
        have h1 := hW i' (by omega) j hj
        rw [hinv, le_div_iff₀ (by linarith)]
        linarith
      have hPw := prevFail_window huo hh₁ hh₂ c₁ c₂ hc₁ hc₂ hC₀ hρ hT₀ (show 0 < lam/1024 by positivity) hθ hM1 hM i hα hα1
        hWi
      rw [hfilt]
      have hb := term_bound g (fun z => PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z)
        hα hf1 hf3 ho hs (show 0 ≤ macePrice ε i by unfold macePrice; positivity)
        (hoct i hin) hlow' hhigh' hPw
      refine hb.trans ?_
      have hq := qfac_nonneg (M := M) hlam (by linarith) i
      have e : 2 * macePrice ε i * (3 * α * (lo + L : ℕ) + 2 * E + 1) *
          (4 * qfac (lam/1024) M i / α) =
          8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * (1 / α)) := by
        rw [mul_assoc 8 ε, ← mace_fac ε lam M i]
        field_simp
        ring
      rw [e, hK]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (2 * (E : ℝ) + 1) * (1 / α) ≤ (2 * E + 1) * 2 ^ t :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      linarith
    calc _ ≤ ∑ j ∈ band B T₀ M i, ∑ τ ∈ siteTypes E, K :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun τ hτ => hterm j hj τ hτ
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- One local leaf. Adapted from HartLeafWindowSum by Pandoro336. -/
theorem mace_leaf {P₁ Q₁ : AffineForm} (G : LeafGroupingGuarantee P₁ Q₁) {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) (J X k : ℕ)
    {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hθ : rhoConst ^ (31 * T₀) ≤ (lam/1024) / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n : ℕ) (l₀ : ℕ → ℕ) (l₁ : ℕ)
    (hbig : ∀ z ∈ Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)),
      ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ ∧
        (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁)
    (hW0 : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M (i + 1),
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ i ≤ n, ∀ l, l₀ i ≤ l → l ≤ l₁ → (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ macePrice ε i * 2 ^ l)
    (hlow : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      2 ^ l₀ i + E + 1 ≤ HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) : ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      3 * HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
            ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    (((Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1))).filter
        (fun z : ℕ => g ((G.leaf J k).eval₀ G.w J z).toNat ≠
          g ((G.leaf J k).eval₁ G.w J z).toNat)).card : ℝ) ≤
      (((2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1 : ℕ) :
          ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M) +
      ∑ i ∈ Finset.range (n + 1),
        ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
        ((HartTransfer.Charge.siteTypes E).card : ℝ) *
        (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
          (3 * ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
            (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
              ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) := by
  have hwpos : 0 < G.w := by have := G.hw_odd; omega
  have hu : (0 : ℤ) < (G.w : ℤ) ^ J := by positivity
  have huo : Odd ((G.w : ℤ) ^ J) := by
    have hw : Odd (G.w : ℤ) := by
      rw [Int.odd_iff]
      have := G.hw_odd
      omega
    exact hw.pow
  obtain ⟨he₀, he₁, -, -, hc₀, hc₁⟩ := G.leaf_coeff J k
  have hc₀' : |((G.leaf J k).c₀ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
    rw [← Int.cast_abs]; exact_mod_cast hc₀
  have hc₁' : |((G.leaf J k).c₁ : ℝ)| ≤ 2 ^ (G.C₂ * (1 + J)) := by
    rw [← Int.cast_abs]; exact_mod_cast hc₁
  simp only [eval₀_eq_slope, eval₁_eq_slope]
  exact mace_charge hdef hu huo he₀ he₁ _ _ hc₀' hc₁' hC₀ hρ hT₀
    hlam hθ hM1 hM hME hε n _ _ l₀ l₁ hbig hW0 hW hoct hlow hhigh

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/- Sum over the surviving leaves with a price depending on the test.
Adapted from HartLeafWindowSum by Pandoro336. -/
set_option maxHeartbeats 1500000 in
theorem mace_arm {P₁ Q₁ : AffineForm} (G : LeafGroupingGuarantee P₁ Q₁) {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {J : ℕ} (hJ : 1 ≤ J)
    (X : ℕ) {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hθ : rhoConst ^ (31 * T₀) ≤ (lam/1024) / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n : ℕ) (l₀ : ℕ → ℕ) (l₁ : ℕ)
    (hbig : ∀ k ∈ G.leafKeys J, ∀ z ∈ Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
        (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1)),
      ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₀ * z + (G.leaf J k).c₀ ∧
        (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤
          (G.w : ℤ) ^ J * 3 ^ (G.leaf J k).e₁ * z + (G.leaf J k).c₁)
    (hW0 : ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M (i + 1),
      (3 : ℝ) ^ j * (((G.w : ℤ) ^ J : ℤ) : ℝ) * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ i ≤ n, ∀ l, l₀ i ≤ l → l ≤ l₁ → (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ macePrice ε i * 2 ^ l)
    (hlow : ∀ k ∈ G.leafKeys J, ∀ i ≤ n, ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      2 ^ l₀ i + E + 1 ≤ HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) : ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ k ∈ G.leafKeys J, ∀ i ≤ n,
      ∀ j ∈ HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i,
      3 * HartTransfer.Charge.vfl ((((G.w : ℤ) ^ J : ℤ) : ℝ) *
        ((X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
          (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) - X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1) :
            ℕ) : ℝ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    let H := G.M₀ ^ J * 2 ^ (G.L₁ * J)
    let arm₀ := fun x : ℕ => (G.leaf J (x % H)).eval₀ G.w J (G.leafParam J x)
    let arm₁ := fun x : ℕ => (G.leaf J (x % H)).eval₁ G.w J (G.leafParam J x)
    (((Finset.Ico X (2 * X)).filter (fun x => (G.leaf J (x % H)).merged = false ∧
        g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₀ x : ℝ) ∧ (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ (arm₁ x : ℝ) ∧ (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card : ℝ) ≤
      (G.C_surv * G.η ^ J * X + 2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ)) *
          (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M +
            ∑ i ∈ Finset.range (n + 1),
              ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
              ((HartTransfer.Charge.siteTypes E).card : ℝ) *
              (48 * ε * HartTransfer.ChargeSum.qfac lam M i)) +
        ((G.leafKeys J).card : ℝ) *
          (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M) +
            ∑ i ∈ Finset.range (n + 1),
              ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
              ((HartTransfer.Charge.siteTypes E).card : ℝ) *
              (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀)))) := by
  intro H arm₀ arm₁
  set a : ℝ := lam ^ n * (2 * HartTransfer.Sample.EV0Const) / M with ha
  set f : ℕ → ℝ := fun i => ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
    ((HartTransfer.Charge.siteTypes E).card : ℝ) * (8 * ε * HartTransfer.ChargeSum.qfac lam M i)
    with hf
  set d : ℕ → ℝ := fun i => (2 * E + 1) * 2 ^ (32 ^ i * T₀) with hd
  set F₁ : ℝ := a + ∑ i ∈ Finset.range (n + 1),
      ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
      ((HartTransfer.Charge.siteTypes E).card : ℝ) * (48 * ε * HartTransfer.ChargeSum.qfac lam M i)
    with hF₁
  set F₂ : ℝ := 2 * 2 ^ (32 ^ n * T₀) * a + ∑ i ∈ Finset.range (n + 1),
      ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
      ((HartTransfer.Charge.siteTypes E).card : ℝ) *
      (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀)))
    with hF₂
  have hM0 : (0 : ℝ) < M := by linarith
  have ha0 : 0 ≤ a := by
    have := HartTransfer.ChargeSum.EV0Const_nonneg
    rw [ha]; positivity
  have hf0 : ∀ i, 0 ≤ f i := by
    intro i
    have := HartTransfer.ChargeSum.qfac_nonneg hlam hM0 i
    rw [hf]; positivity
  have hF₁0 : 0 ≤ F₁ := by
    rw [hF₁]
    refine add_nonneg ha0 (Finset.sum_nonneg fun i _ => ?_)
    have := HartTransfer.ChargeSum.qfac_nonneg hlam hM0 i
    positivity
  -- the bridge, cast to ℝ
  have h1 := G.arm_card_le_leaf_windows g J X
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  push_cast at h1'
  refine h1'.trans ?_
  -- per-leaf bound
  have hleaf : ∀ k ∈ G.leafKeys J,
      (((Finset.Ico (X / (G.M₀ ^ J * 2 ^ G.leafBits J k))
          (X / (G.M₀ ^ J * 2 ^ G.leafBits J k) +
            (2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
              X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1))).filter (fun z : ℕ =>
        g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₀ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₀ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₁ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₁ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card : ℝ) ≤
        ((2 * X / (G.M₀ ^ J * 2 ^ G.leafBits J k) -
          X / (G.M₀ ^ J * 2 ^ G.leafBits J k) + 1 : ℕ) : ℝ) * F₁ + F₂ := by
    intro k hk
    set N := G.M₀ ^ J * 2 ^ G.leafBits J k with hN
    set L := 2 * X / N - X / N + 1 with hL
    have hsub : ((Finset.Ico (X / N) (X / N + L)).filter (fun z : ℕ =>
        g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₀ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₀ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J) ∧
        ((X : ℝ) / G.A ^ J ≤ ((G.leaf J k).eval₁ G.w J z : ℝ) ∧
          ((G.leaf J k).eval₁ G.w J z : ℝ) ≤ 2 * (X : ℝ) * G.A ^ J))).card ≤
        ((Finset.Ico (X / N) (X / N + L)).filter (fun z : ℕ =>
          g ((G.leaf J k).eval₀ G.w J z).toNat ≠ g ((G.leaf J k).eval₁ G.w J z).toNat)).card := by
      refine Finset.card_le_card fun z hz => ?_
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.1⟩
    have hsub' := (Nat.cast_le (α := ℝ)).mpr hsub
    refine hsub'.trans ((mace_leaf G hdef J X k hC₀ hρ hT₀ hlam hθ hM1 hM hME hε n l₀ l₁
      (hbig k hk) hW0 hW hoct (hlow k hk) (hhigh k hk)).trans ?_)
    have hloL : ((X / N + L : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast window_lo_add_le X N
    have hsum : ∑ i ∈ Finset.range (n + 1),
        ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
        ((HartTransfer.Charge.siteTypes E).card : ℝ) *
        (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
          (3 * ((X / N + L : ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) ≤
        ∑ i ∈ Finset.range (n + 1), (f i * 6 * (L : ℝ) + f i * d i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 := hf0 i
      have e : ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
          ((HartTransfer.Charge.siteTypes E).card : ℝ) *
          (8 * ε * HartTransfer.ChargeSum.qfac lam M i *
            (3 * ((X / N + L : ℕ) : ℝ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) =
          f i * (3 * ((X / N + L : ℕ) : ℝ)) + f i * d i := by
        rw [hf, hd]; ring
      rw [e]
      nlinarith
    have hF : ((L : ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * a +
        ∑ i ∈ Finset.range (n + 1), (f i * 6 * (L : ℝ) + f i * d i) = (L : ℝ) * F₁ + F₂ := by
      rw [Finset.sum_add_distrib, hF₁, hF₂]
      have e1 : ∑ i ∈ Finset.range (n + 1), f i * 6 * (L : ℝ) = (L : ℝ) *
          ∑ i ∈ Finset.range (n + 1),
            ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
            ((HartTransfer.Charge.siteTypes E).card : ℝ) *
            (48 * ε * HartTransfer.ChargeSum.qfac lam M i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hf]; ring
      have e2 : ∑ i ∈ Finset.range (n + 1), f i * d i =
          ∑ i ∈ Finset.range (n + 1),
            ((HartTransfer.Charge.band (G.C₂ * (1 + J)) T₀ M i).card : ℝ) *
            ((HartTransfer.Charge.siteTypes E).card : ℝ) *
            (8 * ε * HartTransfer.ChargeSum.qfac lam M i * ((2 * E + 1) * 2 ^ (32 ^ i * T₀))) :=
        Finset.sum_congr rfl fun i _ => by rw [hf, hd]; ring
      rw [e1, e2]
      ring
    linarith
  refine (Finset.sum_le_sum hleaf).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hW := G.leafKeys_window_sum hJ X
  nlinarith

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- The window of octaves required by test i has width at most
2t+3 for t = 32^i T₀. -/
lemma mace_floor (N E t K : ℕ) (u : ℝ) (j : ℕ) (l : 0 < N)
    (b : 2*N ≤ 2^t) (v : t ≤ K/4) (p : E+1 ≤ 2^(K/4)) (z : 1 ≤ u) :
    2^(K-2*t)+E+1 ≤ vfl (u*((2^K/N:ℕ):ℝ)/2^t) j := by
  have g : E+1 ≤ 2^(K-2*t) :=
    p.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have a : (2^(K-2*t)+E+1) * 2^t ≤ 2^K/N := by
    rw [Nat.le_div_iff_mul_le l]
    calc
      _ ≤ (2*2^(K-2*t)) * 2^t * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2^(K-2*t) * 2^t * (2*N) := by ring
      _ ≤ 2^(K-2*t) * 2^t * 2^t := Nat.mul_le_mul_left _ b
      _ = 2^K := by rw [← pow_add,← pow_add,show K-2*t+t+t=K by omega]
  unfold vfl
  apply Nat.le_floor
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have w : (1:ℝ) ≤ 3^j * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) z
  rw [← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) w)
  exact_mod_cast a

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- A telescoping weight of total sum one for the octaves to
the left of K+2. -/
noncomputable def maceWeight (j : ℕ) : ℝ := 1/((j:ℝ)+1) - 1/((j:ℝ)+2)

lemma mace_ratio (j : ℕ) :
    maceWeight j = 1/(((j:ℝ)+1)*((j:ℝ)+2)) := by
  unfold maceWeight
  field_simp
  ring

lemma mace_pos (j : ℕ) : 0 < maceWeight j := by rw [mace_ratio];positivity

lemma mace_sum (n : ℕ) : ∑ j ∈ range n, maceWeight j ≤ 1 := by
  let v (k : ℕ) := 1/((k:ℝ)+1)
  have f : maceWeight = fun j => v j-v (j+1) := by
    funext j
    simp only [maceWeight,v,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  rw [f,sum_range_sub']
  have a : v 0 = 1 := by simp [v]
  rw [a]
  exact sub_le_self _ (by unfold v;positivity)

noncomputable def maceMean (g : ℕ → Bool) (K : ℕ) :=
  ∑ l ∈ range (K+3), adjRate g l * maceWeight (K+2-l)

lemma mace_nonneg (g : ℕ → Bool) (K : ℕ) : 0 ≤ maceMean g K :=
  sum_nonneg fun l _ => mul_nonneg (adjRate_nonneg g l) (mace_pos _).le

lemma mace_atom (g : ℕ → Bool) {l : ℕ} (u : l ≤ K+2) :
    adjRate g l ≤ maceMean g K * (↑(K+2-l)+2:ℝ)^2 := by
  have t : adjRate g l * maceWeight (K+2-l) ≤ maceMean g K :=
    single_le_sum (f:=fun i => adjRate g i * maceWeight (K+2-i))
      (fun i _ => mul_nonneg (adjRate_nonneg g i) (mace_pos _).le) (mem_range.mpr (by omega))
  rw [mace_ratio,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (mace_nonneg ..))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- The factor 1024 pays exactly for the square of the 32-fold
increase in the length of the next test. -/
noncomputable def maceBill (g : ℕ → Bool) (K t : ℕ) :=
  maceMean g K * (6*(t:ℝ))^2 * 1024

lemma mace_bill (g : ℕ → Bool) (K t : ℕ) : 0 ≤ maceBill g K t := by
  have := mace_nonneg g K
  unfold maceBill
  positivity

lemma mace_scale (t i : ℕ) :
    (6*((32^i*t:ℕ):ℝ))^2 ≤ (6*(t:ℝ))^2 * 1024 * 1024^(i-1) := by
  push_cast
  calc
    _ = (6*(t:ℝ))^2 * 1024^i := by
      rw [show (1024:ℝ) = 32^2 by norm_num,← pow_mul,mul_comm 2 i,pow_mul]
      ring
    _ ≤ _ := by
      rw [mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma mace_local (g : ℕ → Bool) (K t i l : ℕ) (u : 0 < t)
    (b : K-2*(32^i*t) ≤ l) (v : l ≤ K+2) :
    (octChanges g l : ℝ) ≤ macePrice (maceBill g K t) i * 2^l := by
  rw [octChanges_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have f : (↑(K+2-l)+2:ℝ) ≤ 6*((32^i*t:ℕ):ℝ) := by
    have d : 0 < 32^i*t := by positivity
    exact_mod_cast (show K+2-l+2 ≤ 6*(32^i*t) by omega)
  refine (mace_atom g v).trans ?_
  unfold macePrice maceBill
  rw [mul_assoc (maceMean g K),mul_assoc (maceMean g K)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) f 2).trans (mace_scale t i)) (mace_nonneg ..)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/- The adjacent rate in a single octave under local tests.
Adaptation of HartOctaveExplicit by Pandoro338, with the adj_leaf
argument unchanged and no hypothesis on a distant maximum. -/
set_option maxHeartbeats 1300000 in
theorem mace_octave {P₁ Q₁ : AffineForm} (G : LeafGroupingGuarantee P₁ Q₁) {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {J : ℕ}
    (hJ : 1 ≤ J) (K : ℕ) {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀)
    (hρ : rhoConst ^ C₀ ≤ 1 / 2) (hT₀ : C₀ * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀) (hlam : 0 < lam)
    (hlam8 : lam ≤ 1 / 8) (hθ : rhoConst ^ (31 * T₀) ≤ (lam/1024) / 2) (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε)
    (hT₀' : (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2 ≤ T₀) (n : ℕ)
    (htn : 32 ^ n * T₀ ≤ K / 4)
    (hHD : 2 * (G.M₀ ^ J * 2 ^ (G.L₁ * J)) * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) ≤
      2 ^ (K / 4))
    (hX : ((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J) ≤ ((2 ^ K : ℕ) : ℝ))
    (hwide : 2 * (G.M₀^J * 2^(G.L₁*J)) ≤ 2^T₀)
    (hoct : ∀ i ≤ n, ∀ l, K-2*(32^i*T₀) ≤ l → l ≤ K + 2 →
      (HartTransfer.ChargeSum.octChanges g l : ℝ) ≤ macePrice ε i * 2 ^ l) :
    (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
      (G.C_surv * G.η ^ J * ((2 ^ K : ℕ) : ℝ) + 2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ)) *
          (lam ^ n * (2 * EV0Const) / M + 48 * ε * (2 * E + 5) *
            ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M))) +
        ((G.leafKeys J).card : ℝ) *
          (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * EV0Const) / M) +
            8 * ε * (2 * E + 5) * (2 * E + 1) * 2 ^ (32 ^ n * T₀) *
              ((2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M))) +
        (2 * J * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ) : ℝ) *
          (((Finset.Icc (Nat.floor (((2 ^ K : ℕ) : ℝ) / G.C_map ^ J))
              (Nat.ceil (((2 ^ K : ℕ) : ℝ) * G.C_map ^ J))).filter
            (fun m => g (P₁.evalNat m) ≠ g (Q₁.evalNat m))).card : ℝ) := by
  have hwpos : 0 < G.w := by have := G.hw_odd; omega
  have hu : (0 : ℤ) < (G.w : ℤ) ^ J := by positivity
  obtain ⟨hbig, _, hhigh⟩ := G.leaf_window_hyps_of_K (D₀ := D₀) J K hM1 hT₀' n htn hHD
  have hW0 := HartTransfer.ChargeHyps.hW0_of hu (G.wpow_le J) hM1 hT₀' n
  have hW := HartTransfer.ChargeHyps.hW_of hu (G.wpow_le J) hM1 hT₀' n
  have hA := G.adj_leaf hdef J hJ (2 ^ K) hX
  have hE : E+1 ≤ 2^(K/4) := by
    have d : 0 < G.M₀^J * 2^(G.L₁*J) := by have := G.M₀_pos;positivity
    refine le_trans ?_ hHD
    exact (show E+1 ≤ D₀ + 2*E + 3 + 2^(G.C₂*(1+J)) by have : 0 ≤ (2:ℕ)^(G.C₂*(1+J)) := Nat.zero_le _;omega).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hF := mace_arm G hdef hJ (2 ^ K) hC₀ hρ hT₀ hlam hθ hM1 hM hME hε n
    (fun i => K-2*(32^i*T₀)) (K + 2) hbig hW0 hW hoct (by
      intro k hk i hi j _
      have u : 0 < G.M₀ := G.M₀_pos
      have l : 1 ≤ (((G.w : ℤ)^J : ℤ) : ℝ) := by exact_mod_cast hu
      apply mace_floor _ E _ K _ _ (by positivity) _ _ hE l
      · have d : G.leafBits J k ≤ G.L₁*J := by
          have hkH : k < G.M₀^J * 2^(G.L₁*J) := mem_range.mp (mem_filter.mp hk).1
          have := (G.leaf_class J k).1
          rwa [Nat.mod_eq_of_lt hkH] at this
        exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) d))).trans
          (hwide.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))))
      · exact le_trans (Nat.mul_le_mul_right T₀ (Nat.pow_le_pow_right (by decide) hi)) htn)
    hhigh
  have h1 := HartTransfer.OctaveSums.F₁_sum_le (G.C₂ * (1 + J)) T₀ E hlam hlam8 hM1 hε n
  have h2 := HartTransfer.OctaveSums.F₂_sum_le (G.C₂ * (1 + J)) T₀ E hlam hlam8 hM1 hε n
  have hc1 : 0 ≤ G.C_surv * G.η ^ J * ((2 ^ K : ℕ) : ℝ) +
      2 * ((G.M₀ ^ J * 2 ^ (G.L₁ * J) : ℕ) : ℝ) := by
    have := G.hC_surv; have := G.hη_pos; positivity
  have hc2 : (0 : ℝ) ≤ ((G.leafKeys J).card : ℝ) := Nat.cast_nonneg _
  have hm1 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (lam ^ n * (2 * EV0Const) / M)) hc1
  have hm2 := mul_le_mul_of_nonneg_left
    (add_le_add_left h2 (2 * 2 ^ (32 ^ n * T₀) * (lam ^ n * (2 * EV0Const) / M))) hc2
  simp only at hA hF
  push_cast at hA hF hm1 hm2 ⊢
  linarith

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_tall (h : 5 ≤ n) : 4*n+3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ]
    omega

lemma mace_time (h : 20 ≤ K) (l : t ≤ K/4) :
    (2:ℝ)^t * (K:ℝ)^2 ≤ ((2^K:ℕ):ℝ) := by
  have v := mace_tall (n:=K/4) (by omega)
  have w : 2^t*K^2 ≤ 2^K := by
    calc
      _ ≤ 2^t*(2^(K/4))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^(t+(K/4)*2) := by rw [pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast w

lemma mace_size {J Tc A B : ℕ} (u : A+B+1 ≤ Tc) :
    2*(A^J*2^(B*J)) ≤ 2^(Tc*(1+J)^2) := by
  have v : 1+J ≤ (1+J)^2 := by nlinarith
  calc
    _ ≤ 2*((2^A)^J*2^(B*J)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = 2^(1+(A+B)*J) := by
      rw [← pow_mul,← pow_add,add_mul,pow_add 2 1,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma mace_cutoff (g : ℕ → Bool) (K t i l : ℕ) (u : 0 < t)
    (b : K-2*(32^i*t) ≤ l) (v : l ≤ K+2) :
    (octChanges g l : ℝ) ≤ macePrice (min 1 (maceBill g K t)) i * 2^l := by
  rcases le_total 1 (maceBill g K t) with h|h
  · rw [min_eq_left h,octChanges_eq]
    exact mul_le_mul_of_nonneg_right ((adjRate_le_one g l).trans (by
      unfold macePrice
      rw [one_mul]
      exact one_le_pow₀ (by norm_num))) (by positivity)
  rw [min_eq_right h]
  exact mace_local g K t i l u b v

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_decay (lam L : ℝ) (u : lam = 1/1024) (p : 0 ≤ L)
    (v : K < 128*t*32^n) :
    (lam^n * L) * (K:ℝ)^2 ≤ L * (128 * (128*(t:ℝ)^2)) := by
  have g : (K:ℝ) < 128*(t:ℝ)*32^n := by exact_mod_cast v
  have w : 0 ≤ lam := by rw [u];norm_num
  have e : lam^n * (32^n)^2 = 1 := by
    rw [← pow_mul,mul_comm n 2,pow_mul,← mul_pow,u]
    norm_num
  calc
    _ ≤ (lam^n * L) * (128*(t:ℝ)*32^n)^2 := by gcongr
    _ = L * (128 * (128*(t:ℝ)^2)) * (lam^n * (32^n)^2) := by ring
    _ = _ := by rw [e,mul_one]

noncomputable def maceBlock (g : ℕ → Bool) (P Q : AffineForm) (r K : ℕ) : ℝ :=
  (∑ i ∈ range (2*r+1), (discrepCount g P Q (2^(K-r+i)):ℝ)) / ((2^K:ℕ):ℝ)

lemma mace_block (g : ℕ → Bool) (P Q : AffineForm) (r K : ℕ) :
    0 ≤ maceBlock g P Q r K := by
  unfold maceBlock
  positivity

lemma mace_block_bound (g : ℕ → Bool) (P Q : AffineForm)
    {Cm : ℝ} (hCm : 1 ≤ Cm) {J r K : ℕ}
    (hr : Cm^J ≤ 2^r) (hrK : r ≤ K) (hK : 0 < K) :
    (((Finset.Icc (Nat.floor (((2^K:ℕ):ℝ)/Cm^J))
        (Nat.ceil (((2^K:ℕ):ℝ)*Cm^J))).filter
      (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))).card:ℝ) ≤
      ((K:ℝ)^2 * maceBlock g P Q r K) * ((2^K:ℕ):ℝ) / (K:ℝ)^2 := by
  unfold maceBlock
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity),mul_div_cancel_left₀ _ (by positivity)]
  exact_mod_cast disc_Icc_le g P Q hCm hr hrK

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_tidy {Tc J : ℕ} (g : ℕ → Bool) (K : ℕ)
    (A Y W B Z X : ℝ) (p : 0 ≤ A) (q : 0 ≤ Y) (v : 0 < K)
    (u : X ≤ A * (1+(J:ℝ)) * Y * min 1 (maceBill g K (Tc*(1+J)^2)) +
      (B + W * ((K:ℝ)^2 * Z)) / (K:ℝ)^2) :
    X ≤ (A * (6*(Tc:ℝ))^2 * 1024) * (1+(J:ℝ))^5 * Y * maceMean g K +
      B / (K:ℝ)^2 + W * Z := by
  apply u.trans
  rw [add_div,show W * ((K:ℝ)^2 * Z) / (K:ℝ)^2 = W * Z by field_simp]
  rw [← add_assoc]
  apply add_le_add_left
  apply add_le_add_left
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  unfold maceBill
  push_cast
  exact le_of_eq (by ring)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/- The coefficient of the convolution tends to zero as J increases.
Adapted from HartFinalTransfer.octave_ineq, Pandoro341. We apply
the original octave_arith at the square of K and charge only the
local discrepancy window. -/
set_option maxHeartbeats 2300000 in
theorem mace_transfer {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (G : LeafGroupingGuarantee P Q) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ J : ℕ, 1 ≤ J → ∃ K₀ r : ℕ, ∃ B W : ℝ, 0 ≤ B ∧ 0 ≤ W ∧
      ∀ K, K₀ ≤ K → adjRate g K ≤ C₃ * (1+(J:ℝ))^5 * G.η^J * maceMean g K +
        B / (K:ℝ)^2 + W * maceBlock g P Q r K := by
  have hρ0 := rhoConst_pos
  have hρ1 := rhoConst_lt_one
  obtain ⟨c0, hc0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2097152) hρ1
  have hC₀ : 1 ≤ c0 + 1 := by omega
  have hρC : rhoConst ^ (c0 + 1) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)).trans hc0.le
  set lam : ℝ := 1 / 1024 with hlamdef
  have hlam : 0 < lam := by norm_num [hlamdef]
  have hlam8 : lam ≤ 1 / 8 := by norm_num [hlamdef]
  set M : ℝ := max 1
    ((2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / (lam/1024)) ^ 2 ≤ M :=
    le_max_right _ _
  have hM0 : 0 < M := by linarith
  set E : ℕ := ⌈M ^ 2⌉₊ with hEdef
  have hME : M ^ 2 ≤ E := Nat.le_ceil _
  set U : ℕ := ⌈(20 * Real.log M + 13) ^ 2⌉₊ with hUdef
  set Tc : ℕ := (c0 + 1) * (1 + G.C₂) ^ 2 + U * (1 + G.C₂) ^ 2 + m0 + G.M₀ + G.L₁ + 1 with hTcdef
  set S' : ℝ := (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + 48 * EV0Const / M) with hS'def
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hEV := HartTransfer.ChargeSum.EV0Const_nonneg
  have hS'0 : 0 ≤ S' := by positivity
  have hCs := G.hC_surv
  have hη0 := G.hη_pos
  refine ⟨G.C_surv * 48 * (2 * E + 5) * S' * (6*(Tc:ℝ))^2 * 1024, by positivity, ?_⟩
  intro J hJ
  set T₀ : ℕ := Tc * (1 + J) ^ 2 with hT₀def
  set H : ℕ := G.M₀ ^ J * 2 ^ (G.L₁ * J) with hHdef
  set Z : ℕ := 2 * H * (D₀ + 2 * E + 3 + 2 ^ (G.C₂ * (1 + J))) with hZdef
  set Y : ℕ := ⌈((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J)⌉₊ with hYdef
  set r : ℕ := ⌈G.C_map ^ J⌉₊ with hrdef
  set L0 : ℝ := 2 * EV0Const / M with hL0def
  set S : ℝ := (2 * (Real.sqrt (T₀ : ℝ) * Real.log M) + 1) * (1 + 48 * EV0Const / M) with hSdef
  set lk : ℝ := ((G.leafKeys J).card : ℝ) with hlkdef
  set Bc : ℝ := G.C_surv * G.η ^ J * (L0 * (128 * (128*(T₀ : ℝ)^2))) +
    2 * (H : ℝ) * (L0 + 48 * (2 * E + 5) * S) +
    lk * (2 * 2 * L0 + 2 * (8 * (2 * E + 5) * (2 * E + 1) * S))
    with hBcdef
  have hS0 : 0 ≤ S := by positivity
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨4 * T₀ + 4 * Z + Y + 2 * r + 20, r, Bc, 2 * J * (H:ℝ), hBc0, by positivity, ?_⟩
  intro K hK
  set ε := min 1 (maceBill g K T₀) with hεdef
  have hε0 : 0 ≤ ε := le_min (by norm_num) (mace_bill ..)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hK20 : 20 ≤ K := by omega
  have hTc1 : 1 ≤ Tc := by omega
  have hTcT : Tc ≤ T₀ := Nat.le_mul_of_pos_right _ (by positivity)
  have hT0pos : 0 < T₀ := by omega
  obtain ⟨n, htn, hKn⟩ := exists_octave_n hT0pos (show T₀ ≤ K / 4 by omega)
  -- the hypotheses of `adj_octave_explicit`
  have hB : 1 + G.C₂ * (1 + J) ≤ (1 + G.C₂) * (1 + J) := by nlinarith
  have hT₀ : (c0 + 1) * (1 + G.C₂ * (1 + J)) ^ 2 ≤ T₀ := by
    calc (c0 + 1) * (1 + G.C₂ * (1 + J)) ^ 2 ≤ (c0 + 1) * ((1 + G.C₂) * (1 + J)) ^ 2 := by
          gcongr
      _ = (c0 + 1) * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 := by ring
      _ ≤ Tc * (1 + J) ^ 2 := by gcongr; omega
  have hθ : rhoConst ^ (31 * T₀) ≤ (lam/1024) / 2 := by
    have : rhoConst ^ (31 * T₀) ≤ rhoConst ^ m0 :=
      pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    rw [hlamdef]; linarith
  have hT₀' : (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2 ≤ T₀ := by
    have hU : (20 * Real.log M + 13) ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
    have hB' : (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ≤ ((1 + G.C₂ : ℕ) : ℝ) * ((1 + J : ℕ) : ℝ) := by
      exact_mod_cast hB
    have hN : U * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 ≤ T₀ := by
      calc U * (1 + G.C₂) ^ 2 * (1 + J) ^ 2 ≤ Tc * (1 + J) ^ 2 := by gcongr; omega
        _ = T₀ := rfl
    have hN' : (U : ℝ) * ((1 + G.C₂ : ℕ) : ℝ) ^ 2 * ((1 + J : ℕ) : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
      exact_mod_cast hN
    calc (20 * Real.log M + 13) ^ 2 * (1 + ((G.C₂ * (1 + J) : ℕ) : ℝ)) ^ 2
        ≤ (U : ℝ) * (((1 + G.C₂ : ℕ) : ℝ) * ((1 + J : ℕ) : ℝ)) ^ 2 := by gcongr
      _ = (U : ℝ) * ((1 + G.C₂ : ℕ) : ℝ) ^ 2 * ((1 + J : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ T₀ := hN'
  have hHD : Z ≤ 2 ^ (K / 4) :=
    (Nat.lt_two_pow_self (n := Z)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hX : ((D₀ + 1 : ℕ) : ℝ) * G.C_map ^ (2 * J) ≤ ((2 ^ K : ℕ) : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := Y)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr : G.C_map ^ J ≤ 2 ^ r := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have hwide : 2*H ≤ 2^T₀ := mace_size (A:=G.M₀) (B:=G.L₁) (Tc:=Tc) (J:=J) (by omega)
  have hA := mace_octave G hdef hJ K hC₀ hρC hT₀ hlam hlam8 hθ hM1 hM hME hε0 hT₀' n
    htn hHD hX hwide (fun i _ l => mace_cutoff g K T₀ i l hT0pos)
  rw [← hHdef, ← hSdef, ← hlkdef] at hA
  have hXc : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
  have hdc := mace_block_bound g P Q G.hC_map hr (show r ≤ K by omega) (by omega)
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hX0 : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  have hKX : (K:ℝ)^2 ≤ ((2^K:ℕ):ℝ) := by
    simpa only [pow_zero,one_mul] using mace_time hK20 (show 0 ≤ K/4 by omega)
  have hK2 : 0 < (K:ℝ)^2 := by positivity
  have hηJ : 0 ≤ G.η ^ J := pow_nonneg hη0.le J
  have hln : lam ^ n ≤ 1 := pow_le_one₀ hlam.le (by norm_num [hlamdef])
  have hL0 : 0 ≤ lam ^ n * (2 * EV0Const) / M := by positivity
  have hL1 : lam ^ n * (2 * EV0Const) / M ≤ L0 := by
    rw [hL0def]
    calc lam ^ n * (2 * EV0Const) / M ≤ 1 * (2 * EV0Const) / M := by gcongr
      _ = 2 * EV0Const / M := by ring
  have hLK : lam ^ n * (2 * EV0Const) / M * (K:ℝ)^2 ≤
      L0 * (128 * (128*(T₀:ℝ)^2)) := by
    rw [mul_div_assoc]
    exact mace_decay lam L0 hlamdef (by positivity) hKn
  have hS : S ≤ S' * (1 + J) := by
    have hsq : Real.sqrt (T₀ : ℝ) = Real.sqrt Tc * (1 + J) := by
      rw [hT₀def]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hq : 0 ≤ 1 + 48 * EV0Const / M := by positivity
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have ha : 0 ≤ Real.sqrt Tc * Real.log M := by positivity
    rw [hSdef, hS'def, hsq]
    have h1 : 2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1 ≤
        (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J) := by
      have e : (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J) =
          2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1 + J := by ring
      linarith
    calc (2 * (Real.sqrt Tc * (1 + J) * Real.log M) + 1) * (1 + 48 * EV0Const / M)
        ≤ ((2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + J)) * (1 + 48 * EV0Const / M) := by
          gcongr
      _ = (2 * (Real.sqrt Tc * Real.log M) + 1) * (1 + 48 * EV0Const / M) * (1 + J) := by ring
  have htK : (2:ℝ)^(32^n*T₀) * (K:ℝ)^2 ≤ 2 * ((2^K:ℕ):ℝ) :=
    (mace_time hK20 htn).trans (by have z := hX0.le;linarith)
  have key := octave_arith hA hX0 hK2 hKX hK2 le_rfl hCs hηJ (Nat.cast_nonneg H) hL0 hL1 hLK
    (by positivity) hε0 hε1 (Nat.cast_nonneg E) hS0 hS (Nat.cast_nonneg J)
    (Nat.cast_nonneg _) (by positivity) htK hdc
  have hadj : adjRate g K = (((Finset.Ico (2 ^ K) (2 * 2 ^ K)).filter
      (fun x => g x ≠ g (x + 1))).card : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
    unfold adjRate; rw [hXc]
  rw [hadj]
  exact mace_tidy (Tc:=Tc) (J:=J) g K (G.C_surv*48*(2*E+5)*S') (G.η^J)
    (2*J*(H:ℝ)) Bc (maceBlock g P Q r K) _ (by positivity) hηJ hK1 key

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_injection {A B : Type} [DecidableEq B] {s : Finset A} {t : Finset B}
    {f : A → ℝ} {w : B → ℝ} (i : A → B)
    (hi : Set.InjOn i (↑s)) (u : ∀ a ∈ s, i a ∈ t) (v : ∀ b, 0 ≤ w b)
    (l : ∀ a ∈ s, f a ≤ w (i a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, w b := by
  calc
    _ ≤ ∑ a ∈ s, w (i a) := sum_le_sum l
    _ = ∑ b ∈ s.image i, w b := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr u) (fun b _ _ => v b)

/-- Summing the local price pays for each adjacent octave at most
once in total. The two end octaves cost at most two. -/
theorem mace_pool (g : ℕ → Bool) (N : ℕ) :
    ∑ K ∈ range N, maceMean g K ≤ (∑ l ∈ range N, adjRate g l) + 2 := by
  let I := (range N).sigma (fun k => range (k+3))
  let p : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,x.1+2-x.2)
  have f : Set.InjOn p (↑I) := by
    rintro ⟨k,l⟩ h ⟨m,j⟩ u e
    simp only [I,mem_coe,mem_sigma,mem_range] at h u
    simp only [p,Prod.mk.injEq] at e
    have q : k = m := by omega
    rw [q,e.1]
  unfold maceMean
  rw [sum_sigma']
  calc
    _ ≤ ∑ b ∈ range (N+2) ×ˢ range (N+2), adjRate g b.1 * maceWeight b.2 := by
      apply mace_injection p f
      · rintro ⟨k,l⟩ u
        simp only [I,mem_sigma,mem_range] at u
        simp only [p,mem_product,mem_range]
        omega
      · exact fun b => mul_nonneg (adjRate_nonneg g _) (mace_pos _).le
      · exact fun _ _ => le_rfl
    _ ≤ ∑ l ∈ range (N+2), adjRate g l := by
      rw [sum_product]
      refine sum_le_sum fun l _ => ?_
      dsimp only
      rw [← mul_sum]
      exact mul_le_of_le_one_right (adjRate_nonneg g l) (mace_sum _)
    _ ≤ _ := by
      rw [sum_range_add]
      apply add_le_add_right
      simpa using sum_le_card_nsmul (range 2) (fun i => adjRate g (N+i)) 1
        (fun i _ => adjRate_le_one g _)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def maceDisc (g : ℕ → Bool) (P Q : AffineForm) (l : ℕ) :=
  (discrepCount g P Q (2^l):ℝ) / 2^l

lemma mace_disc_rate (g : ℕ → Bool) (P Q : AffineForm) (l : ℕ) :
    0 ≤ maceDisc g P Q l ∧ maceDisc g P Q l ≤ 1 := by
  refine ⟨by unfold maceDisc;positivity,?_⟩
  unfold maceDisc discrepCount
  rw [div_le_one (by positivity)]
  have t := card_filter_le (Ico (2^l) (2*2^l)) (fun m => g (P.evalNat m) ≠ g (Q.evalNat m))
  rw [Nat.card_Ico,show (2*2^l-2^l:ℕ) = 2^l by omega] at t
  exact_mod_cast t

lemma mace_datum (g : ℕ → Bool) (P Q : AffineForm) (p : r ≤ K)
    (u : i < 2*r+1) :
    (discrepCount g P Q (2^(K-r+i)):ℝ) / ((2^K:ℕ):ℝ) ≤
      2^r * maceDisc g P Q (K-r+i) := by
  unfold maceDisc
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℝ)^r),
    mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

lemma mace_list (g : ℕ → Bool) (P Q : AffineForm) (p : r ≤ j)
    (N : ℕ) :
    ∑ K ∈ Ico j N, maceBlock g P Q r K ≤
      (((2*r+1:ℕ):ℝ)*2^r) * ((∑ l ∈ range N, maceDisc g P Q l) + r) := by
  let d := maceDisc g P Q
  have b : ∑ l ∈ range (N+r), d l ≤ (∑ l ∈ range N, d l) + r := by
    rw [sum_range_add]
    apply add_le_add_right
    simpa using sum_le_card_nsmul (range r) (fun i => d (N+i)) 1
      (fun i _ => (mace_disc_rate g P Q _).2)
  unfold maceBlock
  simp_rw [sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range (2*r+1), ∑ l ∈ range (N+r), 2^r*d l := by
      refine sum_le_sum fun i v => ?_
      apply mace_injection (fun K => K-r+i)
      · intro x h y f e
        simp only [mem_coe,mem_Ico] at h f
        dsimp only at e
        omega
      · intro x h
        have := mem_Ico.mp h
        have := mem_range.mp v
        exact mem_range.mpr (by omega)
      · exact fun _ => mul_nonneg (by positivity) (mace_disc_rate g P Q _).1
      · exact fun _ h => mace_datum g P Q (p.trans (mem_Ico.mp h).1) (mem_range.mp v)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_assoc]
      exact mul_le_mul_of_nonneg_left b (by positivity)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_half {a b : ℝ} (p : 0 ≤ a) (q : 0 < b) (h : b < 1) :
    ∃ J : ℕ, 1 ≤ J ∧ a * (1+(J:ℝ))^5 * b^J ≤ 1/2 := by
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 5 q.le h).const_mul (a*2^5)
  rw [mul_zero] at t
  obtain ⟨J,g,u⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have v : (1:ℝ) ≤ J := by exact_mod_cast g
  refine ⟨J,g,le_trans ?_ u.le⟩
  calc
    _ ≤ a * (2*(J:ℝ))^5 * b^J := by gcongr;linarith
    _ = _ := by ring

noncomputable def maceResidue := ∑' k : ℕ, 1/(k:ℝ)^2

lemma mace_residue : 0 ≤ maceResidue := by unfold maceResidue;positivity

lemma mace_bounded (j N : ℕ) (u : 0 ≤ B) :
    ∑ k ∈ Ico j N, B / (k:ℝ)^2 ≤ B*maceResidue := by
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ u
  have h : Summable (fun k : ℕ => 1 / (k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  simpa only [maceResidue,one_div] using h.sum_le_tsum (Ico j N) (fun _ _ => by positivity)

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

lemma mace_opening (g : ℕ → Bool) (j N : ℕ) :
    ∑ k ∈ range N, adjRate g k ≤ (j:ℝ) + ∑ k ∈ Ico j N, adjRate g k := by
  have b : ∑ k ∈ range j, adjRate g k ≤ (j:ℝ) := by
    simpa using sum_le_card_nsmul (range j) _ 1 (fun i _ => adjRate_le_one g i)
  rcases le_total j N with h|h
  · rw [← sum_range_add_sum_Ico (adjRate g) h]
    exact add_le_add_left b _
  exact le_trans
    (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ => adjRate_nonneg g k))
    (b.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => adjRate_nonneg g _)))

lemma mace_absorb (g : ℕ → Bool) (P Q : AffineForm)
    (u : r ≤ j) (v : 0 ≤ B) (w : 0 ≤ W)
    (f : ∀ K ≥ j, adjRate g K ≤ 1/2 * maceMean g K +
        B/(K:ℝ)^2 + W * maceBlock g P Q r K) (N : ℕ) :
    ∑ K ∈ range N, adjRate g K ≤ 2*((j:ℝ)+1+B*maceResidue+
        W*(((2*r+1:ℕ):ℝ)*2^r)*r) +
      (2*W*(((2*r+1:ℕ):ℝ)*2^r))*(∑ l ∈ range N, maceDisc g P Q l) := by
  have t := sum_le_sum (s:=Ico j N) (fun i h => f i (mem_Ico.mp h).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at t
  have d : ∑ k ∈ Ico j N, maceMean g k ≤ (∑ l ∈ range N, adjRate g l)+2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mace_nonneg ..)) (mace_pool g N)
    exact fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have z := mul_le_mul_of_nonneg_left (mace_list g P Q u N) w
  linarith only [mace_opening g j N,t,d,mace_bounded j N v,z]

/-- Every partial sum of dyadic adjacent change rates is controlled
by a constant plus a constant times the sum of the disagreement
rates on the very same octaves. No rare-pair premise. -/
theorem mace_prefix {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) :
    ∃ B W : ℝ, 0 ≤ B ∧ 0 ≤ W ∧ ∀ N,
      ∑ K ∈ range N, adjRate g K ≤ B + W * ∑ K ∈ range N, maceDisc g P Q K := by
  obtain ⟨G⟩ := exists_leafGroupingGuarantee P Q hne
  obtain ⟨A,p,b⟩ := mace_transfer hdef G
  obtain ⟨J,u,d⟩ := mace_half p G.hη_pos G.hη_lt
  obtain ⟨k,r,B,W,v,w,e⟩ := b J u
  have f (K : ℕ) (h : k+r ≤ K) : adjRate g K ≤ 1/2 * maceMean g K +
        B/(K:ℝ)^2 + W * maceBlock g P Q r K := by
    refine (e K (by omega)).trans ?_
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right d (mace_nonneg ..)) _) _
  have := mace_residue
  exact ⟨_,_,by positivity,by positivity,mace_absorb g P Q (show r ≤ k+r by omega) v w f⟩

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

noncomputable def maceAll (g : ℕ → Bool) (k : ℕ) := (adjChanges g (2^k):ℝ) / 2^k

lemma mace_all (g : ℕ → Bool) (k : ℕ) : 0 ≤ maceAll g k := by
  unfold maceAll
  positivity

lemma mace_step (g : ℕ → Bool) (k : ℕ) :
    2 * maceAll g (k+1) ≤ maceAll g k + adjRate g k + (1/2:ℝ)^k := by
  let B := fun x => g x ≠ g (x+1)
  have f : (Icc 1 (2^(k+1))).filter B ⊆
      ((Icc 1 (2^k)).filter B ∪ (Ico (2^k) (2*2^k)).filter B) ∪ {2^(k+1)} := by
    intro x h
    simp only [mem_filter,mem_union,mem_singleton,mem_Icc,mem_Ico,pow_succ'] at h ⊢
    by_cases v : x ≤ 2^k
    · exact Or.inl (Or.inl ⟨⟨h.1.1,v⟩,h.2⟩)
    rcases lt_or_eq_of_le h.1.2 with z|z
    · exact Or.inl (Or.inr ⟨⟨by omega,z⟩,h.2⟩)
    exact Or.inr z
  have v := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card f).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
  rw [card_singleton,Nat.cast_add,Nat.cast_add,Nat.cast_one] at v
  unfold maceAll adjRate adjChanges
  rw [div_pow,one_pow,← add_div,← add_div,pow_succ (2:ℝ)]
  field_simp
  exact v

lemma mace_all_sum (g : ℕ → Bool) (N : ℕ) :
    ∑ k ∈ range N, maceAll g k ≤ 2*maceAll g 0 +
      (∑ k ∈ range N, adjRate g k) + 2 := by
  have h := sum_le_sum (s:=range N) fun i _ => mace_step g i
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at h
  have t := sum_range_succ' (maceAll g) N
  rw [sum_range_succ] at t
  have a : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    have f : 1/2-1 < (0:ℝ) := by norm_num
    rw [div_le_iff_of_neg f]
    linarith only [show 0 ≤ (1/2:ℝ)^N by positivity]
  linarith only [t,h,a,mace_all g N]

end CollatzConjecture.Ceiling.AffineOctaveSums

namespace CollatzConjecture.Ceiling.AffineOctaveSums
open Finset Filter Topology
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

variable {p e l D E U V : ℕ} {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ}

variable {η ε : ℝ}

variable {ρ : ℝ}

variable {X Y Z W B L₀ U₀ δ θ ξ ν b₁ b₂ β α : ℝ} {d₀ : ℝ → ℝ}

variable {F₀ G₀ : ℕ → ℝ → ℝ} {D₀ D₁ D₂ : ℝ → ℝ} {c₁ c₂ : ℝ}

open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.HartFinal
open CollatzConjecture.AffineCriterion.HartTransfer
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge
open CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum
open CollatzConjecture.AffineCriterion.LeafGroupingGuarantee
open Classical

/-- Summable unsigned disagreement along any normalized-distinct
pair implies summable adjacent changes in the sense of the Basin file. -/
theorem mace_adj {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) (h : Summable (maceDisc g P Q)) : SummableAdjChanges g := by
  obtain ⟨B,W,_,w,t⟩ := mace_prefix hdef hne
  have p : Summable (maceAll g) := by
    refine summable_of_sum_range_le (c:=2*maceAll g 0+(B+W*∑' k,maceDisc g P Q k)+2)
      (mace_all g) ?_
    intro N
    have u := mul_le_mul_of_nonneg_left
      (h.sum_le_tsum (range N) fun i _ => (mace_disc_rate g P Q i).1) w
    linarith only [u,t N,mace_all_sum g N]
  unfold SummableAdjChanges
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact p

/-- Two colours of positive upper density force a divergent series
of disagreement rates. No monotonicity of those rates is required. -/
theorem mace_unsigned {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {P Q : AffineForm}
    (hne : P.norm ≠ Q.norm) (p : HasPosUpperDensity g true) (q : HasPosUpperDensity g false) :
    ¬Summable (maceDisc g P Q) := fun h =>
  not_both_pos_upper_density_of_summable_adj hdef.toHasFinDefects (mace_adj hdef hne h) p q

end CollatzConjecture.Ceiling.AffineOctaveSums
