import Collatz.Community.Ledger.ForwardLinkOnEGFourBranches
import Collatz.Community.Ledger.ForwardLinkOnEGFourMerge

/-!
# Negative-cycle shadow transfers for every cycle, and one residual set for `E_G ∩ 4ℕ`

`T = shortcutStep`, `G P w : P (4w-1) → P (8w-1)`, `EG = ForwardLinkOnEG.EG`.
Builds on `ForwardLinkOnEGFourShadows`, `ForwardLinkOnEGFourBranches` and
`ForwardLinkOnEGFourMerge`, which leave two incomparable residual sets
(`EG4OffBranches`, `EG4OffMerge`).

1. `neg_cycle_meet`: if `n = negStep^[s] c` is periodic for `negStep` with period `p` and `q` odd
   steps, then `T^s (2^K (3^q A) - c) = T^(s+p) (2^K (2^p A) - c)` for `s ≤ K`.
   `NegShadowFour` is the case `n = 1` (`p = q = 1`). The cycles `5, 7, 10` (`p = 3, q = 2`) and
   `17, 25, …, 34` (`p = 11, q = 7`) give new families `9M → 8M` and `2187M → 2048M`.
2. `NegCycleFour w`: `w = 4 (2^B 3^q M - c₀)`, both arm constants `16c₀+1`, `32c₀+1` reach a
   `negStep`-periodic point of type `(p, q)` within `B+4`, `B+5` steps, `2^p < 3^q`.
   `negCycleFour_transfer`: `G P w ↔ G P g` for `g = 4 (2^B 2^p M - c₀)`, `0 < g < w`, `4 ∣ g`.
   `negCycleFour_of_negShadowFour`: it contains `NegShadowFour`.
3. `Descends X` and `collatz_iff_link_off`: for any family `X` of multiples of four with a
   descending helper, Collatz ⇔ the link on `E_G ∩ 4ℕ` minus `X`. New families plug in here.
4. `EG4Core = E_G ∩ 4ℕ` minus (`OneArmPosShadowFour ∪ NegCycleFour ∪ AnyBranchTransferFour ∪
   MergeFour`), `collatz_iff_link_on_EG4Core`, and `core_sub_branches`, `core_sub_merge`:
   `EG4Core` lies inside both earlier residual sets.
5. `strict_negCycle_five` (`w = 9663676148 = 4 (2^27 · 18 - 67)`) and `strict_negCycle_seventeen`
   (`w = 18786186949976 = 4 (2^30 · 4374 - 682)`): both new families meet `E_G ∩ 4ℕ`.

The families are thin: no member of `E_G ∩ 4ℕ` below `4 · 10^5` lies in `NegCycleFour`
(exact enumeration over the `negStep` cycles of 1, 5 and 17; not Lean). The link on `EG4Core`
stays open.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourCycles

open ForwardLinkOnEG ForwardLinkOnEGFourShadows ForwardLinkOnEGFourBranches
  ForwardLinkOnEGFourMerge

/-- Shadowing a `negStep`-periodic point of period `p` with `q` odd steps trades `3^q` for `2^p`. -/
theorem neg_cycle_meet {K A c s p q : ℕ} (hs : s ≤ K) (hc : 1 ≤ c)
    (hle2 : c ≤ 2 ^ K * (2 ^ p * A)) (hle3 : c ≤ 2 ^ K * (3 ^ q * A))
    (hper : negStep^[p] (negStep^[s] c) = negStep^[s] c)
    (hq : negOddCount p (negStep^[s] c) = q) :
    fastStep^[s] (2 ^ K * (3 ^ q * A) - c) = fastStep^[s + p] (2 ^ K * (2 ^ p * A) - c) := by
  have hK : 2 ^ K = 2 ^ s * 2 ^ (K - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have e3 : 2 ^ K * (3 ^ q * A) = 2 ^ s * (2 ^ (K - s) * (3 ^ q * A)) := by rw [hK]; ring
  have e2 : 2 ^ K * (2 ^ p * A) = 2 ^ s * (2 ^ (K - s) * (2 ^ p * A)) := by rw [hK]; ring
  rw [e3] at hle3 ⊢
  rw [e2] at hle2 ⊢
  obtain ⟨hL, -, -⟩ := iterate_sub_pow_two s (2 ^ (K - s) * (3 ^ q * A)) c hc hle3
  obtain ⟨hR, hn1, hn2⟩ := iterate_sub_pow_two s (2 ^ (K - s) * (2 ^ p * A)) c hc hle2
  rw [show s + p = p + s from Nat.add_comm s p, Function.iterate_add_apply, hL, hR]
  have e4 : 3 ^ negOddCount s c * (2 ^ (K - s) * (2 ^ p * A)) =
      2 ^ p * (3 ^ negOddCount s c * (2 ^ (K - s) * A)) := by ring
  have e5 : 3 ^ negOddCount s c * (2 ^ (K - s) * (3 ^ q * A)) =
      3 ^ q * (3 ^ negOddCount s c * (2 ^ (K - s) * A)) := by ring
  rw [e4] at hn2 ⊢
  obtain ⟨hF, -, -⟩ := iterate_sub_pow_two p (3 ^ negOddCount s c * (2 ^ (K - s) * A))
    (negStep^[s] c) hn1 hn2
  rw [hF, hper, hq, e5]

/-- Negative-cycle shadow family inside `4ℕ` for an arbitrary `negStep` cycle of type `(p, q)`. -/
def NegCycleFour (w : ℕ) : Prop :=
  ∃ B M c₀ s₁ s₂ p q : ℕ, 0 < M ∧ 2 ^ p < 3 ^ q ∧ c₀ < 2 ^ B * (2 ^ p * M) ∧
    s₁ ≤ B + 4 ∧ s₂ ≤ B + 5 ∧
    w = 4 * (2 ^ B * (3 ^ q * M) - c₀) ∧
    negStep^[p] (negStep^[s₁] (16 * c₀ + 1)) = negStep^[s₁] (16 * c₀ + 1) ∧
    negOddCount p (negStep^[s₁] (16 * c₀ + 1)) = q ∧
    negStep^[p] (negStep^[s₂] (32 * c₀ + 1)) = negStep^[s₂] (32 * c₀ + 1) ∧
    negOddCount p (negStep^[s₂] (32 * c₀ + 1)) = q

theorem negCycle_lower_meet {B M c₀ s₁ p q : ℕ} (hlt : 2 ^ p < 3 ^ q)
    (hc₀ : c₀ < 2 ^ B * (2 ^ p * M)) (hs₁ : s₁ ≤ B + 4)
    (hper : negStep^[p] (negStep^[s₁] (16 * c₀ + 1)) = negStep^[s₁] (16 * c₀ + 1))
    (hq : negOddCount p (negStep^[s₁] (16 * c₀ + 1)) = q) :
    shortcutStep^[s₁] (4 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1) =
      shortcutStep^[s₁ + p] (4 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have h23 : 2 ^ B * (2 ^ p * M) ≤ 2 ^ B * (3 ^ q * M) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlt.le)
  have ha : 2 ^ (B + 4) * (3 ^ q * M) = 16 * (2 ^ B * (3 ^ q * M)) := by ring
  have hb : 2 ^ (B + 4) * (2 ^ p * M) = 16 * (2 ^ B * (2 ^ p * M)) := by ring
  have hL : 4 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1 =
      2 ^ (B + 4) * (3 ^ q * M) - (16 * c₀ + 1) := by rw [ha]; omega
  have hR : 4 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1 =
      2 ^ (B + 4) * (2 ^ p * M) - (16 * c₀ + 1) := by rw [hb]; omega
  rw [hL, hR]
  exact neg_cycle_meet hs₁ (by omega) (by rw [hb]; omega) (by rw [ha]; omega) hper hq

theorem negCycle_upper_meet {B M c₀ s₂ p q : ℕ} (hlt : 2 ^ p < 3 ^ q)
    (hc₀ : c₀ < 2 ^ B * (2 ^ p * M)) (hs₂ : s₂ ≤ B + 5)
    (hper : negStep^[p] (negStep^[s₂] (32 * c₀ + 1)) = negStep^[s₂] (32 * c₀ + 1))
    (hq : negOddCount p (negStep^[s₂] (32 * c₀ + 1)) = q) :
    shortcutStep^[s₂] (8 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1) =
      shortcutStep^[s₂ + p] (8 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1) := by
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have h23 : 2 ^ B * (2 ^ p * M) ≤ 2 ^ B * (3 ^ q * M) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlt.le)
  have ha : 2 ^ (B + 5) * (3 ^ q * M) = 32 * (2 ^ B * (3 ^ q * M)) := by ring
  have hb : 2 ^ (B + 5) * (2 ^ p * M) = 32 * (2 ^ B * (2 ^ p * M)) := by ring
  have hL : 8 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1 =
      2 ^ (B + 5) * (3 ^ q * M) - (32 * c₀ + 1) := by rw [ha]; omega
  have hR : 8 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1 =
      2 ^ (B + 5) * (2 ^ p * M) - (32 * c₀ + 1) := by rw [hb]; omega
  rw [hL, hR]
  exact neg_cycle_meet hs₂ (by omega) (by rw [hb]; omega) (by rw [ha]; omega) hper hq

/-- `NegCycleFour` transfers the link at `w` to a smaller multiple of four. -/
theorem negCycleFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {w : ℕ} (h : NegCycleFour w) :
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P w ↔ G P g) := by
  obtain ⟨B, M, c₀, s₁, s₂, p, q, hM, hlt, hc₀, hs₁, hs₂, rfl, hp₁, hq₁, hp₂, hq₂⟩ := h
  have h1 : 2 ^ p * M < 3 ^ q * M := by nlinarith
  have h2 : 2 ^ B * (2 ^ p * M) < 2 ^ B * (3 ^ q * M) := by
    have hB : 0 < 2 ^ B := pow_pos (by norm_num) B
    nlinarith
  refine ⟨4 * (2 ^ B * (2 ^ p * M) - c₀), by omega, by omega, dvd_mul_right 4 _, ?_⟩
  have lo : P (4 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1) ↔
      P (4 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1) := by
    calc P (4 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1)
        ↔ P (shortcutStep^[s₁] (4 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[s₁ + p] (4 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1)) := by
            rw [negCycle_lower_meet hlt hc₀ hs₁ hp₁ hq₁]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have hi : P (8 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1) ↔
      P (8 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1) := by
    calc P (8 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1)
        ↔ P (shortcutStep^[s₂] (8 * (4 * (2 ^ B * (3 ^ q * M) - c₀)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[s₂ + p] (8 * (4 * (2 ^ B * (2 ^ p * M) - c₀)) - 1)) := by
            rw [negCycle_upper_meet hlt hc₀ hs₂ hp₂ hq₂]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  unfold G
  rw [lo, hi]

/-- The fixed point `1` of `negStep` is the case `p = q = 1`. -/
theorem negCycleFour_of_negShadowFour {w : ℕ} (h : NegShadowFour w) : NegCycleFour w := by
  obtain ⟨B, M, c₀, s₁, s₂, hM, -, hc₀, hs₁, hs₂, rfl, hn₁, hn₂⟩ := h
  refine ⟨B, M, c₀, s₁, s₂, 1, 1, hM, by norm_num, ?_, hs₁, hs₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 2 ^ B * (2 ^ 1 * M) = 2 ^ (B + 1) * M by ring]; exact hc₀
  · rw [pow_one]
  · rw [hn₁]; rfl
  · rw [hn₁]; rfl
  · rw [hn₂]; rfl
  · rw [hn₂]; rfl

/-! ### One reduction for any descending family inside `4ℕ` -/

/-- Every member of `X` has a smaller positive helper in `4ℕ` whose link gives its link. -/
def Descends (X : ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ w, X w →
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P g → G P w)

theorem links_off {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X : ℕ → Prop}
    (hX : Descends X) (rule : ∀ w, EG w → 4 ∣ w → ¬ X w → G P w) :
    ∀ w, 0 < w → 4 ∣ w → G P w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw h4
    by_cases h3 : 3 ∣ w
    · obtain ⟨q, rfl⟩ := h3
      exact (link_two_three inv q (by omega)).mpr (ih (2 * q) (by omega) (by omega) (by omega))
    · by_cases hmeet : ∃ t, shortcutStep^[t] (4 * w - 1) = shortcutStep^[t + 1] (8 * w - 1)
      · obtain ⟨t, ht⟩ := hmeet
        exact (meet_iff inv w t ht).mp
      · obtain ⟨a, m, hm, hw'⟩ := Nat.exists_eq_two_pow_mul_odd (n := w) (by omega)
        have hm' : m % 2 = 1 := Nat.odd_iff.mp hm
        have hodd : (3 ^ a * m) % 2 = 1 :=
          Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul hm)
        rcases (by omega : (3 ^ a * m) % 4 = 1 ∨ (3 ^ a * m) % 4 = 3) with h1 | h3'
        · by_cases hx : X w
          · obtain ⟨g, hgpos, hglt, hg4, himp⟩ := hX P inv w hx
            exact himp (ih g hglt hgpos hg4)
          · exact rule w ⟨hw, h3, ⟨a, m, hm', h1, hw'⟩, fun t ht => hmeet ⟨t, ht⟩⟩ h4 hx
        · subst hw'
          exact (link_free inv hm' h3').mp

/-- **Collatz ⇔ the link on `E_G ∩ 4ℕ` minus any descending family.** -/
theorem collatz_iff_link_off {X : ℕ → Prop} (hX : Descends X) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG w → 4 ∣ w → ¬ X w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro H w hE _ _ _
    exact H _ (by have := hE.1; omega)
  · intro H
    rw [ForwardLinkOnEGFour.collatz_iff_link_on_EG_four]
    intro w hE h4
    exact links_off TowerJumpLevelFour.reaches_invariant hX H w hE.1 h4

/-- All landed transfer families inside `4ℕ`. -/
def AllFour (w : ℕ) : Prop :=
  OneArmPosShadowFour w ∨ NegCycleFour w ∨ AnyBranchTransferFour w ∨ MergeFour w

theorem descends_all : Descends AllFour := by
  intro P inv w h
  rcases h with h | h | h | h
  · obtain ⟨g, a, b, c, hiff⟩ := oneArmPosShadowFour_transfer inv h
    exact ⟨g, a, b, c, hiff.mpr⟩
  · obtain ⟨g, a, b, c, hiff⟩ := negCycleFour_transfer inv h
    exact ⟨g, a, b, c, hiff.mpr⟩
  · obtain ⟨g, a, b, c, hiff⟩ := branchTransferFour_transfer inv h
    exact ⟨g, a, b, c, hiff.mpr⟩
  · exact mergeFour_transfer inv h

/-- The residual set after all landed families. -/
def EG4Core (w : ℕ) : Prop := EG w ∧ 4 ∣ w ∧ ¬ AllFour w

/-- **Collatz ⇔ the one-step link on `EG4Core`.** -/
theorem collatz_iff_link_on_EG4Core :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG4Core w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  rw [collatz_iff_link_off descends_all]
  constructor
  · intro H w h
    exact H w h.1 h.2.1 h.2.2
  · intro H w a b c
    exact H w ⟨a, b, c⟩

theorem core_sub_branches {w : ℕ} (h : EG4Core w) : EG4OffBranches w :=
  ⟨⟨h.1, h.2.1, fun hp => h.2.2 (Or.inl (oneArmPosShadowFour_of_posShadowFour hp)),
      fun hn => h.2.2 (Or.inr (Or.inl (negCycleFour_of_negShadowFour hn)))⟩,
    fun ho => h.2.2 (Or.inl ho), fun hb => h.2.2 (Or.inr (Or.inr (Or.inl hb)))⟩

theorem core_sub_merge {w : ℕ} (h : EG4Core w) : EG4OffMerge w :=
  ⟨⟨h.1, h.2.1, fun hp => h.2.2 (Or.inl (oneArmPosShadowFour_of_posShadowFour hp)),
      fun hn => h.2.2 (Or.inr (Or.inl (negCycleFour_of_negShadowFour hn)))⟩,
    fun hm => h.2.2 (Or.inr (Or.inr (Or.inr hm)))⟩

/-! ### Lean-checked members of `E_G ∩ 4ℕ` in the two new cycle families -/

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem five_wit_L : fastStep^[206] 38654704591 = 1 := by
  have c1 : fastStep^[20] 38654704591 = 725594092 := rfl
  have c2 : fastStep^[40] 38654704591 = 122582263 :=
    step_chain rfl c1 (show fastStep^[20] 725594092 = 122582263 from rfl)
  have c3 : fastStep^[60] 38654704591 = 2301013 :=
    step_chain rfl c2 (show fastStep^[20] 122582263 = 2301013 from rfl)
  have c4 : fastStep^[80] 38654704591 = 179 :=
    step_chain rfl c3 (show fastStep^[20] 2301013 = 179 from rfl)
  have c5 : fastStep^[100] 38654704591 = 4 :=
    step_chain rfl c4 (show fastStep^[20] 179 = 4 from rfl)
  have c6 : fastStep^[120] 38654704591 = 1 :=
    step_chain rfl c5 (show fastStep^[20] 4 = 1 from rfl)
  have c7 : fastStep^[140] 38654704591 = 1 :=
    step_chain rfl c6 (show fastStep^[20] 1 = 1 from rfl)
  have c8 : fastStep^[160] 38654704591 = 1 :=
    step_chain rfl c7 (show fastStep^[20] 1 = 1 from rfl)
  have c9 : fastStep^[180] 38654704591 = 1 :=
    step_chain rfl c8 (show fastStep^[20] 1 = 1 from rfl)
  have c10 : fastStep^[200] 38654704591 = 1 :=
    step_chain rfl c9 (show fastStep^[20] 1 = 1 from rfl)
  have c11 : fastStep^[206] 38654704591 = 1 :=
    step_chain rfl c10 (show fastStep^[6] 1 = 1 from rfl)
  exact c11

private theorem five_wit_U : fastStep^[207] 77309409183 = 2 := by
  have c1 : fastStep^[20] 77309409183 = 13060693654 := rfl
  have c2 : fastStep^[40] 77309409183 = 2206480702 :=
    step_chain rfl c1 (show fastStep^[20] 13060693654 = 2206480702 from rfl)
  have c3 : fastStep^[60] 77309409183 = 3354876458 :=
    step_chain rfl c2 (show fastStep^[20] 2206480702 = 3354876458 from rfl)
  have c4 : fastStep^[80] 77309409183 = 20991656 :=
    step_chain rfl c3 (show fastStep^[20] 3354876458 = 20991656 from rfl)
  have c5 : fastStep^[100] 77309409183 = 43784 :=
    step_chain rfl c4 (show fastStep^[20] 20991656 = 43784 from rfl)
  have c6 : fastStep^[120] 77309409183 = 823 :=
    step_chain rfl c5 (show fastStep^[20] 43784 = 823 from rfl)
  have c7 : fastStep^[140] 77309409183 = 47 :=
    step_chain rfl c6 (show fastStep^[20] 823 = 47 from rfl)
  have c8 : fastStep^[160] 77309409183 = 668 :=
    step_chain rfl c7 (show fastStep^[20] 47 = 668 from rfl)
  have c9 : fastStep^[180] 77309409183 = 3077 :=
    step_chain rfl c8 (show fastStep^[20] 668 = 3077 from rfl)
  have c10 : fastStep^[200] 77309409183 = 20 :=
    step_chain rfl c9 (show fastStep^[20] 3077 = 20 from rfl)
  have c11 : fastStep^[207] 77309409183 = 2 :=
    step_chain rfl c10 (show fastStep^[7] 20 = 2 from rfl)
  exact c11

private theorem five_seed_1 : negStep^[21] 1073 = 10 := by
  have c1 : negStep^[20] 1073 = 20 := rfl
  have c2 : negStep^[21] 1073 = 10 :=
    step_chain rfl c1 (show negStep^[1] 20 = 10 from rfl)
  exact c2

private theorem five_seed_2 : negStep^[32] 2145 = 7 := by
  have c1 : negStep^[20] 2145 = 362 := rfl
  have c2 : negStep^[32] 2145 = 7 :=
    step_chain rfl c1 (show negStep^[12] 362 = 7 from rfl)
  exact c2

private theorem sev_wit_L : fastStep^[311] 75144747799903 = 1 := by
  have c1 : fastStep^[20] 75144747799903 = 470184984508 := rfl
  have c2 : fastStep^[40] 75144747799903 = 238299921377 :=
    step_chain rfl c1 (show fastStep^[20] 470184984508 = 238299921377 from rfl)
  have c3 : fastStep^[60] 75144747799903 = 40258518385 :=
    step_chain rfl c2 (show fastStep^[20] 238299921377 = 40258518385 from rfl)
  have c4 : fastStep^[80] 75144747799903 = 2267098670 :=
    step_chain rfl c3 (show fastStep^[20] 40258518385 = 2267098670 from rfl)
  have c5 : fastStep^[100] 75144747799903 = 127668295 :=
    step_chain rfl c4 (show fastStep^[20] 2267098670 = 127668295 from rfl)
  have c6 : fastStep^[120] 75144747799903 = 582345494 :=
    step_chain rfl c5 (show fastStep^[20] 127668295 = 582345494 from rfl)
  have c7 : fastStep^[140] 75144747799903 = 32793922 :=
    step_chain rfl c6 (show fastStep^[20] 582345494 = 32793922 from rfl)
  have c8 : fastStep^[160] 75144747799903 = 615581 :=
    step_chain rfl c7 (show fastStep^[20] 32793922 = 615581 from rfl)
  have c9 : fastStep^[180] 75144747799903 = 103999 :=
    step_chain rfl c8 (show fastStep^[20] 615581 = 103999 from rfl)
  have c10 : fastStep^[200] 75144747799903 = 158132 :=
    step_chain rfl c9 (show fastStep^[20] 103999 = 158132 from rfl)
  have c11 : fastStep^[220] 75144747799903 = 26720 :=
    step_chain rfl c10 (show fastStep^[20] 158132 = 26720 from rfl)
  have c12 : fastStep^[240] 75144747799903 = 506 :=
    step_chain rfl c11 (show fastStep^[20] 26720 = 506 from rfl)
  have c13 : fastStep^[260] 75144747799903 = 263 :=
    step_chain rfl c12 (show fastStep^[20] 506 = 263 from rfl)
  have c14 : fastStep^[280] 75144747799903 = 3644 :=
    step_chain rfl c13 (show fastStep^[20] 263 = 3644 from rfl)
  have c15 : fastStep^[300] 75144747799903 = 23 :=
    step_chain rfl c14 (show fastStep^[20] 3644 = 23 from rfl)
  have c16 : fastStep^[311] 75144747799903 = 1 :=
    step_chain rfl c15 (show fastStep^[11] 23 = 1 from rfl)
  exact c16

private theorem sev_wit_U : fastStep^[312] 150289495599807 = 2 := by
  have c1 : fastStep^[20] 150289495599807 = 228509902470754 := rfl
  have c2 : fastStep^[40] 150289495599807 = 52955538083 :=
    step_chain rfl c1 (show fastStep^[20] 228509902470754 = 52955538083 from rfl)
  have c3 : fastStep^[60] 150289495599807 = 8946337420 :=
    step_chain rfl c2 (show fastStep^[20] 52955538083 = 8946337420 from rfl)
  have c4 : fastStep^[80] 150289495599807 = 167933236 :=
    step_chain rfl c3 (show fastStep^[20] 8946337420 = 167933236 from rfl)
  have c5 : fastStep^[100] 150289495599807 = 9456913 :=
    step_chain rfl c4 (show fastStep^[20] 167933236 = 9456913 from rfl)
  have c6 : fastStep^[120] 150289495599807 = 177518 :=
    step_chain rfl c5 (show fastStep^[20] 9456913 = 177518 from rfl)
  have c7 : fastStep^[140] 150289495599807 = 29992 :=
    step_chain rfl c6 (show fastStep^[20] 177518 = 29992 from rfl)
  have c8 : fastStep^[160] 150289495599807 = 15227 :=
    step_chain rfl c7 (show fastStep^[20] 29992 = 15227 from rfl)
  have c9 : fastStep^[180] 150289495599807 = 7721 :=
    step_chain rfl c8 (show fastStep^[20] 15227 = 7721 from rfl)
  have c10 : fastStep^[200] 150289495599807 = 35228 :=
    step_chain rfl c9 (show fastStep^[20] 7721 = 35228 from rfl)
  have c11 : fastStep^[220] 150289495599807 = 17860 :=
    step_chain rfl c10 (show fastStep^[20] 35228 = 17860 from rfl)
  have c12 : fastStep^[240] 150289495599807 = 38 :=
    step_chain rfl c11 (show fastStep^[20] 17860 = 38 from rfl)
  have c13 : fastStep^[260] 150289495599807 = 2 :=
    step_chain rfl c12 (show fastStep^[20] 38 = 2 from rfl)
  have c14 : fastStep^[280] 150289495599807 = 2 :=
    step_chain rfl c13 (show fastStep^[20] 2 = 2 from rfl)
  have c15 : fastStep^[300] 150289495599807 = 2 :=
    step_chain rfl c14 (show fastStep^[20] 2 = 2 from rfl)
  have c16 : fastStep^[312] 150289495599807 = 2 :=
    step_chain rfl c15 (show fastStep^[12] 2 = 2 from rfl)
  exact c16

private theorem sev_seed_1 : negStep^[18] 10913 = 91 := by
  have c1 : negStep^[18] 10913 = 91 := rfl
  exact c1

private theorem sev_seed_2 : negStep^[35] 21825 = 82 := by
  have c1 : negStep^[20] 21825 = 33182 := rfl
  have c2 : negStep^[35] 21825 = 82 :=
    step_chain rfl c1 (show negStep^[15] 33182 = 82 from rfl)
  exact c2

/-- `w = 9663676148 = 4 (2^27 · 18 - 67) ∈ E_G ∩ 4ℕ` lies in the `5, 7, 10` family. -/
theorem strict_negCycle_five : ∃ w, EG w ∧ 4 ∣ w ∧ NegCycleFour w := by
  refine ⟨9663676148, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 2415919037, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 206) five_wit_L five_wit_U
  · refine ⟨27, 2, 67, 21, 32, 3, 2, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, ?_, ?_, ?_⟩
    · show negStep^[3] (negStep^[21] 1073) = negStep^[21] 1073
      rw [five_seed_1]; rfl
    · show negOddCount 3 (negStep^[21] 1073) = 2
      rw [five_seed_1]; rfl
    · show negStep^[3] (negStep^[32] 2145) = negStep^[32] 2145
      rw [five_seed_2]; rfl
    · show negOddCount 3 (negStep^[32] 2145) = 2
      rw [five_seed_2]; rfl

/-- `w = 18786186949976 = 4 (2^30 · 4374 - 682) ∈ E_G ∩ 4ℕ` lies in the `17`-cycle family. -/
theorem strict_negCycle_seventeen : ∃ w, EG w ∧ 4 ∣ w ∧ NegCycleFour w := by
  refine ⟨18786186949976, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨3, 2348273368747, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 311) sev_wit_L sev_wit_U
  · refine ⟨30, 2, 682, 18, 35, 11, 7, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, ?_, ?_, ?_⟩
    · show negStep^[11] (negStep^[18] 10913) = negStep^[18] 10913
      rw [sev_seed_1]; rfl
    · show negOddCount 11 (negStep^[18] 10913) = 7
      rw [sev_seed_1]; rfl
    · show negStep^[11] (negStep^[35] 21825) = negStep^[35] 21825
      rw [sev_seed_2]; rfl
    · show negOddCount 11 (negStep^[35] 21825) = 7
      rw [sev_seed_2]; rfl

#print axioms collatz_iff_link_on_EG4Core
#print axioms negCycleFour_transfer
#print axioms strict_negCycle_five
#print axioms strict_negCycle_seventeen

end CollatzConjecture.ForwardLinkOnEGFourCycles
