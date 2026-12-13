import Collatz.Community.Ledger.ForwardLinkOnEGFourShadows

/-!
# A helper family on `E_G ∩ 4ℕ` with helpers in `4ℕ`: the `(6, R)` merge family

Builds on `ForwardLinkOnEGFourShadows.collatz_iff_link_on_EG_four_off_shadows`. All the earlier
helper certificates (`LinkHelperClasses`, `LinkHelperWords`, `LinkHelperWordsDepth12/13`,
`LinkParametricCrest`) call the link `G` at helpers of any residue, so they need the link on all
of `EG` and do not plug into the induction over `4ℕ`. Here the helper is itself a multiple of 4.

For `w = 128 t + 52` (so `w = 4 w'`, `w' = 32 t + 13`) put `g = 108 t + 44 = (27 w + 4) / 32`.
Then `4 ∣ g`, `0 < g < w`, and exactly:
* lower arm: `T^6 (4w-1) = T (4g-1) = 648 t + 263` (six forward steps, one backward odd step);
* the helper link `G g` sends `P (4g-1)` to `P (8g-1)`, and `8g-1 = 27 w'`;
* upper arm: `T^5 (8w-1) = 243 w' - 1`.
So `G g → G w` whenever `27 w'` and `243 w' - 1` merge at equal clocks.

`MergeFour w` asks for such a merge with matched slopes (`oddCount` differs by exactly 2). With
matched slopes the merge is an affine identity on the whole cylinder `w' mod 2^k`, i.e. a class-wide
certificate at depth `k + 2`, never a coincidence in the `1, 2` cycle. The clock `k` is unbounded.

* `mergeFour_transfer`: `MergeFour w → ∃ g, 0 < g < w, 4 ∣ g, G P g → G P w`.
* `collatz_iff_link_on_EG_four_off_merge`: Collatz ⇔ the link on `EG4OffMerge`
  (= `EG4OffShadows` minus `MergeFour`).
* `strict_mergeFour`: `w = 9524 ∈ E_G ∩ 4ℕ` with `MergeFour` at `k = 15`.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourMerge

open ForwardLinkOnEG ForwardLinkOnEGFourShadows

/-- The `(6, R)` merge family: `w ≡ 52 mod 128` and `27 w'`, `243 w' - 1` (`w' = w / 4`) merge at
equal clocks with matched slopes. -/
def MergeFour (w : ℕ) : Prop :=
  w % 128 = 52 ∧ ∃ k, shortcutStep^[k] (27 * (w / 4)) = shortcutStep^[k] (243 * (w / 4) - 1) ∧
    oddCount k (27 * (w / 4)) = oddCount k (243 * (w / 4) - 1) + 2

private theorem s_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep_eq_fast]; unfold fastStep; rw [if_neg (by omega)]

private theorem s_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [shortcutStep_eq_fast]; unfold fastStep; rw [if_pos h]

private theorem odd_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n m : ℕ}
    (h : n % 2 = 1) (hm : m = (3 * n + 1) / 2) : P n ↔ P m := by
  rw [inv n, s_odd h, hm]

private theorem even_link {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {n m : ℕ}
    (h : n % 2 = 0) (hm : m = n / 2) : P n ↔ P m := by
  rw [inv n, s_even h, hm]

theorem mergeFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ}
    (h : MergeFour w) : ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P g → G P w) := by
  obtain ⟨hw, k, hk, -⟩ := h
  obtain ⟨t, rfl⟩ : ∃ t, w = 128 * t + 52 := ⟨w / 128, by omega⟩
  refine ⟨108 * t + 44, by omega, by omega, ⟨27 * t + 11, by ring⟩, ?_⟩
  intro hg
  unfold G at hg ⊢
  intro hlo
  have hw4 : (128 * t + 52) / 4 = 32 * t + 13 := by omega
  rw [hw4] at hk
  have l1 : P (512 * t + 207) ↔ P (768 * t + 311) :=
    odd_link inv (n := 512 * t + 207) (m := 768 * t + 311) (by omega) (by omega)
  have l2 : P (768 * t + 311) ↔ P (1152 * t + 467) :=
    odd_link inv (n := 768 * t + 311) (m := 1152 * t + 467) (by omega) (by omega)
  have l3 : P (1152 * t + 467) ↔ P (1728 * t + 701) :=
    odd_link inv (n := 1152 * t + 467) (m := 1728 * t + 701) (by omega) (by omega)
  have l4 : P (1728 * t + 701) ↔ P (2592 * t + 1052) :=
    odd_link inv (n := 1728 * t + 701) (m := 2592 * t + 1052) (by omega) (by omega)
  have l5 : P (2592 * t + 1052) ↔ P (1296 * t + 526) :=
    even_link inv (n := 2592 * t + 1052) (m := 1296 * t + 526) (by omega) (by omega)
  have l6 : P (1296 * t + 526) ↔ P (648 * t + 263) :=
    even_link inv (n := 1296 * t + 526) (m := 648 * t + 263) (by omega) (by omega)
  have l7 : P (432 * t + 175) ↔ P (648 * t + 263) :=
    odd_link inv (n := 432 * t + 175) (m := 648 * t + 263) (by omega) (by omega)
  have u1 : P (1024 * t + 415) ↔ P (1536 * t + 623) :=
    odd_link inv (n := 1024 * t + 415) (m := 1536 * t + 623) (by omega) (by omega)
  have u2 : P (1536 * t + 623) ↔ P (2304 * t + 935) :=
    odd_link inv (n := 1536 * t + 623) (m := 2304 * t + 935) (by omega) (by omega)
  have u3 : P (2304 * t + 935) ↔ P (3456 * t + 1403) :=
    odd_link inv (n := 2304 * t + 935) (m := 3456 * t + 1403) (by omega) (by omega)
  have u4 : P (3456 * t + 1403) ↔ P (5184 * t + 2105) :=
    odd_link inv (n := 3456 * t + 1403) (m := 5184 * t + 2105) (by omega) (by omega)
  have u5 : P (5184 * t + 2105) ↔ P (7776 * t + 3158) :=
    odd_link inv (n := 5184 * t + 2105) (m := 7776 * t + 3158) (by omega) (by omega)
  have m1 : P (27 * (32 * t + 13)) ↔ P (243 * (32 * t + 13) - 1) := by
    rw [OneFamilyChainEndToEnd.label_iterate inv k (27 * (32 * t + 13)), hk]
    exact (OneFamilyChainEndToEnd.label_iterate inv k _).symm
  have e0 : 4 * (128 * t + 52) - 1 = 512 * t + 207 := by omega
  have e1 : 4 * (108 * t + 44) - 1 = 432 * t + 175 := by omega
  have e2 : 8 * (108 * t + 44) - 1 = 27 * (32 * t + 13) := by omega
  have e3 : 243 * (32 * t + 13) - 1 = 7776 * t + 3158 := by omega
  have e4 : 8 * (128 * t + 52) - 1 = 1024 * t + 415 := by omega
  rw [e0] at hlo
  rw [e1, e2] at hg
  rw [e3] at m1
  rw [e4]
  have p1 : P (432 * t + 175) := l7.mpr (l6.mp (l5.mp (l4.mp (l3.mp (l2.mp (l1.mp hlo))))))
  exact u1.mpr (u2.mpr (u3.mpr (u4.mpr (u5.mpr (m1.mp (hg p1))))))

/-- The residual after removing the merge family. -/
def EG4OffMerge (w : ℕ) : Prop :=
  EG4OffShadows w ∧ ¬ MergeFour w

theorem links_of_EG_four_off_merge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG4OffMerge w → G P w) : ∀ w, 0 < w → 4 ∣ w → G P w := by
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
        · by_cases hp : PosShadowFour w
          · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := posShadowFour_transfer inv hp
            exact hiff.mpr (ih g hglt hgpos hg4)
          · by_cases hn : NegShadowFour w
            · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := negShadowFour_transfer inv hn
              exact hiff.mpr (ih g hglt hgpos hg4)
            · by_cases hf : MergeFour w
              · obtain ⟨g, hgpos, hglt, hg4, himp⟩ := mergeFour_transfer inv hf
                exact himp (ih g hglt hgpos hg4)
              · exact rule w
                  ⟨⟨⟨hw, h3, ⟨a, m, hm', h1, hw'⟩, fun t ht => hmeet ⟨t, ht⟩⟩, h4, hp, hn⟩, hf⟩
        · subst hw'
          exact (link_free inv hm' h3').mp

/-- **Collatz ⇔ the one-step link on `EG4OffMerge`** (`E_G ∩ 4ℕ` minus both shadow families
minus the `(6, R)` merge family). -/
theorem collatz_iff_link_on_EG_four_off_merge :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG4OffMerge w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro H w hE _
    exact H _ (by have := hE.1.1.1; omega)
  · intro H
    rw [ForwardLinkOnEGFour.collatz_iff_link_on_EG_four]
    intro w hE h4
    exact links_of_EG_four_off_merge TowerJumpLevelFour.reaches_invariant H w hE.1 h4

/-! ### Strictness: `9524 ∈ E_G ∩ 4ℕ` lies in `MergeFour` -/

private theorem step_chain' {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem wit_L : fastStep^[89] 38095 = 1 := by
  have c10 : fastStep^[10] 38095 = 81364 := rfl
  have c20 : fastStep^[20] 38095 = 2146 := step_chain' rfl c10 (show fastStep^[10] 81364 = 2146 from rfl)
  have c30 : fastStep^[30] 38095 = 512 := step_chain' rfl c20 (show fastStep^[10] 2146 = 512 from rfl)
  have c40 : fastStep^[40] 38095 = 2 := step_chain' rfl c30 (show fastStep^[10] 512 = 2 from rfl)
  have c50 : fastStep^[50] 38095 = 2 := step_chain' rfl c40 (show fastStep^[10] 2 = 2 from rfl)
  have c60 : fastStep^[60] 38095 = 2 := step_chain' rfl c50 (show fastStep^[10] 2 = 2 from rfl)
  have c70 : fastStep^[70] 38095 = 2 := step_chain' rfl c60 (show fastStep^[10] 2 = 2 from rfl)
  have c80 : fastStep^[80] 38095 = 2 := step_chain' rfl c70 (show fastStep^[10] 2 = 2 from rfl)
  have c89 : fastStep^[89] 38095 = 1 := step_chain' rfl c80 (show fastStep^[9] 2 = 1 from rfl)
  exact c89

private theorem wit_U : fastStep^[90] 76191 = 2 := by
  have c10 : fastStep^[10] 76191 = 488180 := rfl
  have c20 : fastStep^[20] 76191 = 115850 := step_chain' rfl c10 (show fastStep^[10] 488180 = 115850 from rfl)
  have c30 : fastStep^[30] 76191 = 3055 := step_chain' rfl c20 (show fastStep^[10] 115850 = 3055 from rfl)
  have c40 : fastStep^[40] 76191 = 6527 := step_chain' rfl c30 (show fastStep^[10] 3055 = 6527 from rfl)
  have c50 : fastStep^[50] 76191 = 13942 := step_chain' rfl c40 (show fastStep^[10] 6527 = 13942 from rfl)
  have c60 : fastStep^[60] 76191 = 1103 := step_chain' rfl c50 (show fastStep^[10] 13942 = 1103 from rfl)
  have c70 : fastStep^[70] 76191 = 262 := step_chain' rfl c60 (show fastStep^[10] 1103 = 262 from rfl)
  have c80 : fastStep^[80] 76191 = 7 := step_chain' rfl c70 (show fastStep^[10] 262 = 7 from rfl)
  have c90 : fastStep^[90] 76191 = 2 := step_chain' rfl c80 (show fastStep^[10] 7 = 2 from rfl)
  exact c90

theorem strict_mergeFour : ∃ w, EG w ∧ 4 ∣ w ∧ MergeFour w := by
  refine ⟨9524, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 2381, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 89) wit_L wit_U
  · refine ⟨by decide, 15, ?_, by decide⟩
    rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
    decide

end CollatzConjecture.ForwardLinkOnEGFourMerge
