import Collatz.Community.Ledger.LinkHelperWordsDepth14
import Collatz.Community.Ledger.LinkParametricCrest
import Collatz.Community.Ledger.ForwardLinkOnEGFourCycles

/-!
# One residual set for the link rule on `E_G`: all landed helper families together

`T = shortcutStep`, `G P w : P (4w-1) → P (8w-1)`, `EG = ForwardLinkOnEG.EG`.
The landed helper reductions of the link rule each end in their own residual set:
`LinkHelperWordsDepth14.Covered` (1090 certified classes, with `LinkHelperClasses`,
`LinkHelperWords`, depths 12 and 13 inside it), `LinkParametricCrest.EG_off certs381`, and the
families inside `4ℕ` (`ForwardLinkOnEGFourCycles.AllFour`). This file puts them under one
strong induction.

* `StrongHelper X`: for every shortcut-invariant `P` and every `w ∈ X`, the link at all smaller
  positive `g` gives the link at `w`. Any helper chain with strict descent has this form.
* `collatz_iff_link_off`: for a `StrongHelper` family `X`, Collatz ⇔ the link on `EG` minus `X`.
* `AllHelpers`, `strongHelper_all`, `EGCore = EG` minus `AllHelpers`, and
  `collatz_iff_link_on_EGCore`.
* `core_sub_param`, `core_not_covered`, `core_four`: `EGCore` lies inside `EG_off certs381`,
  outside the 1090 classes, and its multiples of four lie in `EG4Core`.

Nothing new is removed here; the file only joins the landed removals. The link on `EGCore`
stays open.
-/

namespace CollatzConjecture.LinkAllHelpersResidual

open ForwardLinkOnEG (G EG)

/-- The link at every smaller positive index gives the link at each member of `X`. -/
def StrongHelper (X : ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ w, X w →
    (∀ g, 0 < g → g < w → G P g) → G P w

theorem links_off {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {X : ℕ → Prop}
    (hX : StrongHelper X) (rule : ∀ w, EG w → ¬ X w → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hx : X v
    · exact hX P inv v hx (fun g hg hlt => ih g hlt hg)
    · by_cases h3 : 3 ∣ v
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (ForwardLinkOnEG.link_two_three inv q hq).mpr (ih (2 * q) (by omega) (by omega))
      · obtain ⟨a, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show v ≠ 0 by omega)
        have hm : m % 2 = 1 := Nat.odd_iff.mp hmo
        have hodd : (3 ^ a * m) % 2 = 1 :=
          Nat.odd_iff.mp (Odd.mul (Odd.pow (by decide)) hmo)
        by_cases h4 : (3 ^ a * m) % 4 = 3
        · exact (ForwardLinkOnEG.link_free inv hm h4).mp
        · have h1 : (3 ^ a * m) % 4 = 1 := by omega
          by_cases hmt : ∃ t, shortcutStep^[t] (4 * (2 ^ a * m) - 1) =
              shortcutStep^[t + 1] (8 * (2 ^ a * m) - 1)
          · obtain ⟨t, ht⟩ := hmt
            exact (ForwardLinkOnEG.meet_iff inv _ t ht).mp
          · exact rule _ ⟨hv, h3, ⟨a, m, hm, h1, rfl⟩, fun t ht => hmt ⟨t, ht⟩⟩ hx

/-- **Collatz ⇔ the link on `EG` minus any strong-helper family.** -/
theorem collatz_iff_link_off {X : ℕ → Prop} (hX : StrongHelper X) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG w → ¬ X w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro all w hw _ _
    exact all _ (by have := hw.1; omega)
  · intro rule
    refine DirectedFourForwardCover.collatz_iff_forward.mpr (fun u hu => ?_)
    have hG := links_off OneFamilyChainEndToEnd.reachesOne_shortcut_invariant hX rule
    exact ForwardLinkOnEG.forward_of_links u
      (hG u hu) (hG _ (by omega)) (hG _ (by omega)) (hG _ (by omega))

/-- Every landed helper family of the link rule. -/
def AllHelpers (w : ℕ) : Prop :=
  LinkHelperWordsDepth14.Covered w ∨
    (∃ c ∈ LinkParametricCrest.certs381, c.Covers w) ∨
    ForwardLinkOnEGFourCycles.AllFour w

theorem strongHelper_all : StrongHelper AllHelpers := by
  intro P inv w h ih
  rcases h with h | ⟨c, hc, hcov⟩ | h
  · rcases h with (((⟨C, hC, t, ht, rfl⟩ | ⟨C, hC, t, ht, rfl⟩) | ⟨C, hC, t, ht, rfl⟩) |
        ⟨C, hC, t, ht, rfl⟩) | ⟨C, hC, t, ht, rfl⟩
    · exact LinkHelperClasses.cert_sound inv C (LinkHelperClasses.certs_valid C hC) t ht ih
    · exact LinkHelperWords.cert_sound inv C (LinkHelperWords.certs_valid C hC) t ht ih
    · exact LinkHelperWords.cert_sound inv C (LinkHelperWordsDepth12.certs_valid C hC) t ht ih
    · exact LinkHelperWords.cert_sound inv C (LinkHelperWordsDepth13.certs_valid C hC) t ht ih
    · exact LinkHelperWords.cert_sound inv C (LinkHelperWordsDepth14.certs_valid C hC) t ht ih
  · exact LinkParametricCrest.ParamCert.sound inv
      (LinkParametricCrest.certs381_valid c hc) hcov (fun g hlt hg => ih g hg hlt)
  · obtain ⟨g, hg, hlt, -, himp⟩ := ForwardLinkOnEGFourCycles.descends_all P inv w h
    exact himp (ih g hg hlt)

/-- The residual set after every landed helper family. -/
def EGCore (w : ℕ) : Prop := EG w ∧ ¬ AllHelpers w

/-- **Collatz ⇔ the one-step link on `EGCore`.** -/
theorem collatz_iff_link_on_EGCore :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EGCore w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  rw [collatz_iff_link_off strongHelper_all]
  constructor
  · intro H w h
    exact H w h.1 h.2
  · intro H w a b
    exact H w ⟨a, b⟩

theorem core_sub_param {w : ℕ} (h : EGCore w) :
    LinkParametricCrest.EG_off LinkParametricCrest.certs381 w :=
  ⟨h.1, fun c hc hcov => h.2 (Or.inr (Or.inl ⟨c, hc, hcov⟩))⟩

theorem core_not_covered {w : ℕ} (h : EGCore w) : ¬ LinkHelperWordsDepth14.Covered w :=
  fun hc => h.2 (Or.inl hc)

theorem core_four {w : ℕ} (h : EGCore w) (h4 : 4 ∣ w) : ForwardLinkOnEGFourCycles.EG4Core w :=
  ⟨h.1, h4, fun ha => h.2 (Or.inr (Or.inr ha))⟩

#print axioms collatz_iff_link_on_EGCore

end CollatzConjecture.LinkAllHelpersResidual
