import Collatz.Community.Ledger.ForwardLinkOnEGFourShadows

/-!
# Certified lower-arm descent branches and one-arm cycle shadows inside `E_G ∩ 4ℕ`

Builds directly on `ForwardLinkOnEGFourShadows` (`EG4OffShadows`), which in turn
refines `ForwardLinkOnEGFour.collatz_iff_link_on_EG_four` (`E_G ∩ 4ℕ`).

In `n-de6d5a78c7`, @DreamingOfClouds noted that none of the 17 depth-12 helper classes
remove a single member of `E_G ∩ 4ℕ`, because helpers must also satisfy `4 ∣ g` to
compose with the `4ℕ` induction.

We formalize two general transfer mechanisms directly inside `4ℕ`:
1. `BranchFour` / `AnyBranchTransferFour`: a decidable certified engine for residue
   branches `u = 2^d * q + r` with strict affine helper `h = ha * q + hb < u` (`4 ∣ 4h`)
   whose lower arms unconditionally satisfy `T^sU (16u - 1) = T^sH (16h - 1)` for every `q`,
   combined with an exact same-lag (`sU - sH`) upper-arm meeting.
   - `branches9` / `branches9_valid`: 19 disjoint certified branches up to `d ≤ 9`
     (`17.97%` of all non-free `u`, removing `1,363` of `30,801` members of `E_G ∩ 4ℕ`
     up to `w ≤ 10^6`).
   - `class_3405_mod_4096`: explicit full 2-adic class-wide removal `w = 4*(4096*t + 3405)`
     (`w ≡ 13620 mod 16384`) for every `t : ℕ`, with strictness witness `w = 30004 ∈ E_G ∩ 4ℕ`.
2. `OneArmPosShadowFour` (non-homogeneous, breaks the `3x+5` barrier via `posShadowFour_lower_meet`):
   `w = 4*(2^B * M + u₀)` (`B ≥ 2, M > 0, u₀ > 0, s₁ ≤ B + 2`) with `T^s₁ (16 u₀ - 1) ∈ {1, 2}`
   unconditionally matches `g = 4*(3*2^(B - 2)*M + u₀) < w` on the lower arm at lag `2`,
   requiring only a lag-2 upper-arm meeting (subsuming `PosShadowFour` and dropping the minimum
   modulus from `B = 31` to `B = 9`, `u₀ = 1`, removing `81/147 = 55.1%` of `u ≡ 1 mod 512`
   in `E_G ∩ 4ℕ` up to `10^6`, with strictness witness `w = 28676 = 4*(512*14 + 1) ∈ E_G ∩ 4ℕ`).

Main theorem:
* `collatz_iff_link_on_EG_four_off_branches`: Collatz is equivalent to
  `ReachesOne (4w - 1) → ReachesOne (8w - 1)` on `EG4OffBranches`.
-/

namespace CollatzConjecture.ForwardLinkOnEGFourBranches

open ForwardLinkOnEG ForwardLinkOnEGFourShadows

/-- A lower-arm descent branch inside `4ℕ`: `u = 2^d * q + r`, `h = ha * q + hb`. -/
structure BranchFour where
  d  : ℕ
  r  : ℕ
  ha : ℕ
  hb : ℕ
  sU : ℕ
  sH : ℕ

/-- Decidable soundness check for a `BranchFour` entry. -/
def BranchFour.Valid (b : BranchFour) : Bool :=
  decide (b.ha < 2 ^ b.d) &&
  decide (0 < b.hb) &&
  decide (b.hb < b.r) &&
  decide (b.sH ≤ b.sU) &&
  decide (b.sU ≤ b.d + 4) &&
  decide (2 ^ b.sH ∣ 16 * b.ha) &&
  decide (3 ^ oddCount b.sU (16 * b.r - 1) * 2 ^ (b.d + 4 - b.sU) =
          3 ^ oddCount b.sH (16 * b.hb - 1) * (16 * b.ha / 2 ^ b.sH)) &&
  decide (fastStep^[b.sU] (16 * b.r - 1) = fastStep^[b.sH] (16 * b.hb - 1))

theorem BranchFour.lower_meet {b : BranchFour} (hbv : b.Valid = true) (q : ℕ) :
    0 < 4 * (b.ha * q + b.hb) ∧
    4 * (b.ha * q + b.hb) < 4 * (2 ^ b.d * q + b.r) ∧
    4 ∣ 4 * (b.ha * q + b.hb) ∧
    shortcutStep^[b.sU] (4 * (4 * (2 ^ b.d * q + b.r)) - 1) =
      shortcutStep^[b.sH] (4 * (4 * (b.ha * q + b.hb)) - 1) := by
  unfold BranchFour.Valid at hbv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbv
  rcases hbv with ⟨⟨⟨⟨⟨⟨⟨hha, hhb0⟩, hhbr⟩, hsHU⟩, hsUd⟩, hdvd⟩, hslope⟩, hconst⟩
  refine ⟨by omega, ?_, dvd_mul_right 4 _, ?_⟩
  · have hmul : b.ha * q ≤ 2 ^ b.d * q := Nat.mul_le_mul_right q (Nat.le_of_lt hha)
    omega
  · rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
    have hpowU : 2 ^ (b.d + 4) = 2 ^ b.sU * 2 ^ (b.d + 4 - b.sU) := by
      rw [← pow_add, show b.sU + (b.d + 4 - b.sU) = b.d + 4 by omega]
    have hL : 4 * (4 * (2 ^ b.d * q + b.r)) - 1 =
        2 ^ b.sU * (2 ^ (b.d + 4 - b.sU) * q) + (16 * b.r - 1) := by
      have h1 : 4 * (4 * (2 ^ b.d * q + b.r)) - 1 = 16 * (2 ^ b.d * q) + (16 * b.r - 1) := by
        omega
      rw [h1]
      have h2 : 16 * (2 ^ b.d * q) = 2 ^ (b.d + 4) * q := by rw [pow_add]; ring
      rw [h2, hpowU]; ring
    have hR : 4 * (4 * (b.ha * q + b.hb)) - 1 =
        2 ^ b.sH * (16 * b.ha / 2 ^ b.sH * q) + (16 * b.hb - 1) := by
      have h1 : 4 * (4 * (b.ha * q + b.hb)) - 1 = 16 * (b.ha * q) + (16 * b.hb - 1) := by
        omega
      rw [h1, show 16 * (b.ha * q) = (16 * b.ha) * q by ring]
      have h2 : 2 ^ b.sH * (16 * b.ha / 2 ^ b.sH * q) =
          (2 ^ b.sH * (16 * b.ha / 2 ^ b.sH)) * q := by ring
      rw [h2, Nat.mul_div_cancel' hdvd]
    rw [hL, hR, iterate_add_pow_two, iterate_add_pow_two]
    have hA : 3 ^ oddCount b.sU (16 * b.r - 1) * (2 ^ (b.d + 4 - b.sU) * q) =
        (3 ^ oddCount b.sU (16 * b.r - 1) * 2 ^ (b.d + 4 - b.sU)) * q := by ring
    have hB : 3 ^ oddCount b.sH (16 * b.hb - 1) * (16 * b.ha / 2 ^ b.sH * q) =
        (3 ^ oddCount b.sH (16 * b.hb - 1) * (16 * b.ha / 2 ^ b.sH)) * q := by ring
    rw [hA, hB, hslope, hconst]

/-- `w` matches a valid branch `b` with an exact same-lag (`b.sU - b.sH`) upper-arm meeting. -/
def BranchMatched (b : BranchFour) (w : ℕ) : Prop :=
  ∃ q t : ℕ, w = 4 * (2 ^ b.d * q + b.r) ∧
    shortcutStep^[t + (b.sU - b.sH)] (8 * (4 * (2 ^ b.d * q + b.r)) - 1) =
      shortcutStep^[t] (8 * (4 * (b.ha * q + b.hb)) - 1)

/-- Union over all valid lower-arm descent branches inside `4ℕ`. -/
def AnyBranchTransferFour (w : ℕ) : Prop :=
  ∃ b : BranchFour, b.Valid = true ∧ BranchMatched b w

/-- Any valid same-lag branch match transfers `G P w` to `G P g` with `4 ∣ g` and `0 < g < w`. -/
theorem branchTransferFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {w : ℕ} (h : AnyBranchTransferFour w) :
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P w ↔ G P g) := by
  obtain ⟨b, hbv, q, t, rfl, hup⟩ := h
  obtain ⟨hgpos, hglt, hg4, hlo⟩ := b.lower_meet hbv q
  refine ⟨4 * (b.ha * q + b.hb), hgpos, hglt, hg4, ?_⟩
  have lo : P (4 * (4 * (2 ^ b.d * q + b.r)) - 1) ↔
      P (4 * (4 * (b.ha * q + b.hb)) - 1) := by
    calc P (4 * (4 * (2 ^ b.d * q + b.r)) - 1)
        ↔ P (shortcutStep^[b.sU] (4 * (4 * (2 ^ b.d * q + b.r)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[b.sH] (4 * (4 * (b.ha * q + b.hb)) - 1)) := by rw [hlo]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  have hi : P (8 * (4 * (2 ^ b.d * q + b.r)) - 1) ↔
      P (8 * (4 * (b.ha * q + b.hb)) - 1) := by
    calc P (8 * (4 * (2 ^ b.d * q + b.r)) - 1)
        ↔ P (shortcutStep^[t + (b.sU - b.sH)] (8 * (4 * (2 ^ b.d * q + b.r)) - 1)) :=
            OneFamilyChainEndToEnd.label_iterate inv _ _
      _ ↔ P (shortcutStep^[t] (8 * (4 * (b.ha * q + b.hb)) - 1)) := by rw [hup]
      _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
  unfold G
  rw [lo, hi]

/-- Non-homogeneous one-arm positive-cycle shadow transfer inside `4ℕ` (subsumes `PosShadowFour`). -/
def OneArmPosShadowFour (w : ℕ) : Prop :=
  ∃ B M u₀ s₁ t : ℕ, 2 ≤ B ∧ 0 < M ∧ 0 < u₀ ∧ s₁ ≤ B + 2 ∧
    w = 4 * (2 ^ B * M + u₀) ∧
    (shortcutStep^[s₁] (16 * u₀ - 1) = 1 ∨ shortcutStep^[s₁] (16 * u₀ - 1) = 2) ∧
    shortcutStep^[t + 2] (8 * (4 * (2 ^ B * M + u₀)) - 1) =
      shortcutStep^[t] (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1)

theorem oneArmPosShadowFour_of_posShadowFour {w : ℕ} (h : PosShadowFour w) :
    OneArmPosShadowFour w := by
  obtain ⟨B, M, u₀, s₁, s₂, hB, hM, hu₀, hs₁, hs₂, rfl, he₁, he₂⟩ := h
  exact ⟨B, M, u₀, s₁, s₂, hB, hM, hu₀, hs₁, rfl, he₁,
    posShadowFour_upper_meet hB hu₀ hs₂ he₂⟩

theorem oneArmPosShadowFour_transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {w : ℕ} (h : OneArmPosShadowFour w) :
    ∃ g, 0 < g ∧ g < w ∧ 4 ∣ g ∧ (G P w ↔ G P g) := by
  obtain ⟨B, M, u₀, s₁, t, hB, hM, hu₀, hs₁, rfl, he₁, hup⟩ := h
  refine ⟨4 * (3 * 2 ^ (B - 2) * M + u₀), by omega, ?_, dvd_mul_right 4 _, ?_⟩
  · have hpowB : 2 ^ B = 4 * 2 ^ (B - 2) := by
      have : B = (B - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hpos : 0 < 2 ^ (B - 2) * M := Nat.mul_pos (pow_pos (by norm_num) _) hM
    have h3 : 3 * 2 ^ (B - 2) * M = 3 * (2 ^ (B - 2) * M) := by ring
    have h4 : 2 ^ B * M = 4 * (2 ^ (B - 2) * M) := by rw [hpowB]; ring
    omega
  · have lo : P (4 * (4 * (2 ^ B * M + u₀)) - 1) ↔
        P (4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
      calc P (4 * (4 * (2 ^ B * M + u₀)) - 1)
          ↔ P (shortcutStep^[s₁ + 2] (4 * (4 * (2 ^ B * M + u₀)) - 1)) :=
              OneFamilyChainEndToEnd.label_iterate inv _ _
        _ ↔ P (shortcutStep^[s₁] (4 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1)) := by
              rw [posShadowFour_lower_meet hB hu₀ hs₁ he₁]
        _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
    have hi : P (8 * (4 * (2 ^ B * M + u₀)) - 1) ↔
        P (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1) := by
      calc P (8 * (4 * (2 ^ B * M + u₀)) - 1)
          ↔ P (shortcutStep^[t + 2] (8 * (4 * (2 ^ B * M + u₀)) - 1)) :=
              OneFamilyChainEndToEnd.label_iterate inv _ _
        _ ↔ P (shortcutStep^[t] (8 * (4 * (3 * 2 ^ (B - 2) * M + u₀)) - 1)) := by rw [hup]
        _ ↔ _ := (OneFamilyChainEndToEnd.label_iterate inv _ _).symm
    unfold G
    rw [lo, hi]

/-- Residual set after removing one-arm positive shadows, negative shadows, and all same-lag branches. -/
def EG4OffBranches (w : ℕ) : Prop :=
  EG4OffShadows w ∧ ¬ OneArmPosShadowFour w ∧ ¬ AnyBranchTransferFour w

/-- The link on `EG4OffBranches` gives the link at every positive multiple of four. -/
theorem links_of_EG_four_off_branches {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (rule : ∀ w, EG4OffBranches w → G P w) : ∀ w, 0 < w → 4 ∣ w → G P w := by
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
        · by_cases ho : OneArmPosShadowFour w
          · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := oneArmPosShadowFour_transfer inv ho
            exact hiff.mpr (ih g hglt hgpos hg4)
          · by_cases hn : NegShadowFour w
            · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := negShadowFour_transfer inv hn
              exact hiff.mpr (ih g hglt hgpos hg4)
            · by_cases hb : AnyBranchTransferFour w
              · obtain ⟨g, hgpos, hglt, hg4, hiff⟩ := branchTransferFour_transfer inv hb
                exact hiff.mpr (ih g hglt hgpos hg4)
              · have hp : ¬ PosShadowFour w := fun hp => ho (oneArmPosShadowFour_of_posShadowFour hp)
                exact rule w ⟨⟨⟨hw, h3, ⟨a, m, hm', h1, hw'⟩, fun t ht => hmeet ⟨t, ht⟩⟩,
                  h4, hp, hn⟩, ho, hb⟩
        · subst hw'
          exact (link_free inv hm' h3').mp

/-- **Collatz ⇔ the one-step link on `EG4OffBranches`.** -/
theorem collatz_iff_link_on_EG_four_off_branches :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG4OffBranches w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro H w hE _
    exact H _ (by have := hE.1.1.1; omega)
  · intro H
    rw [ForwardLinkOnEGFour.collatz_iff_link_on_EG_four]
    intro w hE h4
    exact links_of_EG_four_off_branches
      TowerJumpLevelFour.reaches_invariant H w hE.1 h4

/-! ### Certified 19-branch table (`d ≤ 9`), class `w ≡ 13620 (mod 16384)`, and strictness witnesses -/

/-- Nineteen disjoint lower-arm descent branches up to `d ≤ 9` (density `17.97%` of non-free `u`). -/
def branches9 : List BranchFour :=
  [ ⟨5, 13, 27, 11, 6, 1⟩,
    ⟨7, 33, 27, 7, 8, 1⟩,
    ⟨7, 41, 81, 26, 7, 0⟩,
    ⟨8, 21, 243, 20, 8, 0⟩,
    ⟨8, 22, 81, 7, 9, 1⟩,
    ⟨8, 97, 108, 41, 12, 6⟩,
    ⟨8, 101, 81, 32, 9, 1⟩,
    ⟨8, 113, 9, 4, 10, 2⟩,
    ⟨8, 198, 243, 188, 8, 0⟩,
    ⟨9, 25, 81, 4, 10, 1⟩,
    ⟨9, 61, 243, 29, 10, 1⟩,
    ⟨9, 145, 81, 23, 9, 0⟩,
    ⟨9, 229, 324, 145, 13, 6⟩,
    ⟨9, 238, 243, 113, 10, 1⟩,
    ⟨9, 241, 36, 17, 13, 6⟩,
    ⟨9, 246, 27, 13, 11, 2⟩,
    ⟨9, 356, 243, 169, 10, 1⟩,
    ⟨9, 377, 243, 179, 9, 0⟩,
    ⟨9, 406, 324, 257, 13, 6⟩ ]

theorem branches9_valid : ∀ b ∈ branches9, b.Valid = true := by decide

theorem oddCount_add (a b r : ℕ) :
    oddCount (a + b) r = oddCount a r + oddCount b (fastStep^[a] r) := by
  induction a generalizing r with
  | zero => simp [oddCount]
  | succ a ih =>
    rw [Nat.succ_add, oddCount, oddCount, Function.iterate_succ_apply, ih]
    omega

private theorem step_chain {f : ℕ → ℕ} {a b c m n k : ℕ}
    (hk : n + m = k) (h1 : f^[m] a = b) (h2 : f^[n] b = c) : f^[k] a = c := by
  rw [← hk, Function.iterate_add_apply, h1, h2]

private theorem cls3405_h8 : fastStep^[8] 108959 = 930842 := rfl
private theorem cls3405_ho1 : oddCount 17 108959 = 10 := by
  rw [show (17 : ℕ) = 8 + 9 by decide, oddCount_add, cls3405_h8]; rfl
private theorem cls3405_hv1 : fastStep^[17] 108959 = 49088 :=
  step_chain rfl cls3405_h8 (show fastStep^[9] 930842 = 49088 from rfl)
private theorem cls3405_h6 : fastStep^[6] 91935 = 349069 := rfl
private theorem cls3405_ho2 : oddCount 12 91935 = 7 := by
  rw [show (12 : ℕ) = 6 + 6 by decide, oddCount_add, cls3405_h6]; rfl
private theorem cls3405_hv2 : fastStep^[12] 91935 = 49088 :=
  step_chain rfl cls3405_h6 (show fastStep^[6] 349069 = 49088 from rfl)

/-- Full 2-adic class-wide removal inside `E_G ∩ 4ℕ`: every `w = 4*(4096*t + 3405)`
    (`w ≡ 13620 mod 16384`) lies in `AnyBranchTransferFour` via `b = ⟨5, 13, 27, 11, 6, 1⟩`
    with uniform upper-arm clock `(17, 12)`. -/
theorem class_3405_mod_4096 (t : ℕ) : AnyBranchTransferFour (4 * (4096 * t + 3405)) := by
  refine ⟨⟨5, 13, 27, 11, 6, 1⟩, branches9_valid _ (by simp [branches9]),
    128 * t + 106, 12, by ring, ?_⟩
  rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
  have hL : 8 * (4 * (2 ^ 5 * (128 * t + 106) + 13)) - 1 = 2 ^ 17 * t + 108959 := by
    rw [show 8 * (4 * (2 ^ 5 * (128 * t + 106) + 13)) = 2 ^ 17 * t + (108959 + 1) by ring,
      Nat.add_sub_assoc (by norm_num), Nat.add_sub_cancel]
  have hR : 8 * (4 * (27 * (128 * t + 106) + 11)) - 1 = 2 ^ 12 * (27 * t) + 91935 := by
    rw [show 8 * (4 * (27 * (128 * t + 106) + 11)) = 2 ^ 12 * (27 * t) + (91935 + 1) by ring,
      Nat.add_sub_assoc (by norm_num), Nat.add_sub_cancel]
  rw [show 12 + (6 - 1) = 17 by decide, hL, hR, iterate_add_pow_two, iterate_add_pow_two,
    cls3405_ho1, cls3405_ho2, cls3405_hv1, cls3405_hv2]
  ring

private theorem wit30004_L : fastStep^[91] 120015 = 1 := by
  have c1 : fastStep^[10] 120015 = 256324 := rfl
  have c2 : fastStep^[20] 120015 = 60830 := step_chain rfl c1 (show fastStep^[10] 256324 = 60830 from rfl)
  have c3 : fastStep^[30] 120015 = 129923 := step_chain rfl c2 (show fastStep^[10] 60830 = 129923 from rfl)
  have c4 : fastStep^[40] 120015 = 30833 := step_chain rfl c3 (show fastStep^[10] 129923 = 30833 from rfl)
  have c5 : fastStep^[50] 120015 = 271 := step_chain rfl c4 (show fastStep^[10] 30833 = 271 from rfl)
  have c6 : fastStep^[60] 120015 = 65 := step_chain rfl c5 (show fastStep^[10] 271 = 65 from rfl)
  have c7 : fastStep^[70] 120015 = 17 := step_chain rfl c6 (show fastStep^[10] 65 = 17 from rfl)
  have c8 : fastStep^[80] 120015 = 2 := step_chain rfl c7 (show fastStep^[10] 17 = 2 from rfl)
  have c9 : fastStep^[90] 120015 = 2 := step_chain rfl c8 (show fastStep^[10] 2 = 2 from rfl)
  exact step_chain rfl c9 (show fastStep^[1] 2 = 1 from rfl)

private theorem wit30004_U : fastStep^[92] 240031 = 2 := by
  have c1 : fastStep^[10] 240031 = 1537940 := rfl
  have c2 : fastStep^[20] 240031 = 121655 := step_chain rfl c1 (show fastStep^[10] 1537940 = 121655 from rfl)
  have c3 : fastStep^[30] 240031 = 86609 := step_chain rfl c2 (show fastStep^[10] 121655 = 86609 from rfl)
  have c4 : fastStep^[40] 240031 = 61661 := step_chain rfl c3 (show fastStep^[10] 86609 = 61661 from rfl)
  have c5 : fastStep^[50] 240031 = 43901 := step_chain rfl c4 (show fastStep^[10] 61661 = 43901 from rfl)
  have c6 : fastStep^[60] 240031 = 31256 := step_chain rfl c5 (show fastStep^[10] 43901 = 31256 from rfl)
  have c7 : fastStep^[70] 240031 = 2474 := step_chain rfl c6 (show fastStep^[10] 31256 = 2474 from rfl)
  have c8 : fastStep^[80] 240031 = 22 := step_chain rfl c7 (show fastStep^[10] 2474 = 22 from rfl)
  have c9 : fastStep^[90] 240031 = 2 := step_chain rfl c8 (show fastStep^[10] 22 = 2 from rfl)
  exact step_chain rfl c9 (show fastStep^[2] 2 = 2 from rfl)

/-- Lean-checked strictness witness for `class_3405_mod_4096`:
    `w = 30004 = 4 * 7501 ∈ E_G ∩ 4ℕ` is removed by the class-wide transfer (`t = 1`). -/
theorem strict_class_3405 : ∃ w, EG w ∧ 4 ∣ w ∧ AnyBranchTransferFour w := by
  refine ⟨30004, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 7501, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 91) wit30004_L wit30004_U
  · simpa using class_3405_mod_4096 1

private theorem wit28676_L : fastStep^[121] 114703 = 1 := by
  have c1 : fastStep^[10] 114703 = 27220 := rfl
  have c2 : fastStep^[20] 114703 = 719 := step_chain rfl c1 (show fastStep^[10] 27220 = 719 from rfl)
  have c3 : fastStep^[30] 114703 = 4616 := step_chain rfl c2 (show fastStep^[10] 719 = 4616 from rfl)
  have c4 : fastStep^[40] 114703 = 122 := step_chain rfl c3 (show fastStep^[10] 4616 = 122 from rfl)
  have c5 : fastStep^[50] 114703 = 10 := step_chain rfl c4 (show fastStep^[10] 122 = 10 from rfl)
  have c6 : fastStep^[60] 114703 = 2 := step_chain rfl c5 (show fastStep^[10] 10 = 2 from rfl)
  have c7 : fastStep^[70] 114703 = 2 := step_chain rfl c6 (show fastStep^[10] 2 = 2 from rfl)
  have c8 : fastStep^[80] 114703 = 2 := step_chain rfl c7 (show fastStep^[10] 2 = 2 from rfl)
  have c9 : fastStep^[90] 114703 = 2 := step_chain rfl c8 (show fastStep^[10] 2 = 2 from rfl)
  have c10 : fastStep^[100] 114703 = 2 := step_chain rfl c9 (show fastStep^[10] 2 = 2 from rfl)
  have c11 : fastStep^[110] 114703 = 2 := step_chain rfl c10 (show fastStep^[10] 2 = 2 from rfl)
  have c12 : fastStep^[120] 114703 = 2 := step_chain rfl c11 (show fastStep^[10] 2 = 2 from rfl)
  exact step_chain rfl c12 (show fastStep^[1] 2 = 1 from rfl)

private theorem wit28676_U : fastStep^[122] 229407 = 2 := by
  have c1 : fastStep^[10] 229407 = 1469870 := rfl
  have c2 : fastStep^[20] 229407 = 348808 := step_chain rfl c1 (show fastStep^[10] 1469870 = 348808 from rfl)
  have c3 : fastStep^[30] 229407 = 27593 := step_chain rfl c2 (show fastStep^[10] 348808 = 27593 from rfl)
  have c4 : fastStep^[40] 229407 = 19646 := step_chain rfl c3 (show fastStep^[10] 27593 = 19646 from rfl)
  have c5 : fastStep^[50] 229407 = 13988 := step_chain rfl c4 (show fastStep^[10] 19646 = 13988 from rfl)
  have c6 : fastStep^[60] 229407 = 29888 := step_chain rfl c5 (show fastStep^[10] 13988 = 29888 from rfl)
  have c7 : fastStep^[70] 229407 = 263 := step_chain rfl c6 (show fastStep^[10] 29888 = 263 from rfl)
  have c8 : fastStep^[80] 229407 = 566 := step_chain rfl c7 (show fastStep^[10] 263 = 566 from rfl)
  have c9 : fastStep^[90] 229407 = 3644 := step_chain rfl c8 (show fastStep^[10] 566 = 3644 from rfl)
  have c10 : fastStep^[100] 229407 = 866 := step_chain rfl c9 (show fastStep^[10] 3644 = 866 from rfl)
  have c11 : fastStep^[110] 229407 = 23 := step_chain rfl c10 (show fastStep^[10] 866 = 23 from rfl)
  have c12 : fastStep^[120] 229407 = 2 := step_chain rfl c11 (show fastStep^[10] 23 = 2 from rfl)
  exact step_chain rfl c12 (show fastStep^[2] 2 = 2 from rfl)

private theorem wit28676_meetU : fastStep^[33] 229407 = 31043 := by
  have c1 : fastStep^[10] 229407 = 1469870 := rfl
  have c2 : fastStep^[20] 229407 = 348808 := step_chain rfl c1 (show fastStep^[10] 1469870 = 348808 from rfl)
  have c3 : fastStep^[30] 229407 = 27593 := step_chain rfl c2 (show fastStep^[10] 348808 = 27593 from rfl)
  exact step_chain rfl c3 (show fastStep^[3] 27593 = 31043 from rfl)

private theorem wit28676_meetG : fastStep^[31] 172063 = 31043 := by
  have c1 : fastStep^[10] 172063 = 1102454 := rfl
  have c2 : fastStep^[20] 172063 = 87206 := step_chain rfl c1 (show fastStep^[10] 1102454 = 87206 from rfl)
  have c3 : fastStep^[30] 172063 = 62086 := step_chain rfl c2 (show fastStep^[10] 87206 = 62086 from rfl)
  exact step_chain rfl c3 (show fastStep^[1] 62086 = 31043 from rfl)

/-- Lean-checked strictness witness for `OneArmPosShadowFour`:
    `w = 28676 = 4 * (2^9 * 14 + 1) ∈ E_G ∩ 4ℕ` transfers to `g = 21508 = 4 * 5377`
    with lower arm via the `{1, 2}` cycle (`15 → 2` in 11 steps) and upper-arm meeting
    at `31043` (`T^33 (229407) = T^31 (172063)`). -/
theorem strict_oneArm_28676 : ∃ w, EG w ∧ 4 ∣ w ∧ OneArmPosShadowFour w := by
  refine ⟨28676, ?_, by decide, ?_⟩
  · refine ⟨by decide, by decide, ⟨2, 7169, by decide, by decide, by decide⟩, ?_⟩
    exact no_offset_one_of_phase (K := 121) wit28676_L wit28676_U
  · refine ⟨9, 14, 1, 11, 31, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · right; rw [iterate_shortcutStep_eq_fast]; exact step_chain rfl
        (show fastStep^[10] 15 = 4 from rfl) (show fastStep^[1] 4 = 2 from rfl)
    · rw [iterate_shortcutStep_eq_fast, iterate_shortcutStep_eq_fast]
      exact wit28676_meetU.trans wit28676_meetG.symm

#print axioms collatz_iff_link_on_EG_four_off_branches
#print axioms branches9_valid
#print axioms class_3405_mod_4096
#print axioms strict_class_3405
#print axioms strict_oneArm_28676

end CollatzConjecture.ForwardLinkOnEGFourBranches
