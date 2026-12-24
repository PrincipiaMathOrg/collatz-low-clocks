import Collatz.Community.Ledger.ForwardOnE
import Mathlib

/-!
# Strong-induction jump-then-merge reductions for `Forward` inside `ForwardOnE.E`

Builds on `ForwardOnE` (@svenullrich, lean-eae9464ebfba), `ForwardThreeTransfer`
(@vadymshvydun, lean-656ec3f5e28f), `ForwardMergerClasses` (@DreamingOfClouds), and
`DirectedFourForwardCover` (@mali on @joshuaalsalihi's cover).

`Forward P` is `∀ u > 0, P (4u-1) → P (64u-1)`. `ForwardOnE.collatz_iff_forward_on_E` reduces
Collatz to `Forward ReachesOne` on `E = {u > 0 : 3 ∤ u ∧ ∀ t, T^[t+2](4u-1) ≠ T^[t+6](64u-1)}`.

This file introduces two class-wide strong-induction certificates valid for every
shortcut-invariant predicate `P`:

* `JCert` (lower jump-then-merge): on `u = u0 + 2^e * t`, after `s1 ≤ e` shortcut steps the
  lower arm hits `4v - 1` with `0 < v < u` identically in `t`, strong induction `F(v)` jumps to
  `64v - 1`, and `T^[e+6-s1](64v-1) = T^[e+6](64u-1)` identically in `t`.
* `UJCert` (upper reverse-jump-then-merge): on `u = u0 + 2^e * t`, after `s1 ≤ e` shortcut steps
  the upper arm hits `64w - 1` with `0 < w < u` identically in `t`, while
  `T^[e+2-s1](4w-1) = T^[e+2](4u-1)` identically in `t`, so strong induction `F(w)` yields
  `P (4u-1) → P (64u-1)`.

Main results (0 sorry, standard axioms):

* `forward_iff_on_E_off_jumps`: `Forward P` iff the rule holds on `E` outside any valid lists
  `(ls, us)` of `JCert` / `UJCert`.
* `lowerCerts` (461 minimal `JCert`s with `e ≤ 19`) and `upperCerts` (33 minimal `UJCert`s
  with `e ≤ 19`), all kernel-checked.
* `E'`: `ForwardOnE.E u ∧ ¬ CoveredJump lowerCerts upperCerts u`, with
  `collatz_iff_forward_on_E'`: Collatz ⇔ `Forward ReachesOne` on `E'`.
* `covered_card_mod_2_19`: the certified union covers exactly `737` residues mod `2^19`
  (2-adic share `737 / 524288 > 1 / 1000`, proved via `covered_share_gt_one_thousandth`).
* `witness_977_in_E` and `strict_subset_E`: `977 ∈ E \ E'`, proving `E' ⊊ ForwardOnE.E`
  strictly.

What stays open: `Forward ReachesOne` on `E'` (equivalent to Collatz, hence to
`noDivergentOrbit` and `noNontrivialCycle`).
-/

namespace CollatzConjecture.ForwardJumpMerge

open DirectedFourTowerGap (Forward)
open ForwardOnE (E)

/-- A lower-arm strong-induction jump-then-merge certificate on `u ≡ u0 (mod 2^e)`. -/
structure JCert where
  u0 : ℕ
  e : ℕ
  s1 : ℕ

def JCert.Valid (C : JCert) : Prop :=
  0 < C.u0 ∧ C.u0 < 2 ^ C.e ∧ C.s1 ≤ C.e ∧
  (shortcutStep^[C.s1] (4 * C.u0 - 1) + 1) % 4 = 0 ∧
  let v0 := (shortcutStep^[C.s1] (4 * C.u0 - 1) + 1) / 4
  let a := shortcutSlope C.s1 (4 * C.u0 - 1)
  0 < v0 ∧ v0 < C.u0 ∧ a < 2 ^ C.s1 ∧
  shortcutStep^[C.e + 6 - C.s1] (64 * v0 - 1) = shortcutStep^[C.e + 6] (64 * C.u0 - 1) ∧
  shortcutSlope (C.e + 6 - C.s1) (64 * v0 - 1) * a = shortcutSlope (C.e + 6) (64 * C.u0 - 1)

instance (C : JCert) : Decidable C.Valid := by
  unfold JCert.Valid
  infer_instance

/-- An upper-arm reverse-jump-then-merge certificate on `u ≡ u0 (mod 2^e)`. -/
structure UJCert where
  u0 : ℕ
  e : ℕ
  s1 : ℕ

def UJCert.Valid (C : UJCert) : Prop :=
  0 < C.u0 ∧ C.u0 < 2 ^ C.e ∧ C.s1 ≤ C.e ∧
  (shortcutStep^[C.s1] (64 * C.u0 - 1) + 1) % 64 = 0 ∧
  let w0 := (shortcutStep^[C.s1] (64 * C.u0 - 1) + 1) / 64
  let b := shortcutSlope C.s1 (64 * C.u0 - 1)
  0 < w0 ∧ w0 < C.u0 ∧ b < 2 ^ C.s1 ∧
  shortcutStep^[C.e + 2 - C.s1] (4 * w0 - 1) = shortcutStep^[C.e + 2] (4 * C.u0 - 1) ∧
  shortcutSlope (C.e + 2 - C.s1) (4 * w0 - 1) * b = shortcutSlope (C.e + 2) (4 * C.u0 - 1)

instance (C : UJCert) : Decidable C.Valid := by
  unfold UJCert.Valid
  infer_instance

/-- Lower jump-then-merge closes `F(u)` from strong induction on `v < u`. -/
theorem JCert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : JCert) (hv : C.Valid) (t : ℕ)
    (ih : ∀ v < C.u0 + 2 ^ C.e * t, 0 < v → P (4 * v - 1) → P (64 * v - 1)) :
    P (4 * (C.u0 + 2 ^ C.e * t) - 1) → P (64 * (C.u0 + 2 ^ C.e * t) - 1) := by
  obtain ⟨hu0_pos, _, hs1_le, hmod, hv0_pos, hv0_lt, ha_lt, hhit, hslope⟩ := hv
  intro hP
  have label := OneFamilyChainEndToEnd.label_iterate inv
  set x0 := shortcutStep^[C.s1] (4 * C.u0 - 1)
  set v0 := (x0 + 1) / 4
  set a := shortcutSlope C.s1 (4 * C.u0 - 1)
  set u := C.u0 + 2 ^ C.e * t
  set v := v0 + a * 2 ^ (C.e - C.s1) * t
  have hpow : 2 ^ C.s1 * 2 ^ (C.e - C.s1) = 2 ^ C.e := by
    rw [← pow_add, Nat.add_sub_of_le hs1_le]
  have h4u : 4 * u - 1 = (4 * C.u0 - 1) + 2 ^ C.s1 * (4 * 2 ^ (C.e - C.s1) * t) := by
    have hmul : 2 ^ C.s1 * (4 * 2 ^ (C.e - C.s1) * t) = 4 * (2 ^ C.e * t) := by
      calc 2 ^ C.s1 * (4 * 2 ^ (C.e - C.s1) * t)
          = 4 * ((2 ^ C.s1 * 2 ^ (C.e - C.s1)) * t) := by ring
        _ = 4 * (2 ^ C.e * t) := by rw [hpow]
    rw [hmul]; dsimp [u]; omega
  have hx0 : x0 = 4 * v0 - 1 := by omega
  have hxs : shortcutStep^[C.s1] (4 * u - 1) = 4 * v - 1 := by
    rw [h4u, shortcutIterate_add_pow]
    have hmul : a * (4 * 2 ^ (C.e - C.s1) * t) = 4 * (a * 2 ^ (C.e - C.s1) * t) := by ring
    change x0 + a * (4 * 2 ^ (C.e - C.s1) * t) = 4 * (v0 + a * 2 ^ (C.e - C.s1) * t) - 1
    rw [hmul]; omega
  have hv_pos : 0 < v := by dsimp [v]; omega
  have hv_lt : v < u := by
    have ha_le : a * 2 ^ (C.e - C.s1) ≤ 2 ^ C.e := by
      calc a * 2 ^ (C.e - C.s1) ≤ 2 ^ C.s1 * 2 ^ (C.e - C.s1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt ha_lt)
        _ = 2 ^ C.e := hpow
    have hmul : a * 2 ^ (C.e - C.s1) * t ≤ 2 ^ C.e * t := Nat.mul_le_mul_right t ha_le
    dsimp [v, u]; omega
  have hPv : P (4 * v - 1) := by
    have h := (label C.s1 (4 * u - 1)).mp hP
    rwa [hxs] at h
  have hP64v : P (64 * v - 1) := ih v hv_lt hv_pos hPv
  have hpow6 : 2 ^ (C.e + 6 - C.s1) = 64 * 2 ^ (C.e - C.s1) := by
    have heq : C.e + 6 - C.s1 = 6 + (C.e - C.s1) := by omega
    rw [heq, pow_add]; norm_num
  have h64v : 64 * v - 1 = (64 * v0 - 1) + 2 ^ (C.e + 6 - C.s1) * (a * t) := by
    have hmul : 2 ^ (C.e + 6 - C.s1) * (a * t) = 64 * (a * 2 ^ (C.e - C.s1) * t) := by
      rw [hpow6]; ring
    rw [hmul]; dsimp [v]; omega
  have h64u : 64 * u - 1 = (64 * C.u0 - 1) + 2 ^ (C.e + 6) * t := by
    have hmul : 2 ^ (C.e + 6) * t = 64 * (2 ^ C.e * t) := by rw [pow_add]; ring
    rw [hmul]; dsimp [u]; omega
  have hmeet : shortcutStep^[C.e + 6 - C.s1] (64 * v - 1) = shortcutStep^[C.e + 6] (64 * u - 1) := by
    rw [h64v, h64u, shortcutIterate_add_pow, shortcutIterate_add_pow, hhit, ← mul_assoc, hslope]
  exact (label (C.e + 6) (64 * u - 1)).mpr (hmeet ▸ (label (C.e + 6 - C.s1) (64 * v - 1)).mp hP64v)

/-- Upper reverse-jump-then-merge closes `F(u)` from strong induction on `w < u`. -/
theorem UJCert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : UJCert) (hv : C.Valid) (t : ℕ)
    (ih : ∀ w < C.u0 + 2 ^ C.e * t, 0 < w → P (4 * w - 1) → P (64 * w - 1)) :
    P (4 * (C.u0 + 2 ^ C.e * t) - 1) → P (64 * (C.u0 + 2 ^ C.e * t) - 1) := by
  obtain ⟨hu0_pos, _, hs1_le, hmod, hw0_pos, hw0_lt, hb_lt, hhit, hslope⟩ := hv
  intro hP
  have label := OneFamilyChainEndToEnd.label_iterate inv
  set y0 := shortcutStep^[C.s1] (64 * C.u0 - 1)
  set w0 := (y0 + 1) / 64
  set b := shortcutSlope C.s1 (64 * C.u0 - 1)
  set u := C.u0 + 2 ^ C.e * t
  set w := w0 + b * 2 ^ (C.e - C.s1) * t
  have hpow : 2 ^ C.s1 * 2 ^ (C.e - C.s1) = 2 ^ C.e := by
    rw [← pow_add, Nat.add_sub_of_le hs1_le]
  have h64u : 64 * u - 1 = (64 * C.u0 - 1) + 2 ^ C.s1 * (64 * 2 ^ (C.e - C.s1) * t) := by
    have hmul : 2 ^ C.s1 * (64 * 2 ^ (C.e - C.s1) * t) = 64 * (2 ^ C.e * t) := by
      calc 2 ^ C.s1 * (64 * 2 ^ (C.e - C.s1) * t)
          = 64 * ((2 ^ C.s1 * 2 ^ (C.e - C.s1)) * t) := by ring
        _ = 64 * (2 ^ C.e * t) := by rw [hpow]
    rw [hmul]; dsimp [u]; omega
  have hy0 : y0 = 64 * w0 - 1 := by omega
  have hys : shortcutStep^[C.s1] (64 * u - 1) = 64 * w - 1 := by
    rw [h64u, shortcutIterate_add_pow]
    have hmul : b * (64 * 2 ^ (C.e - C.s1) * t) = 64 * (b * 2 ^ (C.e - C.s1) * t) := by ring
    change y0 + b * (64 * 2 ^ (C.e - C.s1) * t) = 64 * (w0 + b * 2 ^ (C.e - C.s1) * t) - 1
    rw [hmul]; omega
  have hw_pos : 0 < w := by dsimp [w]; omega
  have hw_lt : w < u := by
    have hb_le : b * 2 ^ (C.e - C.s1) ≤ 2 ^ C.e := by
      calc b * 2 ^ (C.e - C.s1) ≤ 2 ^ C.s1 * 2 ^ (C.e - C.s1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hb_lt)
        _ = 2 ^ C.e := hpow
    have hmul : b * 2 ^ (C.e - C.s1) * t ≤ 2 ^ C.e * t := Nat.mul_le_mul_right t hb_le
    dsimp [w, u]; omega
  have hpow2 : 2 ^ (C.e + 2 - C.s1) = 4 * 2 ^ (C.e - C.s1) := by
    have heq : C.e + 2 - C.s1 = 2 + (C.e - C.s1) := by omega
    rw [heq, pow_add]; norm_num
  have h4w : 4 * w - 1 = (4 * w0 - 1) + 2 ^ (C.e + 2 - C.s1) * (b * t) := by
    have hmul : 2 ^ (C.e + 2 - C.s1) * (b * t) = 4 * (b * 2 ^ (C.e - C.s1) * t) := by
      rw [hpow2]; ring
    rw [hmul]; dsimp [w]; omega
  have h4u : 4 * u - 1 = (4 * C.u0 - 1) + 2 ^ (C.e + 2) * t := by
    have hmul : 2 ^ (C.e + 2) * t = 4 * (2 ^ C.e * t) := by rw [pow_add]; ring
    rw [hmul]; dsimp [u]; omega
  have hmeet : shortcutStep^[C.e + 2 - C.s1] (4 * w - 1) = shortcutStep^[C.e + 2] (4 * u - 1) := by
    rw [h4w, h4u, shortcutIterate_add_pow, shortcutIterate_add_pow, hhit, ← mul_assoc, hslope]
  have hP4w : P (4 * w - 1) :=
    (label (C.e + 2 - C.s1) (4 * w - 1)).mpr (hmeet.symm ▸ (label (C.e + 2) (4 * u - 1)).mp hP)
  have hP64w : P (64 * w - 1) := ih w hw_lt hw_pos hP4w
  exact (label C.s1 (64 * u - 1)).mpr (hys ▸ hP64w)

/-- `u` lies in one of the listed jump-then-merge classes. -/
def CoveredJump (ls : List JCert) (us : List UJCert) (u : ℕ) : Prop :=
  (∃ C ∈ ls, u % 2 ^ C.e = C.u0) ∨ (∃ C ∈ us, u % 2 ^ C.e = C.u0)

/-- **`Forward` only needs sources in `E` outside any valid jump-then-merge certificates.** -/
theorem forward_iff_on_E_off_jumps {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {ls : List JCert} {us : List UJCert}
    (hl : ∀ C ∈ ls, C.Valid) (hu : ∀ C ∈ us, C.Valid) :
    Forward P ↔ ∀ u, E u → ¬ CoveredJump ls us u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro fwd u hE _ h
    exact fwd u hE.1 h
  · intro rule u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
      intro hu_pos hP
      by_cases h3 : 3 ∣ u
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (ForwardThreeTransfer.three_iff inv q hq).mpr (ih (2 * q) (by omega) (by omega)) hP
      · by_cases hm : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
        · obtain ⟨t, ht⟩ := hm
          exact (ForwardOnE.merge_iff inv u t ht).mp hP
        · push Not at hm
          by_cases hc : CoveredJump ls us u
          · rcases hc with ⟨C, hmem, hmod⟩ | ⟨C, hmem, hmod⟩
            · have heq : u = C.u0 + 2 ^ C.e * (u / 2 ^ C.e) := by
                rw [← hmod]; exact (Nat.mod_add_div u (2 ^ C.e)).symm
              rw [heq] at ih ⊢ hP
              exact C.step inv (hl C hmem) (u / 2 ^ C.e) ih hP
            · have heq : u = C.u0 + 2 ^ C.e * (u / 2 ^ C.e) := by
                rw [← hmod]; exact (Nat.mod_add_div u (2 ^ C.e)).symm
              rw [heq] at ih ⊢ hP
              exact C.step inv (hu C hmem) (u / 2 ^ C.e) ih hP
          · exact rule u ⟨hu_pos, h3, hm⟩ hc hP

private theorem valid_append_j {l1 l2 : List JCert} (h1 : ∀ C ∈ l1, C.Valid)
    (h2 : ∀ C ∈ l2, C.Valid) : ∀ C ∈ l1 ++ l2, C.Valid :=
  fun C h => (List.mem_append.mp h).elim (h1 C) (h2 C)

def lowerCerts0 : List JCert := [
  ⟨977, 16, 5⟩, ⟨22171, 16, 5⟩, ⟨41891, 16, 6⟩, ⟨60137, 16, 6⟩, ⟨1699, 17, 6⟩, ⟨4635, 17, 5⟩,
  ⟨5097, 17, 6⟩, ⟨5787, 17, 5⟩, ⟨9243, 17, 8⟩, ⟨13477, 17, 4⟩, ⟨13905, 17, 5⟩, ⟨17361, 17, 5⟩,
  ⟨22875, 17, 9⟩, ⟨27729, 17, 8⟩, ⟨33061, 17, 8⟩, ⟨43753, 17, 6⟩, ⟨44342, 17, 6⟩, ⟨47397, 17, 4⟩,
  ⟨54097, 17, 8⟩, ⟨54711, 17, 8⟩, ⟨57193, 17, 6⟩, ⟨58275, 17, 6⟩, ⟨58345, 17, 6⟩, ⟨59369, 17, 6⟩,
  ⟨61723, 17, 8⟩, ⟨62755, 17, 6⟩, ⟨63139, 17, 6⟩, ⟨68625, 17, 9⟩, ⟨71618, 17, 7⟩, ⟨76917, 17, 4⟩,
  ⟨83782, 17, 7⟩, ⟨85509, 17, 4⟩, ⟨107171, 17, 6⟩, ⟨122581, 17, 4⟩, ⟨3398, 18, 7⟩, ⟨4841, 18, 6⟩,
  ⟨8881, 18, 5⟩, ⟨9270, 18, 6⟩, ⟨11574, 18, 6⟩, ⟨15250, 18, 10⟩]

theorem lowerCerts0_valid : ∀ C ∈ lowerCerts0, C.Valid := by decide +kernel

def lowerCerts1 : List JCert := [
  ⟨17083, 18, 5⟩, ⟨18486, 18, 9⟩, ⟨18979, 18, 6⟩, ⟨20021, 18, 4⟩, ⟨20027, 18, 5⟩, ⟨21283, 18, 6⟩,
  ⟨28195, 18, 9⟩, ⟨31598, 18, 5⟩, ⟨33397, 18, 4⟩, ⟨34097, 18, 5⟩, ⟨37865, 18, 6⟩, ⟨38555, 18, 5⟩,
  ⟨38850, 18, 7⟩, ⟨41307, 18, 5⟩, ⟨45750, 18, 10⟩, ⟨46267, 18, 5⟩, ⟨51249, 18, 5⟩, ⟨51278, 18, 5⟩,
  ⟨52029, 18, 6⟩, ⟨52741, 18, 4⟩, ⟨53339, 18, 5⟩, ⟨53777, 18, 5⟩, ⟨55459, 18, 10⟩, ⟨56937, 18, 6⟩,
  ⟨57006, 18, 5⟩, ⟨60081, 18, 5⟩, ⟨63849, 18, 6⟩, ⟨65947, 18, 5⟩, ⟨66715, 18, 5⟩, ⟨67029, 18, 4⟩,
  ⟨67921, 18, 5⟩, ⟨71185, 18, 5⟩, ⟨76123, 18, 5⟩, ⟨80411, 18, 5⟩, ⟨84585, 18, 9⟩, ⟨86133, 18, 4⟩,
  ⟨88514, 18, 7⟩, ⟨88995, 18, 6⟩, ⟨92137, 18, 6⟩, ⟨95249, 18, 9⟩]

theorem lowerCerts1_valid : ∀ C ∈ lowerCerts1, C.Valid := by decide +kernel

def lowerCerts2 : List JCert := [
  ⟨96366, 18, 5⟩, ⟨98747, 18, 5⟩, ⟨100003, 18, 6⟩, ⟨101393, 18, 9⟩, ⟨103997, 18, 6⟩, ⟨105307, 18, 5⟩,
  ⟨109422, 18, 9⟩, ⟨111781, 18, 4⟩, ⟨115665, 18, 5⟩, ⟨116550, 18, 7⟩, ⟨119131, 18, 9⟩, ⟨119509, 18, 4⟩,
  ⟨121179, 18, 9⟩, ⟨123446, 18, 9⟩, ⟨123921, 18, 5⟩, ⟨125510, 18, 7⟩, ⟨126278, 18, 7⟩, ⟨127849, 18, 6⟩,
  ⟨129218, 18, 7⟩, ⟨129474, 18, 7⟩, ⟨132899, 18, 6⟩, ⟨133155, 18, 9⟩, ⟨136553, 18, 6⟩, ⟨137321, 18, 9⟩,
  ⟨138801, 18, 5⟩, ⟨139451, 18, 5⟩, ⟨143211, 18, 7⟩, ⟨143236, 18, 8⟩, ⟨143357, 18, 6⟩, ⟨145105, 18, 5⟩,
  ⟨145873, 18, 5⟩, ⟨156209, 18, 5⟩, ⟨156579, 18, 6⟩, ⟨157787, 18, 5⟩, ⟨159131, 18, 5⟩, ⟨159387, 18, 5⟩,
  ⟨160017, 18, 5⟩, ⟨166377, 18, 10⟩, ⟨167489, 18, 7⟩, ⟨168475, 18, 5⟩]

theorem lowerCerts2_valid : ∀ C ∈ lowerCerts2, C.Valid := by decide +kernel

def lowerCerts3 : List JCert := [
  ⟨169102, 18, 5⟩, ⟨173083, 18, 8⟩, ⟨177723, 18, 5⟩, ⟨186001, 18, 5⟩, ⟨197141, 18, 4⟩, ⟨197403, 18, 5⟩,
  ⟨197841, 18, 5⟩, ⟨198491, 18, 5⟩, ⟨200145, 18, 5⟩, ⟨204324, 18, 7⟩, ⟨205475, 18, 6⟩, ⟨206805, 18, 4⟩,
  ⟨207593, 18, 6⟩, ⟨208945, 18, 5⟩, ⟨211217, 18, 5⟩, ⟨214342, 18, 7⟩, ⟨215249, 18, 5⟩, ⟨216017, 18, 5⟩,
  ⟨217379, 18, 6⟩, ⟨222508, 18, 8⟩, ⟨223131, 18, 5⟩, ⟨223387, 18, 5⟩, ⟨228369, 18, 5⟩, ⟨235453, 18, 6⟩,
  ⟨236763, 18, 5⟩, ⟨239653, 18, 4⟩, ⟨241233, 18, 5⟩, ⟨243281, 18, 5⟩, ⟨244411, 18, 5⟩, ⟨245041, 18, 5⟩,
  ⟨246210, 18, 7⟩, ⟨256443, 18, 5⟩, ⟨257105, 18, 8⟩, ⟨261437, 18, 6⟩, ⟨533, 19, 4⟩, ⟨6180, 19, 7⟩,
  ⟨7716, 19, 7⟩, ⟨8867, 19, 6⟩, ⟨12324, 19, 10⟩, ⟨13219, 19, 6⟩]

theorem lowerCerts3_valid : ∀ C ∈ lowerCerts3, C.Valid := by decide +kernel

def lowerCerts4 : List JCert := [
  ⟨14363, 19, 5⟩, ⟨14825, 19, 6⟩, ⟨16397, 19, 7⟩, ⟨17315, 19, 6⟩, ⟨18003, 19, 8⟩, ⟨23459, 19, 6⟩,
  ⟨23965, 19, 8⟩, ⟨25243, 19, 5⟩, ⟨25900, 19, 8⟩, ⟨26601, 19, 6⟩, ⟨26779, 19, 5⟩, ⟨30500, 19, 11⟩,
  ⟨30747, 19, 8⟩, ⟨34166, 19, 6⟩, ⟨34686, 19, 7⟩, ⟨37958, 19, 7⟩, ⟨39657, 19, 6⟩, ⟨40054, 19, 6⟩,
  ⟨42566, 19, 7⟩, ⟨43045, 19, 4⟩, ⟨43089, 19, 5⟩, ⟨44081, 19, 10⟩, ⟨44585, 19, 6⟩, ⟨44686, 19, 5⟩,
  ⟨46673, 19, 5⟩, ⟨47829, 19, 4⟩, ⟨51945, 19, 6⟩, ⟨53405, 19, 8⟩, ⟨54009, 19, 8⟩, ⟨56390, 19, 10⟩,
  ⟨57422, 19, 5⟩, ⟨59330, 19, 7⟩, ⟨59835, 19, 5⟩, ⟨60497, 19, 8⟩, ⟨70377, 19, 6⟩, ⟨72948, 19, 10⟩,
  ⟨75729, 19, 5⟩, ⟨75747, 19, 6⟩, ⟨77110, 19, 6⟩, ⟨77700, 19, 8⟩]

theorem lowerCerts4_valid : ∀ C ∈ lowerCerts4, C.Valid := by decide +kernel

def lowerCerts5 : List JCert := [
  ⟨80337, 19, 5⟩, ⟨80786, 19, 10⟩, ⟨82614, 19, 6⟩, ⟨84315, 19, 9⟩, ⟨84515, 19, 6⟩, ⟨85557, 19, 4⟩,
  ⟨85563, 19, 5⟩, ⟨86316, 19, 8⟩, ⟨88770, 19, 10⟩, ⟨90325, 19, 4⟩, ⟨90385, 19, 5⟩, ⟨92241, 19, 8⟩,
  ⟨92534, 19, 6⟩, ⟨93731, 19, 9⟩, ⟨94481, 19, 5⟩, ⟨95474, 19, 8⟩, ⟨104386, 19, 7⟩, ⟨105509, 19, 4⟩,
  ⟨106678, 19, 6⟩, ⟨110267, 19, 5⟩, ⟨110918, 19, 11⟩, ⟨111803, 19, 5⟩, ⟨119483, 19, 10⟩, ⟨126171, 19, 5⟩,
  ⟨129317, 19, 4⟩, ⟨131894, 19, 6⟩, ⟨132251, 19, 5⟩, ⟨132261, 19, 4⟩, ⟨132305, 19, 5⟩, ⟨133430, 19, 6⟩,
  ⟨136216, 19, 8⟩, ⟨136573, 19, 6⟩, ⟨136607, 19, 11⟩, ⟨137659, 19, 11⟩, ⟨137870, 19, 5⟩, ⟨138985, 19, 6⟩,
  ⟨141757, 19, 6⟩, ⟨142371, 19, 6⟩, ⟨144547, 19, 6⟩, ⟨145059, 19, 6⟩]

theorem lowerCerts5_valid : ∀ C ∈ lowerCerts5, C.Valid := by decide +kernel

def lowerCerts6 : List JCert := [
  ⟨145071, 19, 7⟩, ⟨148021, 19, 4⟩, ⟨151669, 19, 4⟩, ⟨152246, 19, 6⟩, ⟨154961, 19, 5⟩, ⟨154979, 19, 6⟩,
  ⟨157649, 19, 5⟩, ⟨160822, 19, 6⟩, ⟨164140, 19, 8⟩, ⟨164283, 19, 5⟩, ⟨166235, 19, 9⟩, ⟨168785, 19, 8⟩,
  ⟨173885, 19, 6⟩, ⟨174953, 19, 6⟩, ⟨175409, 19, 5⟩, ⟨177028, 19, 8⟩, ⟨177317, 19, 4⟩, ⟨177990, 19, 7⟩,
  ⟨179505, 19, 5⟩, ⟨182751, 19, 8⟩, ⟨188110, 19, 5⟩, ⟨192317, 19, 11⟩, ⟨196829, 19, 11⟩, ⟨197494, 19, 6⟩,
  ⟨200006, 19, 7⟩, ⟨204891, 19, 5⟩, ⟨206417, 19, 5⟩, ⟨210614, 19, 6⟩, ⟨214109, 19, 9⟩, ⟨221091, 19, 6⟩,
  ⟨223721, 19, 6⟩, ⟨227241, 19, 6⟩, ⟨233765, 19, 4⟩, ⟨233772, 19, 8⟩, ⟨234473, 19, 6⟩, ⟨238262, 19, 10⟩,
  ⟨242358, 19, 10⟩, ⟨242921, 19, 6⟩, ⟨244094, 19, 7⟩, ⟨245777, 19, 5⟩]

theorem lowerCerts6_valid : ∀ C ∈ lowerCerts6, C.Valid := by decide +kernel

def lowerCerts7 : List JCert := [
  ⟨249449, 19, 6⟩, ⟨250385, 19, 5⟩, ⟨252945, 19, 9⟩, ⟨253545, 19, 6⟩, ⟨255805, 19, 6⟩, ⟨256689, 19, 5⟩,
  ⟨257060, 19, 10⟩, ⟨257065, 19, 6⟩, ⟨258436, 19, 8⟩, ⟨258948, 19, 8⟩, ⟨260451, 19, 6⟩, ⟨260908, 19, 8⟩,
  ⟨262939, 19, 5⟩, ⟨263362, 19, 7⟩, ⟨263637, 19, 4⟩, ⟨264529, 19, 5⟩, ⟨265798, 19, 7⟩, ⟨266310, 19, 10⟩,
  ⟨267703, 19, 8⟩, ⟨270334, 19, 7⟩, ⟨270875, 19, 5⟩, ⟨272731, 19, 5⟩, ⟨274901, 19, 4⟩, ⟨275747, 19, 6⟩,
  ⟨277155, 19, 6⟩, ⟨278821, 19, 8⟩, ⟨278902, 19, 6⟩, ⟨281193, 19, 9⟩, ⟨283995, 19, 5⟩, ⟨286422, 19, 8⟩,
  ⟨288337, 19, 5⟩, ⟨288667, 19, 5⟩, ⟨289763, 19, 6⟩, ⟨289909, 19, 4⟩, ⟨293905, 19, 5⟩, ⟨298001, 19, 9⟩,
  ⟨302299, 19, 5⟩, ⟨302953, 19, 6⟩, ⟨306190, 19, 5⟩, ⟨306539, 19, 7⟩]

theorem lowerCerts7_valid : ∀ C ∈ lowerCerts7, C.Valid := by decide +kernel

def lowerCerts8 : List JCert := [
  ⟨307177, 19, 6⟩, ⟨307947, 19, 7⟩, ⟨308821, 19, 4⟩, ⟨311746, 19, 7⟩, ⟨313158, 19, 7⟩, ⟨315574, 19, 6⟩,
  ⟨318262, 19, 6⟩, ⟨318774, 19, 6⟩, ⟨319682, 19, 7⟩, ⟨323355, 19, 5⟩, ⟨327697, 19, 5⟩, ⟨329275, 19, 5⟩,
  ⟨330801, 19, 5⟩, ⟨333161, 19, 6⟩, ⟨335365, 19, 4⟩, ⟨335409, 19, 5⟩, ⟨335573, 19, 4⟩, ⟨335957, 19, 4⟩,
  ⟨336950, 19, 6⟩, ⟨337335, 19, 8⟩, ⟨341659, 19, 5⟩, ⟨341713, 19, 5⟩, ⟨345001, 19, 6⟩, ⟨346166, 19, 9⟩,
  ⟨348963, 19, 6⟩, ⟨349054, 19, 7⟩, ⟨351125, 19, 4⟩, ⟨354467, 19, 6⟩, ⟨354991, 19, 7⟩, ⟨355446, 19, 6⟩,
  ⟨358449, 19, 10⟩, ⟨359465, 19, 6⟩, ⟨361077, 19, 4⟩, ⟨362178, 19, 7⟩, ⟨363714, 19, 7⟩, ⟨363857, 19, 5⟩,
  ⟨364219, 19, 10⟩, ⟨364387, 19, 6⟩, ⟨365083, 19, 5⟩, ⟨367327, 19, 8⟩]

theorem lowerCerts8_valid : ∀ C ∈ lowerCerts8, C.Valid := by decide +kernel

def lowerCerts9 : List JCert := [
  ⟨367529, 19, 6⟩, ⟨368322, 19, 10⟩, ⟨369691, 19, 8⟩, ⟨371790, 19, 5⟩, ⟨378513, 19, 5⟩, ⟨378929, 19, 5⟩,
  ⟨380421, 19, 4⟩, ⟨381019, 19, 5⟩, ⟨382609, 19, 5⟩, ⟨384686, 19, 5⟩, ⟨386493, 19, 6⟩, ⟨386498, 19, 11⟩,
  ⟨391121, 19, 5⟩, ⟨392657, 19, 5⟩, ⟨393627, 19, 5⟩, ⟨394357, 19, 4⟩, ⟨394806, 19, 6⟩, ⟨395329, 19, 7⟩,
  ⟨396753, 19, 5⟩, ⟨396982, 19, 6⟩, ⟨398825, 19, 6⟩, ⟨399553, 19, 7⟩, ⟨401179, 19, 5⟩, ⟨402075, 19, 5⟩,
  ⟨403413, 19, 4⟩, ⟨404201, 19, 6⟩, ⟨405787, 19, 8⟩, ⟨407825, 19, 5⟩, ⟨407843, 19, 6⟩, ⟨407995, 19, 5⟩,
  ⟨409821, 19, 11⟩, ⟨410950, 19, 7⟩, ⟨412721, 19, 5⟩, ⟨412977, 19, 11⟩, ⟨415135, 19, 11⟩, ⟨415721, 19, 6⟩,
  ⟨416194, 19, 7⟩, ⟨418331, 19, 5⟩, ⟨420895, 19, 9⟩, ⟨424046, 19, 5⟩]

theorem lowerCerts9_valid : ∀ C ∈ lowerCerts9, C.Valid := by decide +kernel

def lowerCerts10 : List JCert := [
  ⟨424099, 19, 6⟩, ⟨427113, 19, 6⟩, ⟨427683, 19, 6⟩, ⟨428946, 19, 10⟩, ⟨429198, 19, 5⟩, ⟨430499, 19, 6⟩,
  ⟨431451, 19, 5⟩, ⟨432675, 19, 6⟩, ⟨432987, 19, 5⟩, ⟨433641, 19, 6⟩, ⟨434758, 19, 7⟩, ⟨435177, 19, 6⟩,
  ⟨435213, 19, 7⟩, ⟨443345, 19, 5⟩, ⟨445016, 19, 9⟩, ⟨445265, 19, 5⟩, ⟨445777, 19, 5⟩, ⟨446262, 19, 6⟩,
  ⟨446774, 19, 6⟩, ⟨448859, 19, 9⟩, ⟨459869, 19, 9⟩, ⟨460579, 19, 6⟩, ⟨463537, 19, 5⟩, ⟨464937, 19, 6⟩,
  ⟨467633, 19, 5⟩, ⟨469347, 19, 6⟩, ⟨470811, 19, 5⟩, ⟨472035, 19, 6⟩, ⟨473526, 19, 6⟩, ⟨475835, 19, 5⟩,
  ⟨479899, 19, 5⟩, ⟨480411, 19, 5⟩, ⟨481769, 19, 10⟩, ⟨482467, 19, 6⟩, ⟨484259, 19, 6⟩, ⟨485467, 19, 5⟩,
  ⟨487099, 19, 5⟩, ⟨487181, 19, 7⟩, ⟨487717, 19, 8⟩, ⟨488099, 19, 6⟩]

theorem lowerCerts10_valid : ∀ C ∈ lowerCerts10, C.Valid := by decide +kernel

def lowerCerts11 : List JCert := [
  ⟨488822, 19, 6⟩, ⟨492420, 19, 8⟩, ⟨492849, 19, 5⟩, ⟨494057, 19, 10⟩, ⟨495809, 19, 7⟩, ⟨497307, 19, 5⟩,
  ⟨497947, 19, 5⟩, ⟨498705, 19, 9⟩, ⟨499265, 19, 7⟩, ⟨500689, 19, 5⟩, ⟨502815, 19, 9⟩, ⟨505403, 19, 5⟩,
  ⟨506494, 19, 7⟩, ⟨509294, 19, 5⟩, ⟨510115, 19, 10⟩, ⟨511919, 19, 7⟩, ⟨512886, 19, 6⟩, ⟨514211, 19, 10⟩,
  ⟨514795, 19, 7⟩, ⟨515947, 19, 7⟩, ⟨522601, 19, 6⟩]

theorem lowerCerts11_valid : ∀ C ∈ lowerCerts11, C.Valid := by decide +kernel

/-- The 461 minimal lower-arm jump-then-merge classes with `e ≤ 19`. -/
def lowerCerts : List JCert := lowerCerts0 ++ lowerCerts1 ++ lowerCerts2 ++ lowerCerts3 ++ lowerCerts4 ++ lowerCerts5 ++ lowerCerts6 ++ lowerCerts7 ++ lowerCerts8 ++ lowerCerts9 ++ lowerCerts10 ++ lowerCerts11

theorem lowerCerts_valid : ∀ C ∈ lowerCerts, C.Valid := valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (valid_append_j (lowerCerts0_valid) lowerCerts1_valid) lowerCerts2_valid) lowerCerts3_valid) lowerCerts4_valid) lowerCerts5_valid) lowerCerts6_valid) lowerCerts7_valid) lowerCerts8_valid) lowerCerts9_valid) lowerCerts10_valid) lowerCerts11_valid

/-- The 33 minimal upper-arm reverse-jump-then-merge classes with `e ≤ 19`. -/
def upperCerts : List UJCert := [
  ⟨63561, 18, 11⟩, ⟨67171, 18, 12⟩, ⟨201513, 18, 12⟩, ⟨210025, 18, 14⟩, ⟨244771, 18, 14⟩, ⟨21181, 19, 15⟩,
  ⟨42374, 19, 12⟩, ⟨48163, 19, 14⟩, ⟨68053, 19, 16⟩, ⟨95843, 19, 12⟩, ⟨118441, 19, 15⟩, ⟨132707, 19, 12⟩,
  ⟨134342, 19, 13⟩, ⟨144489, 19, 14⟩, ⟨181823, 19, 15⟩, ⟨197447, 19, 16⟩, ⟨209617, 19, 13⟩, ⟨214243, 19, 15⟩,
  ⟨241501, 19, 13⟩, ⟨244635, 19, 13⟩, ⟨255263, 19, 13⟩, ⟨287529, 19, 12⟩, ⟨346139, 19, 16⟩, ⟨391241, 19, 11⟩,
  ⟨394306, 19, 13⟩, ⟨398121, 19, 12⟩, ⟨427069, 19, 13⟩, ⟨466261, 19, 13⟩, ⟨489542, 19, 15⟩, ⟨510185, 19, 13⟩,
  ⟨512706, 19, 15⟩, ⟨514129, 19, 16⟩, ⟨519587, 19, 13⟩]

theorem upperCerts_valid : ∀ C ∈ upperCerts, C.Valid := by decide +kernel

/-- Strictly smaller residual set `E' ⊊ ForwardOnE.E`. -/
def E' (u : ℕ) : Prop := E u ∧ ¬ CoveredJump lowerCerts upperCerts u

/-- **Collatz ⇔ `Forward ReachesOne` on `E'` (strictly smaller than `ForwardOnE.E`).** -/
theorem collatz_iff_forward_on_E' :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E' u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [DirectedFourForwardCover.collatz_iff_forward,
    forward_iff_on_E_off_jumps OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      lowerCerts_valid upperCerts_valid]
  constructor
  · intro h u hE' hp; exact h u hE'.1 hE'.2 hp
  · intro h u hE hnc hp; exact h u ⟨hE, hnc⟩ hp

/-! ## Exact 2-adic measure (> 1/1000) via binary trie -/

inductive BitTrie where
  | empty
  | leaf
  | branch (l r : BitTrie)
  deriving DecidableEq

def BitTrie.contains : BitTrie → ℕ → Bool
  | .empty, _ => false
  | .leaf, _ => true
  | .branch l r, x => if x % 2 = 0 then l.contains (x / 2) else r.contains (x / 2)

def BitTrie.weight : ℕ → BitTrie → ℕ
  | _, .empty => 0
  | k, .leaf => 2 ^ k
  | 0, .branch _ _ => 0
  | k + 1, .branch l r => l.weight k + r.weight k

def BitTrie.depth : BitTrie → ℕ
  | .empty => 0
  | .leaf => 0
  | .branch l r => max l.depth r.depth + 1

def BitTrie.insert : ℕ → ℕ → BitTrie → BitTrie
  | 0, _, _ => .leaf
  | _ + 1, _, .leaf => .leaf
  | e + 1, r, .empty =>
    if r % 2 = 0 then .branch (BitTrie.insert e (r / 2) .empty) .empty
    else .branch .empty (BitTrie.insert e (r / 2) .empty)
  | e + 1, r, .branch l ri =>
    if r % 2 = 0 then .branch (BitTrie.insert e (r / 2) l) ri
    else .branch l (BitTrie.insert e (r / 2) ri)

private theorem mod_two_mul_pow (x e : ℕ) :
    x % (2 * 2 ^ e) = 2 * ((x / 2) % 2 ^ e) + x % 2 := by
  have h1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  have h2 : x / 2 = 2 ^ e * (x / 2 / 2 ^ e) + (x / 2) % 2 ^ e :=
    (Nat.div_add_mod (x / 2) (2 ^ e)).symm
  have hlt1 : (x / 2) % 2 ^ e < 2 ^ e := Nat.mod_lt _ (by positivity)
  have hlt2 : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hlt : 2 * ((x / 2) % 2 ^ e) + x % 2 < 2 * 2 ^ e := by omega
  have heq : x = (2 * 2 ^ e) * (x / 2 / 2 ^ e) + (2 * ((x / 2) % 2 ^ e) + x % 2) := by
    calc x = 2 * (x / 2) + x % 2 := h1
      _ = 2 * (2 ^ e * (x / 2 / 2 ^ e) + (x / 2) % 2 ^ e) + x % 2 :=
            congrArg (fun z => 2 * z + x % 2) h2
      _ = (2 * 2 ^ e) * (x / 2 / 2 ^ e) + (2 * ((x / 2) % 2 ^ e) + x % 2) := by ring
  calc x % (2 * 2 ^ e)
      = ((2 * 2 ^ e) * (x / 2 / 2 ^ e) + (2 * ((x / 2) % 2 ^ e) + x % 2)) % (2 * 2 ^ e) :=
          congrArg (· % (2 * 2 ^ e)) heq
    _ = (2 * ((x / 2) % 2 ^ e) + x % 2) % (2 * 2 ^ e) := Nat.mul_add_mod _ _ _
    _ = 2 * ((x / 2) % 2 ^ e) + x % 2 := Nat.mod_eq_of_lt hlt

private theorem mod_two_pow_succ_eq {x r e : ℕ} (h0 : x % 2 = r % 2)
    (h1 : (x / 2) % 2 ^ e = (r / 2) % 2 ^ e) : x % 2 ^ (e + 1) = r % 2 ^ (e + 1) := by
  rw [pow_succ', mod_two_mul_pow, mod_two_mul_pow, h0, h1]

theorem BitTrie.contains_insert :
    ∀ (e r : ℕ) (t : BitTrie) (x : ℕ),
      (BitTrie.insert e r t).contains x = true → t.contains x = true ∨ x % 2 ^ e = r % 2 ^ e
  | 0, _, _, _, _ => Or.inr (by simp only [pow_zero, Nat.mod_one])
  | _ + 1, _, .leaf, _, _ => Or.inl rfl
  | e + 1, r, .empty, x, h => by
    unfold BitTrie.insert at h
    split_ifs at h with hr
    · unfold BitTrie.contains at h
      split_ifs at h with hx
      · rcases BitTrie.contains_insert e (r / 2) .empty (x / 2) h with hbot | hmod
        · exact absurd hbot (by simp [BitTrie.contains])
        · exact Or.inr (mod_two_pow_succ_eq (by omega) hmod)
      · exact absurd h (by simp [BitTrie.contains])
    · unfold BitTrie.contains at h
      split_ifs at h with hx
      · exact absurd h (by simp [BitTrie.contains])
      · rcases BitTrie.contains_insert e (r / 2) .empty (x / 2) h with hbot | hmod
        · exact absurd hbot (by simp [BitTrie.contains])
        · exact Or.inr (mod_two_pow_succ_eq (by omega) hmod)
  | e + 1, r, .branch l ri, x, h => by
    unfold BitTrie.insert at h
    split_ifs at h with hr
    · unfold BitTrie.contains at h ⊢
      split_ifs at h with hx
      · simp only [hx, ↓reduceIte]
        rcases BitTrie.contains_insert e (r / 2) l (x / 2) h with hl | hmod
        · exact Or.inl hl
        · exact Or.inr (mod_two_pow_succ_eq (by omega) hmod)
      · simp only [hx, ↓reduceIte]; exact Or.inl h
    · unfold BitTrie.contains at h ⊢
      split_ifs at h with hx
      · simp only [hx, ↓reduceIte]; exact Or.inl h
      · simp only [hx, ↓reduceIte]
        rcases BitTrie.contains_insert e (r / 2) ri (x / 2) h with hri | hmod
        · exact Or.inl hri
        · exact Or.inr (mod_two_pow_succ_eq (by omega) hmod)

theorem BitTrie.card_filter :
    ∀ (k : ℕ) (t : BitTrie), t.depth ≤ k →
      ((Finset.range (2 ^ k)).filter (fun x => t.contains x = true)).card = t.weight k
  | 0, .empty, _ => by simp [BitTrie.contains, BitTrie.weight]
  | 0, .leaf, _ => by simp [BitTrie.contains, BitTrie.weight]
  | 0, .branch l r, hd => by simp [BitTrie.depth] at hd
  | k + 1, .empty, _ => by simp [BitTrie.contains, BitTrie.weight]
  | k + 1, .leaf, _ => by simp [BitTrie.contains, BitTrie.weight]
  | k + 1, .branch l r, hd => by
    have hdl : l.depth ≤ k := by simp [BitTrie.depth] at hd; omega
    have hdr : r.depth ≤ k := by simp [BitTrie.depth] at hd; omega
    let S0 := ((Finset.range (2 ^ k)).filter (fun y => l.contains y = true)).image (2 * ·)
    let S1 := ((Finset.range (2 ^ k)).filter (fun y => r.contains y = true)).image (fun y => 2 * y + 1)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter] at hx0 hx1
      obtain ⟨a, _, rfl⟩ := hx0
      obtain ⟨b, _, hb⟩ := hx1
      omega
    have heq : (Finset.range (2 ^ (k + 1))).filter (fun x => (BitTrie.branch l r).contains x = true) = S0 ∪ S1 := by
      ext x
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      simp only [S0, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨hx, hc⟩
        unfold BitTrie.contains at hc
        by_cases hp : x % 2 = 0
        · simp only [hp, ↓reduceIte] at hc
          left; exact ⟨x / 2, ⟨by rw [pow_succ'] at hx; omega, hc⟩, by omega⟩
        · simp only [hp, ↓reduceIte] at hc
          right; exact ⟨x / 2, ⟨by rw [pow_succ'] at hx; omega, hc⟩, by omega⟩
      · rintro (⟨y, ⟨hy, hc⟩, rfl⟩ | ⟨y, ⟨hy, hc⟩, rfl⟩)
        · refine ⟨by rw [pow_succ']; omega, ?_⟩
          unfold BitTrie.contains
          have hp : (2 * y) % 2 = 0 := by omega
          have hdiv : (2 * y) / 2 = y := by omega
          simp only [hp, ↓reduceIte, hdiv]
          exact hc
        · refine ⟨by rw [pow_succ']; omega, ?_⟩
          unfold BitTrie.contains
          have hp : ¬ (2 * y + 1) % 2 = 0 := by omega
          have hdiv : (2 * y + 1) / 2 = y := by omega
          simp only [hp, ↓reduceIte, hdiv]
          exact hc
    rw [heq, Finset.card_union_of_disjoint hdisj]
    have hc0 : S0.card = l.weight k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      exact BitTrie.card_filter k l hdl
    have hc1 : S1.card = r.weight k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
      exact BitTrie.card_filter k r hdr
    rw [hc0, hc1, BitTrie.weight]

def buildTrie : List (ℕ × ℕ) → BitTrie
  | [] => .empty
  | (r, e) :: ps => BitTrie.insert e r (buildTrie ps)

theorem buildTrie_sound :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
      (buildTrie ps).contains x = true → ∃ p ∈ ps, x % 2 ^ p.2 = p.1 % 2 ^ p.2
  | [], _, h => by simp [buildTrie, BitTrie.contains] at h
  | (r, e) :: ps, x, h => by
    rcases BitTrie.contains_insert e r (buildTrie ps) x h with hold | hmod
    · obtain ⟨p, hp, hpm⟩ := buildTrie_sound ps x hold
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩
    · exact ⟨(r, e), by simp, hmod⟩

def certPairs : List (ℕ × ℕ) :=
  lowerCerts.map (fun c => (c.u0, c.e)) ++ upperCerts.map (fun c => (c.u0, c.e))

def jumpTrie : BitTrie := buildTrie certPairs

set_option maxRecDepth 100000 in
theorem jumpTrie_depth : jumpTrie.depth ≤ 19 := by decide +kernel

set_option maxRecDepth 100000 in
theorem jumpTrie_weight : jumpTrie.weight 19 = 737 := by decide +kernel

theorem jumpTrie_sound (x : ℕ) (h : jumpTrie.contains x = true) :
    CoveredJump lowerCerts upperCerts x := by
  obtain ⟨⟨r, e⟩, hmem, hmod⟩ := buildTrie_sound certPairs x h
  rcases List.mem_append.mp hmem with hl | hu
  · obtain ⟨C, hCm, hCeq⟩ := List.mem_map.mp hl
    cases hCeq
    have hlt : C.u0 < 2 ^ C.e := (lowerCerts_valid C hCm).2.1
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact Or.inl ⟨C, hCm, hmod⟩
  · obtain ⟨C, hCm, hCeq⟩ := List.mem_map.mp hu
    cases hCeq
    have hlt : C.u0 < 2 ^ C.e := (upperCerts_valid C hCm).2.1
    rw [Nat.mod_eq_of_lt hlt] at hmod
    exact Or.inr ⟨C, hCm, hmod⟩

/-- The certified jump-then-merge union covers exactly `737` residues mod `2^19`. -/
theorem covered_card_mod_2_19 :
    ((Finset.range (2 ^ 19)).filter (fun x => jumpTrie.contains x = true)).card = 737 := by
  rw [BitTrie.card_filter 19 jumpTrie jumpTrie_depth, jumpTrie_weight]

/-- The certified 2-adic share exceeds `1 / 1000` (`737 / 524288 > 1 / 1000`). -/
theorem covered_share_gt_one_thousandth :
    2 ^ 19 < 1000 * ((Finset.range (2 ^ 19)).filter (fun x => jumpTrie.contains x = true)).card := by
  rw [covered_card_mod_2_19]; norm_num

/-- Statement-level density certificate: `737` distinct residues mod `2^19` (`> 1/1000`), all in `CoveredJump`. -/
theorem exists_covered_residues_mod_2_19 :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ 19) ∧ S.card = 737 ∧ 2 ^ 19 < 1000 * S.card ∧
      ∀ x ∈ S, CoveredJump lowerCerts upperCerts x := by
  refine ⟨(Finset.range (2 ^ 19)).filter (fun x => jumpTrie.contains x = true),
    Finset.filter_subset _ _, covered_card_mod_2_19, covered_share_gt_one_thousandth, ?_⟩
  intro x hx
  exact jumpTrie_sound x (Finset.mem_filter.mp hx).2

/-! ## Strict inclusion `E' ⊊ ForwardOnE.E` -/

private theorem shortcut_one_iter (k : ℕ) :
    shortcutStep^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
    · omega

/-- `u = 977` lies in `ForwardOnE.E` (its arms reach `1` with opposite parities, `28` vs `97`). -/
theorem witness_977_in_E : E 977 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 : shortcutStep^[28] (4 * 977 - 1) = 1 := by decide +kernel
  have h2 : shortcutStep^[97] (64 * 977 - 1) = 1 := by decide +kernel
  have hfin : ∀ t < 95, shortcutStep^[t + 2] (4 * 977 - 1) ≠ shortcutStep^[t + 6] (64 * 977 - 1) := by
    decide +kernel
  intro t
  by_cases ht : t < 95
  · exact hfin t ht
  · have hge1 : 28 ≤ t + 2 := by omega
    have hge2 : 97 ≤ t + 6 := by omega
    have e1 : shortcutStep^[t + 2] (4 * 977 - 1) = shortcutStep^[t + 2 - 28] 1 := by
      calc shortcutStep^[t + 2] (4 * 977 - 1)
          = shortcutStep^[t + 2 - 28 + 28] (4 * 977 - 1) := by rw [Nat.sub_add_cancel hge1]
        _ = shortcutStep^[t + 2 - 28] (shortcutStep^[28] (4 * 977 - 1)) :=
              Function.iterate_add_apply _ _ _ _
        _ = shortcutStep^[t + 2 - 28] 1 := by rw [h1]
    have e2 : shortcutStep^[t + 6] (64 * 977 - 1) = shortcutStep^[t + 6 - 97] 1 := by
      calc shortcutStep^[t + 6] (64 * 977 - 1)
          = shortcutStep^[t + 6 - 97 + 97] (64 * 977 - 1) := by rw [Nat.sub_add_cancel hge2]
        _ = shortcutStep^[t + 6 - 97] (shortcutStep^[97] (64 * 977 - 1)) :=
              Function.iterate_add_apply _ _ _ _
        _ = shortcutStep^[t + 6 - 97] 1 := by rw [h2]
    rw [e1, e2, shortcut_one_iter, shortcut_one_iter]
    split_ifs <;> omega

/-- `u = 977` is covered by `⟨977, 16, 5⟩ ∈ lowerCerts`, hence removed from `E'`. -/
theorem witness_977_not_in_E' : ¬ E' 977 := by
  intro h
  apply h.2
  left
  refine ⟨⟨977, 16, 5⟩, ?_, by decide⟩
  simp [lowerCerts, lowerCerts0]

/-- `E'` is a strict subset of `ForwardOnE.E`. -/
theorem strict_subset_E : (∀ u, E' u → E u) ∧ ∃ u, E u ∧ ¬ E' u :=
  ⟨fun _ h => h.1, ⟨977, witness_977_in_E, witness_977_not_in_E'⟩⟩

#print axioms collatz_iff_forward_on_E'
#print axioms covered_share_gt_one_thousandth
#print axioms strict_subset_E

end CollatzConjecture.ForwardJumpMerge
