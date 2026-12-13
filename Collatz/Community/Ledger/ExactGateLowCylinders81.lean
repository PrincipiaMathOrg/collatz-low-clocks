import Collatz.Community.Ledger.ExactGateLowCylinders347

/-! # Paying the 81-bit (row 303) and 79-bit (row 314) cylinders via full Bottom + Free mod-1152 pricing

Extends `ExactGateLowCylinders347.W_le_tierFactor` to a full mod-1152 upper bound
`W n ≤ factor1152 (n % 1152) * n` that prices all `Bottom` classes as well as off-Bottom `Free`
classes:
* `81000` on `n % 1152 = 91` (`ExactGateLowCylinders.price303`),
* `243000` on `n % 1152 = 82` (`ExactGateLowCylinders.price314`),
* `128000` on `n % 576 = 244` (`ThreeExtendedSkipRank.low224` + `residueRank_224`),
* `16384000` on `n % 576 ∈ {91, 235, 379, 82}` (`ThreeExtendedSkipRank.small_bound`),
* `2097152000` on all remaining `Bottom` residues mod 576 (`ThreeLow224RankWindow.cap_rank` +
  `ThreeOriginalPrices.rank_bottom`),
* `ExactGateLowCylinders347.tierFactor (n % 576)` otherwise.

Unlocking these `68–83` bits of `Bottom`-class budget (and allowing exact two-inequality
`Move.N` descents on both arms) collapses the proved removed `D303` / `D314` cylinders from
`2^347` down to **`2^81`** on row 303 (`2^266 ≈ 1.18 × 10^80`× wider than `2^347`,
`2^403 ≈ 2.06 × 10^121`× wider than `2^484`) and **`2^79`** on row 314
(`2^268 ≈ 4.74 × 10^80`× wider than `2^347`, `2^405 ≈ 8.26 × 10^121`× wider than `2^484`):
* Row 303 (`a = 81`): 4 easy-arm descents (`81000, 128000, 128000, 128000`) and 2 hard-arm
  descents (`243000, 16384000`) meet **exactly** at `(9, 37, 230137515386337500710)`.
* Row 314 (`a = 79`): 1 easy-arm descent (`243000`) meets the 66-step hard arm **exactly** at
  `(13, 35, 135652730131424031532)`.

## Main results
* `W_le_factor1152`: exact mod-1152 upper bound `W n ≤ factor1152 (n % 1152) * n`.
* `row303_81_paid`, `row314_79_paid`: exact cylinder closures for `2^81 * z - d303_81` (`z % 9 = 8`)
  and `2^79 * z - d314_79` (`z % 9 = 7`).
* `row303_of_dvd81`, `row314_of_dvd79`: closes every `91 + 144 * i` with
  `2^81 ∣ (91 + 144 * i + D303)` and every `82 + 288 * h` with `2^79 ∣ (82 + 288 * h + D314)`.
* `criterion_without_81_79`: replaces `ExactEvenGateCriterion.Remaining` with the strictly smaller
  exact global obligation `RemainingWithout81_79`.
-/

namespace CollatzConjecture.ExactGateLowCylinders81

open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W multiplier cap)
open private scale_bound cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 small_bound from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private price303 price314 from Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

/-- `D303 % 2^81`. -/
def d303_81 : ℕ := 2413574358072712135685541

/-- `D314 % 2^79`. -/
def d314_79 : ℕ := 200061876216922791153070

/-- The 81-bit cylinder on row 303 (`B ≡ -D303 (mod 2^81)`). -/
def cyl303 (z : ℕ) : ℕ := input d303_81 81 z

/-- The 79-bit cylinder on row 314 (`B ≡ -D314 (mod 2^79)`). -/
def cyl314 (z : ℕ) : ℕ := input d314_79 79 z

/-! ## Full Bottom + Free mod-1152 upper bound on `W` -/

/-- Exact mod-1152 upper bound factor on `W n / n`, pricing both `Bottom` and off-Bottom `Free` classes. -/
def factor1152 (r : ℕ) : ℕ :=
  if r % 1152 = 91 then 81000
  else if r % 1152 = 82 then 243000
  else if r % 576 = 244 then 128000
  else if r % 576 = 91 ∨ r % 1152 = 235 ∨ r % 576 = 379 ∨ r % 576 = 82 then 16384000
  else if r % 288 = 244 ∨ r % 144 = 91 ∨ r % 288 = 82 then 2097152000
  else ExactGateLowCylinders347.tierFactor (r % 576)

theorem W_le_factor1152 (n : ℕ) : W n ≤ factor1152 (n % 1152) * n := by
  have hm1152 : n % 1152 % 1152 = n % 1152 := Nat.mod_mod _ _
  have hm576 : n % 1152 % 576 = n % 576 := Nat.mod_mod_of_dvd n (by decide)
  have hm288 : n % 1152 % 288 = n % 288 := Nat.mod_mod_of_dvd n (by decide)
  have hm144 : n % 1152 % 144 = n % 144 := Nat.mod_mod_of_dvd n (by decide)
  unfold factor1152
  rw [hm1152, hm576, hm288, hm144]
  split_ifs with h91 h82 h244 hlow hbot
  · rw [price303 h91]
  · rw [price314 h82]
  · let k := n / 288
    have hform : n = 244 + 288 * k := by dsimp [k]; omega
    have hk2 : k % 2 = 0 := by dsimp [k]; omega
    have hlo : ¬ 2 ^ 19 ∣ 56 + 72 * k := by
      intro hd
      obtain ⟨m, hm⟩ := (by decide : (16 : ℕ) ∣ 2 ^ 19).trans hd
      omega
    have hT : ThreeExtendedSkipRank.W n ≤ 128 * n := by
      rw [hform, low224 k hlo, residueRank_224]
      split <;> omega
    calc W n = ThreeLow224RankWindow.W 1 n := rfl
      _ ≤ 1000 * 1 * ThreeExtendedSkipRank.W n := scale_bound 1 n le_rfl
      _ ≤ 1000 * 1 * (128 * n) := Nat.mul_le_mul_left _ hT
      _ = 128000 * n := by ring
  · have hB : Bottom n := by unfold Bottom; omega
    have h224 : n % 288 = 244 → ¬ 2 ^ 19 ∣ 56 + 72 * (n / 288) := by intro h; omega
    have h303 : n % 144 = 91 → ¬ 2 ^ 23 ∣ 3 * n - 1 := by
      intro _ hd
      obtain ⟨m, hm⟩ := (by decide : (128 : ℕ) ∣ 2 ^ 23).trans hd
      rcases hlow with h | h | h | h <;> omega
    have h314 : n % 288 = 82 → ¬ 2 ^ 22 ∣ 46 + 162 * (n / 288) := by
      intro _ hd
      obtain ⟨m, hm⟩ := (by decide : (4 : ℕ) ∣ 2 ^ 22).trans hd
      omega
    have hT : ThreeExtendedSkipRank.W n ≤ 16384 * n := small_bound hB h224 h303 h314
    calc W n = ThreeLow224RankWindow.W 1 n := rfl
      _ ≤ 1000 * 1 * ThreeExtendedSkipRank.W n := scale_bound 1 n le_rfl
      _ ≤ 1000 * 1 * (16384 * n) := Nat.mul_le_mul_left _ hT
      _ = 16384000 * n := by ring
  · have hB : Bottom n := by unfold Bottom; exact hbot
    have hcap := cap_rank 1 n le_rfl
    rw [ThreeOriginalPrices.rank_bottom n hB] at hcap
    simpa [W] using hcap
  · exact ExactGateLowCylinders347.W_le_tierFactor n

/-! ## Mod-1152 affine form engine with exact two-inequality `Move.N` -/

/-- Represents the affine expression `2^i * 3^c * z - d`. -/
structure Form where
  i : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

def Form.eval (f : Form) (z : ℕ) : ℕ := 2 ^ f.i * 3 ^ f.c * z - f.d

def Form.valid (f : Form) : Prop := f.d < 2 ^ f.i * 3 ^ f.c

inductive Move where
  | F (k : ℕ)
  | E (k : ℕ)
  | O (k : ℕ)
  | N
  deriving DecidableEq, Repr

def stepF1 (f : Form) : Option Form :=
  if 1 ≤ f.i then
    if f.d % 2 = 0 then some ⟨f.i - 1, f.c, f.d / 2⟩
    else some ⟨f.i - 1, f.c + 1, (3 * f.d - 1) / 2⟩
  else none

def runF : ℕ → Form → Option Form
  | 0, f => some f
  | k + 1, f => match stepF1 f with
    | some f' => runF k f'
    | none => none

def runE : ℕ → Form → Form
  | 0, f => f
  | k + 1, f => runE k ⟨f.i + 1, f.c, 2 * f.d⟩

def stepO1 (f : Form) : Option Form :=
  if 1 ≤ f.c ∧ f.d % 3 = 1 then some ⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩
  else none

def runO : ℕ → Form → Option Form
  | 0, f => some f
  | k + 1, f => match stepO1 f with
    | some f' => runO k f'
    | none => none

def effFactor1152 (i d' : ℕ) : ℕ :=
  if 7 ≤ i then factor1152 ((1152 - d' % 1152) % 1152) else multiplier

def execMove (capVal penVal : ℕ) (m : Move) (f : Form) : Option Form :=
  match m with
  | .F k => runF k f
  | .E k => some (runE k f)
  | .O k => runO k f
  | .N =>
    let d' := (f.d - 1) / 9
    let fac := effFactor1152 f.i d'
    let L := fac * (2 ^ f.i * 3 ^ (f.c - 2))
    if 4 ≤ f.c ∧ f.d % 81 = 73 ∧ L ≤ capVal ∧ L + penVal < capVal + fac * d' then
      some ⟨f.i, f.c - 2, d'⟩
    else none

def execWord (capVal penVal : ℕ) : List Move → Form → Option Form
  | [], f => some f
  | m :: ms, f => match execMove capVal penVal m f with
    | some f' => execWord capVal penVal ms f'
    | none => none

/-! ## Soundness proofs -/

private def U (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_U (n : ℕ) : shortcutStep n = U n := by
  unfold U
  split_ifs with h
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inl (by omega))
  · exact shortcutStep_eq_iff_dual_parents.mpr (Or.inr ⟨by omega, by omega⟩)

private theorem form_lt_mul {f : Form} (hv : f.valid) {z : ℕ} (hz : 1 ≤ z) :
    f.d < 2 ^ f.i * 3 ^ f.c * z :=
  lt_of_lt_of_le hv (Nat.le_mul_of_pos_right _ (by omega))

private theorem form_pos {f : Form} (hv : f.valid) {z : ℕ} (hz : 1 ≤ z) : 0 < f.eval z := by
  have h := form_lt_mul hv hz
  unfold Form.eval; omega

private theorem stepF1_sound {f f' : Form} (hv : f.valid) (hs : stepF1 f = some f') :
    f'.valid ∧ ∀ z, 1 ≤ z → shortcutStep (f.eval z) = f'.eval z := by
  unfold stepF1 at hs
  split_ifs at hs with hi heven
  · simp only [Option.some.injEq] at hs; subst hs
    have hpow : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi]
    refine ⟨?_, fun z hz => ?_⟩
    · unfold Form.valid at hv ⊢; dsimp only; rw [hpow, mul_assoc] at hv; omega
    · unfold Form.eval; dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow] at hlt ⊢
      have hM : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      rw [hM] at hlt ⊢
      generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
  · simp only [Option.some.injEq] at hs; subst hs
    have hpow2 : 2 ^ f.i = 2 * 2 ^ (f.i - 1) := by rw [← pow_succ', Nat.sub_add_cancel hi]
    have hpow3 : 3 ^ (f.c + 1) = 3 * 3 ^ f.c := by rw [pow_succ]; ring
    refine ⟨?_, fun z hz => ?_⟩
    · unfold Form.valid at hv ⊢; dsimp only
      rw [hpow2] at hv; rw [hpow3]
      have h1 : 2 * 2 ^ (f.i - 1) * 3 ^ f.c = 2 * (2 ^ (f.i - 1) * 3 ^ f.c) := by ring
      have h2 : 2 ^ (f.i - 1) * (3 * 3 ^ f.c) = 3 * (2 ^ (f.i - 1) * 3 ^ f.c) := by ring
      rw [h1] at hv; rw [h2]
      generalize 2 ^ (f.i - 1) * 3 ^ f.c = M at hv ⊢
      omega
    · unfold Form.eval; dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow2] at hlt ⊢; rw [hpow3]
      have h1 : 2 * 2 ^ (f.i - 1) * 3 ^ f.c * z = 2 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      have h2 : 2 ^ (f.i - 1) * (3 * 3 ^ f.c) * z = 3 * (2 ^ (f.i - 1) * 3 ^ f.c * z) := by ring
      rw [h1] at hlt ⊢; rw [h2]
      generalize 2 ^ (f.i - 1) * 3 ^ f.c * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega

private theorem runF_sound :
    ∀ k (f f' : Form), f.valid → runF k f = some f' →
      f'.valid ∧ ∀ z, 1 ≤ z → shortcutStep^[k] (f.eval z) = f'.eval z
  | 0, f, f', hv, h => by
    simp only [runF, Option.some.injEq] at h; subst h; exact ⟨hv, fun _ _ => rfl⟩
  | k + 1, f, f', hv, h => by
    unfold runF at h
    cases hs : stepF1 f with
    | none => rw [hs] at h; contradiction
    | some f1 =>
      rw [hs] at h
      obtain ⟨hv1, hstep1⟩ := stepF1_sound hv hs
      obtain ⟨hv', hrest⟩ := runF_sound k f1 f' hv1 h
      refine ⟨hv', fun z hz => ?_⟩
      rw [Function.iterate_succ_apply, hstep1 z hz, hrest z hz]

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k + 1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (label_iterate inv k _)

private theorem stepE1_sound {z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (hz : 1 ≤ z) {f : Form} (hv : f.valid) :
    (⟨f.i + 1, f.c, 2 * f.d⟩ : Form).valid ∧
      (P (f.eval z) ↔ P ((⟨f.i + 1, f.c, 2 * f.d⟩ : Form).eval z)) := by
  have hpow2 : 2 ^ (f.i + 1) = 2 * 2 ^ f.i := by rw [pow_succ]; ring
  have hv' : (⟨f.i + 1, f.c, 2 * f.d⟩ : Form).valid := by
    unfold Form.valid at hv ⊢; dsimp only; rw [hpow2, mul_assoc]; omega
  have hstep : shortcutStep ((⟨f.i + 1, f.c, 2 * f.d⟩ : Form).eval z) = f.eval z := by
    unfold Form.eval; dsimp only
    have hlt := form_lt_mul hv hz
    rw [hpow2]
    have hM : 2 * 2 ^ f.i * 3 ^ f.c * z = 2 * (2 ^ f.i * 3 ^ f.c * z) := by ring
    rw [hM]
    generalize 2 ^ f.i * 3 ^ f.c * z = M at hlt ⊢
    rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
  exact ⟨hv', by rw [← hstep]; exact (inv _).symm⟩

private theorem runE_sound {z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (hz : 1 ≤ z) :
    ∀ k (f : Form), f.valid → (runE k f).valid ∧ (P (f.eval z) ↔ P ((runE k f).eval z))
  | 0, f, hv => ⟨hv, Iff.rfl⟩
  | k + 1, f, hv => by
    obtain ⟨hv1, hp1⟩ := stepE1_sound inv hz hv
    obtain ⟨hv2, hp2⟩ := runE_sound inv hz k ⟨f.i + 1, f.c, 2 * f.d⟩ hv1
    exact ⟨hv2, hp1.trans hp2⟩

private theorem stepO1_sound {z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (hz : 1 ≤ z) {f f' : Form}
    (hv : f.valid) (hs : stepO1 f = some f') :
    f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z)) := by
  unfold stepO1 at hs
  split_ifs at hs with hcond
  · simp only [Option.some.injEq] at hs; subst hs
    obtain ⟨hc, hd3⟩ := hcond
    have hpow2 : 2 ^ (f.i + 1) = 2 * 2 ^ f.i := by rw [pow_succ]; ring
    have hpow3 : 3 ^ f.c = 3 * 3 ^ (f.c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc]
    have hv' : (⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩ : Form).valid := by
      unfold Form.valid at hv ⊢; dsimp only
      rw [hpow3] at hv; rw [hpow2]
      have h1 : 2 ^ f.i * (3 * 3 ^ (f.c - 1)) = 3 * (2 ^ f.i * 3 ^ (f.c - 1)) := by ring
      have h2 : 2 * 2 ^ f.i * 3 ^ (f.c - 1) = 2 * (2 ^ f.i * 3 ^ (f.c - 1)) := by ring
      rw [h1] at hv; rw [h2]
      generalize 2 ^ f.i * 3 ^ (f.c - 1) = M at hv ⊢
      omega
    have hstep : shortcutStep ((⟨f.i + 1, f.c - 1, (2 * f.d + 1) / 3⟩ : Form).eval z) = f.eval z := by
      unfold Form.eval; dsimp only
      have hlt := form_lt_mul hv hz
      rw [hpow3] at hlt ⊢; rw [hpow2]
      have h1 : 2 ^ f.i * (3 * 3 ^ (f.c - 1)) * z = 3 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by ring
      have h2 : 2 * 2 ^ f.i * 3 ^ (f.c - 1) * z = 2 * (2 ^ f.i * 3 ^ (f.c - 1) * z) := by ring
      rw [h1] at hlt ⊢; rw [h2]
      generalize 2 ^ f.i * 3 ^ (f.c - 1) * z = M at hlt ⊢
      rw [shortcutStep_eq_U]; unfold U; split_ifs <;> omega
    exact ⟨hv', by rw [← hstep]; exact (inv _).symm⟩

private theorem runO_sound {z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (hz : 1 ≤ z) :
    ∀ k (f f' : Form), f.valid → runO k f = some f' →
      f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z))
  | 0, f, f', hv, h => by
    simp only [runO, Option.some.injEq] at h; subst h; exact ⟨hv, Iff.rfl⟩
  | k + 1, f, f', hv, h => by
    unfold runO at h
    cases hs : stepO1 f with
    | none => rw [hs] at h; contradiction
    | some f1 =>
      rw [hs] at h
      obtain ⟨hv1, hp1⟩ := stepO1_sound inv hz hv hs
      obtain ⟨hv2, hp2⟩ := runO_sound inv hz k f1 f' hv1 h
      exact ⟨hv2, hp1.trans hp2⟩

private theorem W_le_effFactor1152 {f : Form} {z : ℕ} (hc : 4 ≤ f.c) (hz : 1 ≤ z)
    (hv' : (⟨f.i, f.c - 2, (f.d - 1) / 9⟩ : Form).valid) :
    let f' : Form := ⟨f.i, f.c - 2, (f.d - 1) / 9⟩
    W (f'.eval z) ≤ effFactor1152 f.i f'.d * f'.eval z := by
  intro f'
  unfold effFactor1152
  split_ifs with hi
  · have hmod : f'.eval z % 1152 = (1152 - f'.d % 1152) % 1152 := by
      have h128 : 128 ∣ 2 ^ f.i := by
        simpa using Nat.pow_dvd_pow 2 hi
      have h9 : 9 ∣ 3 ^ (f.c - 2) := by
        have : 2 ≤ f.c - 2 := by omega
        simpa using Nat.pow_dvd_pow 3 this
      have h1152 : 1152 ∣ 2 ^ f.i * 3 ^ (f.c - 2) * z := by
        obtain ⟨a, ha⟩ := h128
        obtain ⟨b, hb⟩ := h9
        exact ⟨a * b * z, by rw [ha, hb]; ring⟩
      obtain ⟨q, hq⟩ := h1152
      have hlt := form_lt_mul hv' hz
      change f'.d < 2 ^ f.i * 3 ^ (f.c - 2) * z at hlt
      rw [hq] at hlt
      have heval : f'.eval z = 1152 * q - f'.d := by
        change 2 ^ f.i * 3 ^ (f.c - 2) * z - f'.d = _; rw [hq]
      rw [heval]
      omega
    have hW := W_le_factor1152 (f'.eval z)
    rwa [hmod] at hW
  · exact cap (f'.eval z)

private theorem execMove_sound {B capVal penVal z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B)
    (hz : 1 ≤ z) (hWB : capVal * z - penVal ≤ W B) (hpen : penVal ≤ capVal * z)
    {m : Move} {f f' : Form} (hv : f.valid) (hm : execMove capVal penVal m f = some f') :
    f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z)) := by
  cases m with
  | F k =>
    obtain ⟨hv', hstep⟩ := runF_sound k f f' hv hm
    exact ⟨hv', by rw [← hstep z hz]; exact label_iterate inv k _⟩
  | E k =>
    simp only [execMove, Option.some.injEq] at hm; subst hm
    exact runE_sound inv hz k f hv
  | O k =>
    exact runO_sound inv hz k f f' hv hm
  | N =>
    unfold execMove at hm
    dsimp only at hm
    split_ifs at hm with hcond
    · simp only [Option.some.injEq] at hm; subst hm
      obtain ⟨hc, hd81, hLR, hslack⟩ := hcond
      have hpow3 : 3 ^ f.c = 9 * 3 ^ (f.c - 2) := by
        have : f.c = (f.c - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hv' : (⟨f.i, f.c - 2, (f.d - 1) / 9⟩ : Form).valid := by
        unfold Form.valid at hv ⊢; dsimp only
        rw [hpow3] at hv
        have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) = 9 * (2 ^ f.i * 3 ^ (f.c - 2)) := by ring
        rw [h1] at hv
        generalize 2 ^ f.i * 3 ^ (f.c - 2) = M at hv ⊢
        omega
      let f' : Form := ⟨f.i, f.c - 2, (f.d - 1) / 9⟩
      have h9eq : 9 * f'.eval z - 1 = f.eval z := by
        change 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) - 1 = 2 ^ f.i * 3 ^ f.c * z - f.d
        have hlt := form_lt_mul hv hz
        rw [hpow3] at hlt ⊢
        have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z) := by ring
        rw [h1] at hlt ⊢
        generalize 2 ^ f.i * 3 ^ (f.c - 2) * z = M at hlt ⊢
        omega
      have hpos : 0 < f'.eval z := form_pos hv' hz
      have hmod9 : f'.eval z % 9 = 1 := by
        have hpow9 : 9 ∣ 3 ^ (f.c - 2) := by
          have : 2 ≤ f.c - 2 := by omega
          simpa using Nat.pow_dvd_pow 3 this
        obtain ⟨q, hq⟩ := hpow9
        have hlt := form_lt_mul hv' hz
        change (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z at hlt
        change (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) % 9 = 1
        rw [hq] at hlt ⊢
        have hM : 2 ^ f.i * (9 * q) * z = 9 * (2 ^ f.i * q * z) := by ring
        rw [hM] at hlt ⊢
        generalize 2 ^ f.i * q * z = M at hlt ⊢
        omega
      have hWlt : W (f'.eval z) < W B := by
        let fac := effFactor1152 f.i f'.d
        let L := fac * (2 ^ f.i * 3 ^ (f.c - 2))
        change L ≤ capVal at hLR
        change L + penVal < capVal + fac * f'.d at hslack
        have hWfac : W (f'.eval z) ≤ fac * f'.eval z := W_le_effFactor1152 hc hz hv'
        have hlt' : f'.d ≤ 2 ^ f.i * 3 ^ (f.c - 2) * z := Nat.le_of_lt (form_lt_mul hv' hz)
        have hfn : fac * f'.eval z + fac * f'.d = L * z := by
          change fac * (2 ^ f.i * 3 ^ (f.c - 2) * z - f'.d) + fac * f'.d =
            fac * (2 ^ f.i * 3 ^ (f.c - 2)) * z
          rw [Nat.mul_sub, Nat.sub_add_cancel (Nat.mul_le_mul_left fac hlt')]
          ring
        have hdiff : L * z + (capVal - L) ≤ capVal * z := by
          have h1 : (capVal - L) * 1 ≤ (capVal - L) * z := Nat.mul_le_mul_left _ hz
          have h2 : L * z + (capVal - L) * z = capVal * z := by
            rw [← Nat.add_mul, Nat.add_sub_of_le hLR]
          omega
        have hstrict : fac * f'.eval z < capVal * z - penVal := by
          have hadd : (capVal * z - penVal) + penVal = capVal * z := Nat.sub_add_cancel hpen
          have hLR' : L + (capVal - L) = capVal := Nat.add_sub_of_le hLR
          omega
        exact lt_of_le_of_lt hWfac (lt_of_lt_of_le hstrict hWB)
      have hagree : P (f'.eval z) ↔ P (9 * f'.eval z - 1) := below (f'.eval z) hpos hmod9 hWlt
      rw [h9eq] at hagree
      exact ⟨hv', hagree.symm⟩

private theorem execWord_sound {B capVal penVal z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith W P B)
    (hz : 1 ≤ z) (hWB : capVal * z - penVal ≤ W B) (hpen : penVal ≤ capVal * z) :
    ∀ (w : List Move) (f f' : Form), f.valid → execWord capVal penVal w f = some f' →
      f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z))
  | [], f, f', hv, h => by
    simp only [execWord, Option.some.injEq] at h; subst h; exact ⟨hv, Iff.rfl⟩
  | m :: ms, f, f', hv, h => by
    unfold execWord at h
    cases hm : execMove capVal penVal m f with
    | none => rw [hm] at h; contradiction
    | some f1 =>
      rw [hm] at h
      obtain ⟨hv1, hp1⟩ := execMove_sound inv below hz hWB hpen hv hm
      obtain ⟨hv2, hp2⟩ := execWord_sound inv below hz hWB hpen ms f1 f' hv1 h
      exact ⟨hv2, hp1.trans hp2⟩

/-! ## Row 303 (`a = 81`) and Row 314 (`a = 79`) certificates -/

def word303Easy : List Move :=
  [ .F 75, .E 1, .O 1, .E 4, .O 3, .E 2, .O 2, .E 4, .O 1, .E 4, .O 2, .E 1, .O 1, .E 3, .O 2,
    .E 1, .O 1, .E 1, .N,
    .F 40, .O 1, .E 2, .O 1, .E 2, .O 1, .E 3, .O 2, .E 2, .O 1, .E 1, .O 1, .E 2, .O 1, .E 2,
    .O 1, .E 1, .O 2, .E 2, .O 2, .N,
    .F 30, .E 2, .O 1, .E 5, .O 3, .E 2, .O 2, .E 1, .O 2, .E 1, .O 1, .E 3, .O 3, .E 2, .O 2,
    .E 2, .O 2, .N,
    .F 34, .E 2, .O 1, .E 4, .O 1, .E 1, .O 2, .E 4, .O 3, .E 2, .O 1, .E 1, .O 3, .E 2, .O 2,
    .N,
    .F 20 ]

def word303Hard : List Move :=
  [ .F 66, .E 1, .O 1, .E 9, .O 1, .E 2, .O 3, .E 1, .O 1, .E 1, .O 1, .N,
    .F 36, .O 4, .E 3, .O 1, .E 1, .O 3, .E 2, .O 2, .E 4, .O 1, .E 1, .O 1, .E 3, .O 1, .E 1,
    .O 2, .E 1, .O 1, .E 1, .O 1, .N,
    .F 25 ]

def word314Easy : List Move :=
  [ .F 79, .E 2, .O 1, .E 2, .O 2, .E 2, .O 2, .E 2, .O 1, .E 5, .O 2, .E 1, .O 3, .E 1, .O 1,
    .E 1, .O 1, .N,
    .F 16 ]

def word314Hard : List Move := [ .F 66 ]

private theorem d303_81_small : d303_81 < 2 ^ 81 := by decide +kernel
private theorem d314_79_small : d314_79 < 2 ^ 79 := by decide +kernel
private theorem d303_81_mod : D303 % 2 ^ 81 = d303_81 := by decide +kernel
private theorem d314_79_mod : D314 % 2 ^ 79 = d314_79 := by decide +kernel

private theorem phaseMod {a d r0 z b : ℕ} (hr : z % 9 = r0) (hsmall : d ≤ 2 ^ a * r0)
    (hhead : (2 ^ a * r0 - d) % 1152 = b) (hmul : (2 ^ a * 9) % 1152 = 0) :
    input d a z % 1152 = b := by
  have f : z = r0 + 9 * (z / 9) := by omega
  have e : input d a z = (2 ^ a * r0 - d) + (2 ^ a * 9) * (z / 9) := by
    unfold input
    conv_lhs => rw [f, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.sub_add_comm hsmall
  rw [e, Nat.add_mod, Nat.mul_mod, hhead, hmul]
  have hb : b < 1152 := hhead ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303_mod1152 {z : ℕ} (r : z % 9 = 8) : cyl303 z % 1152 = 91 :=
  phaseMod r (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row314_mod1152 {z : ℕ} (r : z % 9 = 7) : cyl314 z % 1152 = 82 :=
  phaseMod r (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row303_price {z : ℕ} (r : z % 9 = 8) : W (cyl303 z) = 81000 * cyl303 z :=
  price303 (row303_mod1152 r)

theorem row314_price {z : ℕ} (r : z % 9 = 7) : W (cyl314 z) = 243000 * cyl314 z :=
  price314 (row314_mod1152 r)

private theorem nine_input {a d z : ℕ} (hd : d < 2 ^ a) (hz : 1 ≤ z) :
    9 * input d a z - 1 = (⟨a, 2, 9 * d + 1⟩ : Form).eval z := by
  have hle : d ≤ 2 ^ a * z := (Nat.le_of_lt hd).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hle9 : 9 * d + 1 ≤ 9 * (2 ^ a * z) := by
    have hlt : d < 2 ^ a * z := lt_of_lt_of_le hd (Nat.le_mul_of_pos_right _ (by omega))
    omega
  unfold input Form.eval; dsimp only
  have h1 : 2 ^ a * 3 ^ 2 * z = 9 * (2 ^ a * z) := by ring
  rw [h1, Nat.mul_sub, Nat.sub_sub]

private theorem row303_easy_run :
    execWord (81000 * 2 ^ 81) (81000 * d303_81) word303Easy ⟨81, 0, d303_81⟩ =
      some ⟨9, 37, 230137515386337500710⟩ := by
  decide +kernel

private theorem row303_hard_run :
    execWord (81000 * 2 ^ 81) (81000 * d303_81) word303Hard ⟨81, 2, 9 * d303_81 + 1⟩ =
      some ⟨9, 37, 230137515386337500710⟩ := by
  decide +kernel

private theorem row314_easy_run :
    execWord (243000 * 2 ^ 79) (243000 * d314_79) word314Easy ⟨79, 0, d314_79⟩ =
      some ⟨13, 35, 135652730131424031532⟩ := by
  decide +kernel

private theorem row314_hard_run :
    execWord (243000 * 2 ^ 79) (243000 * d314_79) word314Hard ⟨79, 2, 9 * d314_79 + 1⟩ =
      some ⟨13, 35, 135652730131424031532⟩ := by
  decide +kernel

private theorem cap_sub_eq_W {B m a d z : ℕ} (hB : B = input d a z) (hW : W B = m * B) :
    (m * 2 ^ a) * z - m * d ≤ W B := by
  rw [hW, hB]
  unfold input
  rw [Nat.mul_sub, Nat.mul_assoc]

/-- Row 303: every `B = 2^81 * z - d303_81` (`z ≥ 1`, `z % 9 = 8`) is paid at `W`. -/
theorem row303_81_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 8) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl303 z)) :
    P (cyl303 z) ↔ P (9 * cyl303 z - 1) := by
  have hWB : (81000 * 2 ^ 81) * z - 81000 * d303_81 ≤ W (cyl303 z) :=
    cap_sub_eq_W rfl (row303_price r)
  have hpen : 81000 * d303_81 ≤ (81000 * 2 ^ 81) * z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 81000
      ((Nat.le_of_lt d303_81_small).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hvEasy : (⟨81, 0, d303_81⟩ : Form).valid := by
    unfold Form.valid; dsimp only; rw [pow_zero, mul_one]; exact d303_81_small
  have hvHard : (⟨81, 2, 9 * d303_81 + 1⟩ : Form).valid := by
    unfold Form.valid; dsimp only
    have hlt := d303_81_small
    have h1 : 2 ^ 81 * 3 ^ 2 = 9 * 2 ^ 81 := by ring
    rw [h1]; generalize (2 : ℕ) ^ 81 = M at hlt ⊢; omega
  have heasy := (execWord_sound inv below hz hWB hpen word303Easy _ _ hvEasy row303_easy_run).2
  have hhard := (execWord_sound inv below hz hWB hpen word303Hard _ _ hvHard row303_hard_run).2
  have heq0 : (⟨81, 0, d303_81⟩ : Form).eval z = cyl303 z := by
    unfold Form.eval cyl303 input; dsimp only; rw [pow_zero, mul_one]
  rw [heq0] at heasy
  rw [← nine_input d303_81_small hz] at hhard
  exact heasy.trans hhard.symm

/-- Row 314: every `B = 2^79 * z - d314_79` (`z ≥ 1`, `z % 9 = 7`) is paid at `W`. -/
theorem row314_79_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 7) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl314 z)) :
    P (cyl314 z) ↔ P (9 * cyl314 z - 1) := by
  have hWB : (243000 * 2 ^ 79) * z - 243000 * d314_79 ≤ W (cyl314 z) :=
    cap_sub_eq_W rfl (row314_price r)
  have hpen : 243000 * d314_79 ≤ (243000 * 2 ^ 79) * z := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 243000
      ((Nat.le_of_lt d314_79_small).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hvEasy : (⟨79, 0, d314_79⟩ : Form).valid := by
    unfold Form.valid; dsimp only; rw [pow_zero, mul_one]; exact d314_79_small
  have hvHard : (⟨79, 2, 9 * d314_79 + 1⟩ : Form).valid := by
    unfold Form.valid; dsimp only
    have hlt := d314_79_small
    have h1 : 2 ^ 79 * 3 ^ 2 = 9 * 2 ^ 79 := by ring
    rw [h1]; generalize (2 : ℕ) ^ 79 = M at hlt ⊢; omega
  have heasy := (execWord_sound inv below hz hWB hpen word314Easy _ _ hvEasy row314_easy_run).2
  have hhard := (execWord_sound inv below hz hWB hpen word314Hard _ _ hvHard row314_hard_run).2
  have heq0 : (⟨79, 0, d314_79⟩ : Form).eval z = cyl314 z := by
    unfold Form.eval cyl314 input; dsimp only; rw [pow_zero, mul_one]
  rw [heq0] at heasy
  rw [← nine_input d314_79_small hz] at hhard
  exact heasy.trans hhard.symm

/-! ## Strictly smaller exact global criterion (`2^266`× / `2^268`× wider than `criterion_without_347`) -/

private theorem z_mod9_of_row303 {z : ℕ} (hz : 1 ≤ z) (h91 : cyl303 z % 144 = 91) :
    z % 9 = 8 := by
  have hD : d303_81 ≤ 2 ^ 81 * z :=
    (Nat.le_of_lt d303_81_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 81 * z) % 9 = (cyl303 z + d303_81) % 9 := by
    unfold cyl303 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl303 z % 9 = 1 := by omega
  have h2 : d303_81 % 9 = 0 := by decide
  have h3 : (2 ^ 81) % 9 = 8 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

private theorem z_mod9_of_row314 {z : ℕ} (hz : 1 ≤ z) (h82 : cyl314 z % 288 = 82) :
    z % 9 = 7 := by
  have hD : d314_79 ≤ 2 ^ 79 * z :=
    (Nat.le_of_lt d314_79_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 79 * z) % 9 = (cyl314 z + d314_79) % 9 := by
    unfold cyl314 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl314 z % 9 = 1 := by omega
  have h2 : d314_79 % 9 = 4 := by decide
  have h3 : (2 ^ 79) % 9 = 2 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

/-- Row 303: every `91 + 144 * i` in the `2^81` cylinder `2^81 ∣ (91 + 144 * i + D303)` is paid. -/
theorem row303_of_dvd81 {i : ℕ} (hdvd : 2 ^ 81 ∣ (91 + 144 * i + D303)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (91 + 144 * i)) :
    P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1) := by
  have hdvd' : 2 ^ 81 ∣ (91 + 144 * i + d303_81) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rw [Nat.add_mod, ← d303_81_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hdvd
  obtain ⟨z, hzEq⟩ := hdvd'
  have hz : 1 ≤ z := by
    by_contra h0
    have hz0 : z = 0 := by omega
    rw [hz0, Nat.mul_zero] at hzEq
    have hposD : 0 < d303_81 := by decide
    omega
  have hB : 91 + 144 * i = cyl303 z := by
    unfold cyl303 input; rw [← hzEq, Nat.add_sub_cancel]
  have hr : z % 9 = 8 := z_mod9_of_row303 hz (by rw [← hB]; omega)
  rw [hB] at below ⊢
  exact row303_81_paid hz hr inv below

/-- Row 314: every `82 + 288 * h` in the `2^79` cylinder `2^79 ∣ (82 + 288 * h + D314)` is paid. -/
theorem row314_of_dvd79 {h : ℕ} (hdvd : 2 ^ 79 ∣ (82 + 288 * h + D314)) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  have hdvd' : 2 ^ 79 ∣ (82 + 288 * h + d314_79) := by
    rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
    rw [Nat.add_mod, ← d314_79_mod, Nat.mod_mod, ← Nat.add_mod]
    exact hdvd
  obtain ⟨z, hzEq⟩ := hdvd'
  have hz : 1 ≤ z := by
    by_contra h0
    have hz0 : z = 0 := by omega
    rw [hz0, Nat.mul_zero] at hzEq
    have hposD : 0 < d314_79 := by decide
    omega
  have hB : 82 + 288 * h = cyl314 z := by
    unfold cyl314 input; rw [← hzEq, Nat.add_sub_cancel]
  have hr : z % 9 = 7 := z_mod9_of_row314 hz (by rw [← hB]; omega)
  rw [hB] at below ⊢
  exact row314_79_paid hz hr inv below

/-- `ExactEvenGateCriterion.Remaining` with the 81-bit row-303 cylinder and 79-bit row-314 cylinder removed. -/
def RemainingWithout81_79 (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    ¬ 2 ^ 81 ∣ (91 + 144 * i + D303) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 79 ∣ (82 + 288 * h + D314) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces strictly to `RemainingWithout81_79`. -/
theorem criterion_without_81_79 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithout81_79 P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, fun i h1 h2 _ => h303 i h1 h2, fun h h1 h2 _ => h314 h h1 h2⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, fun i h1 h2 below => ?_, fun h h1 h2 below => ?_⟩
    · by_cases hdvd : 2 ^ 81 ∣ (91 + 144 * i + D303)
      · exact row303_of_dvd81 hdvd inv below
      · exact h303 i h1 h2 hdvd below
    · by_cases hdvd : 2 ^ 79 ∣ (82 + 288 * h + D314)
      · exact row314_of_dvd79 hdvd inv below
      · exact h314 h h1 h2 hdvd below

#print axioms W_le_factor1152
#print axioms row303_mod1152
#print axioms row314_mod1152
#print axioms row303_price
#print axioms row314_price
#print axioms row303_81_paid
#print axioms row314_79_paid
#print axioms row303_of_dvd81
#print axioms row314_of_dvd79
#print axioms criterion_without_81_79

end CollatzConjecture.ExactGateLowCylinders81
