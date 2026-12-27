import Collatz.Community.Ledger.ExactGateLowCylinders
import Collatz.Ledger.ShortcutDualFlux

/-! # Paying the 347-bit cylinders on rows 303 and 314 via free-tier ninefold descents and exact arm meeting

Extends the affine-form engine of `ExactGateLowCylinders440` with exact off-Bottom `Free` tier
pricing on ninefold descents `Move.N`: whenever `6 ≤ f.i` and `4 ≤ f.c`, the descent site
`n = 2^f.i * 3^(f.c - 2) * z - d'` has constant residue `r = (576 - d' % 576) % 576` modulo 576,
so when `¬Bottom r` and `Free r`, `W n = 2097152000 * weight (tier r) * n` (saving `+7.25` to
`+56.42` bits over the worst-case charged `multiplier` on tiers 5..1).

Using a single 9-descent word `word347` (visiting free sites of tiers 4, 3, 4, 4, 4, 4, 4, 5, 1),
the hard arm meets the 347-step easy arm **exactly** at `(0, 160, 44)` on row 303 and at
`(0, 161, 44)` on row 314—closing both `2^347` cylinders (`2^93`× wider than `2^440`) without
needing the even-index wallet at all.

## Main results
* `W_le_tierFactor`: exact mod-576 upper bound `W n ≤ tierFactor (n % 576) * n`.
* `row303_347_paid`, `row314_347_paid`: for every `z ≥ 1` with `z % 9 = 2`, `B = 2^347 * z - D303`
  (resp. `D314`) satisfies `B % 1152 = 91` (`82`), `W B = 81000 * B` (`243000 * B`), and
  `P B ↔ P (9 * B - 1)` from `inv` and `TriplingAgreementBelowWith W P B`.
* `row303_ge347_paid`, `row314_ge347_paid`: immediate sub-cylinder consequences for all `a ≥ 347`.
* `criterion_without_347`: replaces `ExactEvenGateCriterion.Remaining` with `RemainingWithout347`,
  removing `2^347 ∣ (91 + 144*i + D303)` on row 303 and `2^347 ∣ (82 + 288*h + D314)` on row 314.
-/

namespace CollatzConjecture.ExactGateLowCylinders347

open Function TriplingNineStackedThree ExactGateLowCylindersOrbit
open EvenCoverActualParent (W multiplier cap)
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree
open private off_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private price303 price314 from Collatz.Community.Ledger.ExactGateLowCylinders

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

/-- The 347-bit cylinder on row 303. -/
def cyl303 (z : ℕ) : ℕ := input D303 347 z

/-- The 347-bit cylinder on row 314. -/
def cyl314 (z : ℕ) : ℕ := input D314 347 z

/-! ## Exact off-Bottom Free tier factor mod 576 -/

def isFreeFlag (r : ℕ) : Bool :=
  r % 288 != 28 && TriplingClockTwoNine.marks.all (fun c => r % c.1 != c.2)

def isOffBottomFree (r : ℕ) : Bool :=
  !(r % 288 == 244 || r % 144 == 91 || r % 288 == 82) && isFreeFlag r

def tierOfMod (r : ℕ) : ℕ :=
  if r % 144 == 10 then 5
  else if r % 144 == 46 then 4
  else if r % 288 == 118 then 3
  else if r % 576 == 568 then 2
  else if r % 576 == 460 then 1
  else 0

/-- Exact rank multiplier `W n / n` on off-Bottom `Free` classes mod 576, falling back to `multiplier`. -/
def tierFactor (r : ℕ) : ℕ :=
  if isOffBottomFree r then 2097152000 * weight (tierOfMod r) else multiplier

private theorem free_of_flag : ∀ r : Fin 576, isFreeFlag r.val = true → Free r.val := by
  decide +kernel

private theorem notBottom_of_flag :
    ∀ r : Fin 576, isOffBottomFree r.val = true →
      r.val % 288 ≠ 244 ∧ r.val % 144 ≠ 91 ∧ r.val % 288 ≠ 82 := by
  decide +kernel

private theorem weight_pos (t : ℕ) : 0 < weight t := by
  rcases t with _ | _ | _ | _ | _ | _ | _ <;> simp [weight]

private theorem tierFactor_pos (r : ℕ) : 0 < tierFactor r := by
  unfold tierFactor
  split_ifs
  · exact Nat.mul_pos (by decide) (weight_pos _)
  · decide

theorem W_le_tierFactor (n : ℕ) : W n ≤ tierFactor (n % 576) * n := by
  by_cases hcond : isOffBottomFree (n % 576) = true
  · have hcond' := hcond
    unfold isOffBottomFree at hcond'
    have hflag : isFreeFlag (n % 576) = true := ((Bool.and_eq_true _ _).mp hcond').2
    have hnb := notBottom_of_flag ⟨n % 576, Nat.mod_lt _ (by decide)⟩ hcond
    dsimp only at hnb
    have hnotBot : ¬ Bottom n := by
      unfold Bottom
      omega
    have hfree : Free n :=
      (free_mod n).mp (free_of_flag ⟨n % 576, Nat.mod_lt _ (by decide)⟩ hflag)
    have htier : tier n = tierOfMod (n % 576) := by
      simp only [tier, tierOfMod, beq_iff_eq,
        show n % 576 % 144 = n % 144 by omega,
        show n % 576 % 288 = n % 288 by omega,
        show n % 576 % 576 = n % 576 by omega]
    have hW : W n = 2097152000 * weight (tierOfMod (n % 576)) * n := by
      change ThreeLow224RankWindow.W 1 n = _
      rw [off_rank 1 n hnotBot]
      unfold rank
      rw [ite_eq_left hfree, htier]
      ring
    simp [tierFactor, hcond, hW]
  · simp [tierFactor, hcond]
    exact cap n

/-! ## Tier-aware affine form engine -/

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

def effFactor (i d' : ℕ) : ℕ :=
  if 6 ≤ i then tierFactor ((576 - d' % 576) % 576) else multiplier

def execMove (capVal penVal : ℕ) (m : Move) (f : Form) : Option Form :=
  match m with
  | .F k => runF k f
  | .E k => some (runE k f)
  | .O k => runO k f
  | .N =>
    let d' := (f.d - 1) / 9
    let fac := effFactor f.i d'
    if 4 ≤ f.c ∧ f.d % 81 = 73 ∧ 0 < d' ∧
        fac * (2 ^ f.i * 3 ^ (f.c - 2)) + penVal ≤ capVal then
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
    obtain ⟨hv1, h1⟩ := stepE1_sound inv hz hv
    obtain ⟨hv2, h2⟩ := runE_sound inv hz k ⟨f.i + 1, f.c, 2 * f.d⟩ hv1
    exact ⟨hv2, h1.trans h2⟩

private theorem stepO1_sound {z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (hz : 1 ≤ z) {f f' : Form}
    (hv : f.valid) (hs : stepO1 f = some f') :
    f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z)) := by
  unfold stepO1 at hs
  split_ifs at hs with hcond
  simp only [Option.some.injEq] at hs; subst hs
  obtain ⟨hc1, hd3⟩ := hcond
  have hpow2 : 2 ^ (f.i + 1) = 2 * 2 ^ f.i := by rw [pow_succ]; ring
  have hpow3 : 3 ^ f.c = 3 * 3 ^ (f.c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc1]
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
      obtain ⟨hv1, h1⟩ := stepO1_sound inv hz hv hs
      obtain ⟨hv2, h2⟩ := runO_sound inv hz k f1 f' hv1 h
      exact ⟨hv2, h1.trans h2⟩

private theorem coeff_price_lt {C A tariff D a z d : ℕ}
    (hC : 0 < C) (hz : 1 ≤ z) (hd : 0 < d) (hdlt : d < A * z)
    (hbound : C * A + tariff * D ≤ tariff * 2 ^ a) :
    C * (A * z - d) < tariff * (2 ^ a * z - D) := by
  have h1 : C * (A * z - d) < C * (A * z) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hC
  have h2 : C * (A * z) + tariff * D ≤ tariff * (2 ^ a * z) := by
    have hDz : tariff * D ≤ tariff * D * z := Nat.le_mul_of_pos_right _ (by omega)
    have hmul : (C * A + tariff * D) * z ≤ (tariff * 2 ^ a) * z :=
      Nat.mul_le_mul_right z hbound
    calc
      C * (A * z) + tariff * D ≤ C * A * z + tariff * D * z := by
        rw [Nat.mul_assoc]; exact Nat.add_le_add_left hDz _
      _ = (C * A + tariff * D) * z := by ring
      _ ≤ (tariff * 2 ^ a) * z := hmul
      _ = tariff * (2 ^ a * z) := by ring
  have h3 : tariff * (2 ^ a * z - D) = tariff * (2 ^ a * z) - tariff * D :=
    Nat.mul_sub tariff (2 ^ a * z) D
  rw [h3]
  omega

private theorem effFactor_pos (i d' : ℕ) : 0 < effFactor i d' := by
  unfold effFactor
  split_ifs
  · exact tierFactor_pos _
  · decide

private theorem execMove_sound {tariff D a z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hz : 1 ≤ z)
    (hW : W (input D a z) = tariff * input D a z)
    (below : TriplingAgreementBelowWith W P (input D a z))
    {m : Move} {f f' : Form} (hv : f.valid)
    (hm : execMove (tariff * 2 ^ a) (tariff * D) m f = some f') :
    f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z)) := by
  cases m with
  | F k =>
    obtain ⟨hv', hiter⟩ := runF_sound k f f' hv hm
    exact ⟨hv', by rw [← hiter z hz]; exact label_iterate inv k (f.eval z)⟩
  | E k =>
    simp only [execMove, Option.some.injEq] at hm; subst hm
    exact runE_sound inv hz k f hv
  | O k =>
    exact runO_sound inv hz k f f' hv hm
  | N =>
    unfold execMove at hm
    dsimp only at hm
    split_ifs at hm with hcond
    simp only [Option.some.injEq] at hm; subst hm
    obtain ⟨hc4, hd81, hdpos, hbound⟩ := hcond
    have hpow3 : 3 ^ f.c = 9 * 3 ^ (f.c - 2) := by
      calc 3 ^ f.c = 3 ^ ((f.c - 2) + 2) := by congr 1; omega
        _ = 9 * 3 ^ (f.c - 2) := by rw [pow_add]; ring
    have hpow3' : 3 ^ (f.c - 2) = 9 * 3 ^ (f.c - 4) := by
      calc 3 ^ (f.c - 2) = 3 ^ ((f.c - 4) + 2) := by congr 1; omega
        _ = 9 * 3 ^ (f.c - 4) := by rw [pow_add]; ring
    let f' : Form := ⟨f.i, f.c - 2, (f.d - 1) / 9⟩
    have hv' : f'.valid := by
      unfold Form.valid at hv ⊢
      dsimp only [f']
      rw [hpow3] at hv
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) = 9 * (2 ^ f.i * 3 ^ (f.c - 2)) := by ring
      rw [h1] at hv
      omega
    have hpos : 0 < f'.eval z := form_pos hv' hz
    have hmod9 : f'.eval z % 9 = 1 := by
      have hlt : (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z := form_lt_mul hv' hz
      change (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) % 9 = 1
      rw [hpow3'] at hlt ⊢
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 4)) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 4) * z) := by ring
      rw [h1] at hlt ⊢
      generalize 2 ^ f.i * 3 ^ (f.c - 4) * z = M at hlt ⊢
      omega
    have hnine : 9 * f'.eval z - 1 = f.eval z := by
      have hlt : (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z := form_lt_mul hv' hz
      change 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) - 1 = 2 ^ f.i * 3 ^ f.c * z - f.d
      rw [hpow3]
      have h1 : 2 ^ f.i * (9 * 3 ^ (f.c - 2)) * z = 9 * (2 ^ f.i * 3 ^ (f.c - 2) * z) := by ring
      rw [h1, Nat.mul_sub]
      generalize 2 ^ f.i * 3 ^ (f.c - 2) * z = M at hlt ⊢
      omega
    have hWle : W (f'.eval z) ≤ effFactor f.i ((f.d - 1) / 9) * f'.eval z := by
      unfold effFactor
      split_ifs with hi6
      · have hpow2 : 2 ^ f.i = 64 * 2 ^ (f.i - 6) := by
          calc 2 ^ f.i = 2 ^ ((f.i - 6) + 6) := by congr 1; omega
            _ = 64 * 2 ^ (f.i - 6) := by rw [pow_add]; ring
        have hmod576 : f'.eval z % 576 = (576 - (f.d - 1) / 9 % 576) % 576 := by
          have hlt : (f.d - 1) / 9 < 2 ^ f.i * 3 ^ (f.c - 2) * z := form_lt_mul hv' hz
          change (2 ^ f.i * 3 ^ (f.c - 2) * z - (f.d - 1) / 9) % 576 = _
          rw [hpow2, hpow3'] at hlt ⊢
          have h1 : 64 * 2 ^ (f.i - 6) * (9 * 3 ^ (f.c - 4)) * z =
              576 * (2 ^ (f.i - 6) * 3 ^ (f.c - 4) * z) := by ring
          rw [h1] at hlt ⊢
          generalize 2 ^ (f.i - 6) * 3 ^ (f.c - 4) * z = M at hlt ⊢
          omega
        rw [← hmod576]
        exact W_le_tierFactor (f'.eval z)
      · exact cap (f'.eval z)
    have hWlt : W (f'.eval z) < W (input D a z) := by
      have hfacpos : 0 < effFactor f.i ((f.d - 1) / 9) := effFactor_pos _ _
      have hlt_cap := coeff_price_lt hfacpos hz hdpos (form_lt_mul hv' hz) hbound
      calc
        W (f'.eval z) ≤ effFactor f.i ((f.d - 1) / 9) * f'.eval z := hWle
        _ < tariff * (2 ^ a * z - D) := hlt_cap
        _ = W (input D a z) := hW.symm
    have hQ := below (f'.eval z) hpos hmod9 hWlt
    rw [hnine] at hQ
    exact ⟨hv', hQ.symm⟩

private theorem execWord_sound {tariff D a z : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hz : 1 ≤ z)
    (hW : W (input D a z) = tariff * input D a z)
    (below : TriplingAgreementBelowWith W P (input D a z)) :
    ∀ (ms : List Move) (f f' : Form), f.valid →
      execWord (tariff * 2 ^ a) (tariff * D) ms f = some f' →
      f'.valid ∧ (P (f.eval z) ↔ P (f'.eval z))
  | [], f, f', hv, h => by
    simp only [execWord, Option.some.injEq] at h; subst h; exact ⟨hv, Iff.rfl⟩
  | m :: ms, f, f', hv, h => by
    unfold execWord at h
    cases hm : execMove (tariff * 2 ^ a) (tariff * D) m f with
    | none => rw [hm] at h; contradiction
    | some f1 =>
      rw [hm] at h
      obtain ⟨hv1, hiff1⟩ := execMove_sound inv hz hW below hv hm
      obtain ⟨hv', hiff2⟩ := execWord_sound inv hz hW below ms f1 f' hv1 h
      exact ⟨hv', hiff1.trans hiff2⟩

/-! ## The 9-descent depth-347 word and exact arm-to-arm meeting -/

/-- The 9-descent free-tier word (tiers 4, 3, 4, 4, 4, 4, 4, 5, 1) meeting the 347-step easy arm. -/
def word347 : List Move :=
  [ .F 347,
    .O 1, .E 2, .O 1, .E 3, .O 1, .E 2, .O 1, .N,
    .F 7, .O 1, .E 1, .O 4, .E 1, .O 3, .E 1, .O 1, .E 3, .O 2, .E 3, .O 1, .N,
    .F 22, .E 8, .O 2, .E 2, .O 1, .N,
    .E 1, .O 1, .E 1, .O 2, .E 2, .O 1, .N,
    .F 24, .E 2, .O 1, .E 2, .O 2, .E 1, .O 3, .E 2, .O 1, .E 2, .O 1, .N,
    .F 16, .E 6, .O 1, .E 2, .O 1, .E 1, .O 3, .E 1, .O 2, .E 2, .O 1, .N,
    .F 20, .O 1, .E 2, .O 2, .E 2, .O 1, .N,
    .F 6, .O 1, .E 1, .O 3, .E 1, .O 1, .E 3, .O 3, .E 2, .O 1, .E 3, .O 2, .E 1, .O 1, .E 1, .O 1, .E 1, .O 2, .E 1, .O 1, .N,
    .F 13, .N,
    .F 20 ]

private theorem row303_easy_run :
    runF 347 ⟨347, 0, D303⟩ = some ⟨0, 160, 44⟩ := by decide +kernel

private theorem row303_hard_run :
    execWord (81000 * 2 ^ 347) (81000 * D303) word347 ⟨347, 2, 9 * D303 + 1⟩ =
      some ⟨0, 160, 44⟩ := by decide +kernel

private theorem row314_easy_run :
    runF 347 ⟨347, 2, 9 * D314 + 1⟩ = some ⟨0, 161, 44⟩ := by decide +kernel

private theorem row314_hard_run :
    execWord (243000 * 2 ^ 347) (243000 * D314) word347 ⟨347, 0, D314⟩ =
      some ⟨0, 161, 44⟩ := by decide +kernel

private theorem D303_small : D303 < 2 ^ 347 := by decide +kernel
private theorem D303_9_small : 9 * D303 + 1 < 2 ^ 347 * 3 ^ 2 := by decide +kernel
private theorem D314_small : D314 < 2 ^ 347 := by decide +kernel
private theorem D314_9_small : 9 * D314 + 1 < 2 ^ 347 * 3 ^ 2 := by decide +kernel

/-! ## Residue and rank lemmas at depth 347 -/

private theorem phase347 {d z b : ℕ} (res : z % 9 = 2) (small : d ≤ 2 ^ 347 * 2)
    (head : (2 ^ 347 * 2 - d) % 1152 = b) : input d 347 z % 1152 = b := by
  have f : z = 2 + 9 * (z / 9) := by omega
  have e : input d 347 z = (2 ^ 347 * 2 - d) + (2 ^ 347 * 9) * (z / 9) := by
    unfold input
    conv_lhs => rw [f, Nat.mul_add, ← Nat.mul_assoc]
    omega
  rw [e, Nat.add_mod, Nat.mul_mod, head,
    show (2 : ℕ) ^ 347 * 9 % 1152 = 0 by decide +kernel]
  have hb : b < 1152 := head ▸ Nat.mod_lt _ (by decide)
  simp [Nat.mod_eq_of_lt hb]

theorem row303_mod1152 {z : ℕ} (r : z % 9 = 2) : cyl303 z % 1152 = 91 :=
  phase347 r (by decide +kernel) (by decide +kernel)

theorem row314_mod1152 {z : ℕ} (r : z % 9 = 2) : cyl314 z % 1152 = 82 :=
  phase347 r (by decide +kernel) (by decide +kernel)

theorem row303_price {z : ℕ} (r : z % 9 = 2) : W (cyl303 z) = 81000 * cyl303 z :=
  price303 (row303_mod1152 r)

theorem row314_price {z : ℕ} (r : z % 9 = 2) : W (cyl314 z) = 243000 * cyl314 z :=
  price314 (row314_mod1152 r)

/-! ## Main 347-bit exact arm-meeting payment theorems -/

/-- Row 303 at depth 347: for every `z ≥ 1` with `z % 9 = 2`, `B = 2^347 * z - D303` satisfies
`P B ↔ P (9 * B - 1)` by exact arm-to-arm meeting at `3^160 * z - 44`. -/
theorem row303_347_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 2) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl303 z)) :
    P (cyl303 z) ↔ P (9 * cyl303 z - 1) := by
  have hD : D303 ≤ 2 ^ 347 * z :=
    (Nat.le_of_lt D303_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hW : W (cyl303 z) = 81000 * cyl303 z := row303_price r
  -- Lower arm (easy): 347 forward steps to `(0, 160, 44)`
  have hv_lo0 : (⟨347, 0, D303⟩ : Form).valid := by unfold Form.valid; simpa using D303_small
  obtain ⟨_, hlo_iter⟩ := runF_sound 347 _ _ hv_lo0 row303_easy_run
  have hlo_eval : (⟨347, 0, D303⟩ : Form).eval z = cyl303 z := by
    unfold Form.eval cyl303 input; simp
  have hlo : P (cyl303 z) ↔ P ((⟨0, 160, 44⟩ : Form).eval z) := by
    rw [← hlo_eval, ← hlo_iter z hz]
    exact label_iterate inv 347 _
  -- Upper arm (hard): 9 free-tier descents to the exact same `(0, 160, 44)`
  have hv_hi0 : (⟨347, 2, 9 * D303 + 1⟩ : Form).valid := D303_9_small
  obtain ⟨_, hhi_word⟩ := execWord_sound inv hz hW below word347 _ _ hv_hi0 row303_hard_run
  have hhi_eval : (⟨347, 2, 9 * D303 + 1⟩ : Form).eval z = 9 * cyl303 z - 1 := by
    unfold Form.eval cyl303 input; dsimp only
    have hmul : 2 ^ 347 * 3 ^ 2 * z = 9 * (2 ^ 347 * z) := by ring
    rw [hmul, Nat.mul_sub]
    generalize 2 ^ 347 * z = M at hD ⊢
    omega
  have hhi : P (9 * cyl303 z - 1) ↔ P ((⟨0, 160, 44⟩ : Form).eval z) := by
    rw [← hhi_eval]; exact hhi_word
  exact hlo.trans hhi.symm

/-- Row 314 at depth 347: for every `z ≥ 1` with `z % 9 = 2`, `B = 2^347 * z - D314` satisfies
`P B ↔ P (9 * B - 1)` by exact arm-to-arm meeting at `3^161 * z - 44`. -/
theorem row314_347_paid {z : ℕ} (hz : 1 ≤ z) (r : z % 9 = 2) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (cyl314 z)) :
    P (cyl314 z) ↔ P (9 * cyl314 z - 1) := by
  have hD : D314 ≤ 2 ^ 347 * z :=
    (Nat.le_of_lt D314_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hW : W (cyl314 z) = 243000 * cyl314 z := row314_price r
  -- Upper arm (easy): 347 forward steps to `(0, 161, 44)`
  have hv_hi0 : (⟨347, 2, 9 * D314 + 1⟩ : Form).valid := D314_9_small
  obtain ⟨_, hhi_iter⟩ := runF_sound 347 _ _ hv_hi0 row314_easy_run
  have hhi_eval : (⟨347, 2, 9 * D314 + 1⟩ : Form).eval z = 9 * cyl314 z - 1 := by
    unfold Form.eval cyl314 input; dsimp only
    have hmul : 2 ^ 347 * 3 ^ 2 * z = 9 * (2 ^ 347 * z) := by ring
    rw [hmul, Nat.mul_sub]
    generalize 2 ^ 347 * z = M at hD ⊢
    omega
  have hhi : P (9 * cyl314 z - 1) ↔ P ((⟨0, 161, 44⟩ : Form).eval z) := by
    rw [← hhi_eval, ← hhi_iter z hz]
    exact label_iterate inv 347 _
  -- Lower arm (hard): 9 free-tier descents to the exact same `(0, 161, 44)`
  have hv_lo0 : (⟨347, 0, D314⟩ : Form).valid := by unfold Form.valid; simpa using D314_small
  obtain ⟨_, hlo_word⟩ := execWord_sound inv hz hW below word347 _ _ hv_lo0 row314_hard_run
  have hlo_eval : (⟨347, 0, D314⟩ : Form).eval z = cyl314 z := by
    unfold Form.eval cyl314 input; simp
  have hlo : P (cyl314 z) ↔ P ((⟨0, 161, 44⟩ : Form).eval z) := by
    rw [← hlo_eval]; exact hlo_word
  exact hlo.trans hhi.symm

/-! ## Sub-cylinders for every depth `a ≥ 347` -/

theorem row303_ge347_paid {a z : ℕ} (ha : 347 ≤ a) (hz : 1 ≤ z)
    (r : (2 ^ (a - 347) * z) % 9 = 2) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (input D303 a z)) :
    P (input D303 a z) ↔ P (9 * input D303 a z - 1) := by
  have heq : input D303 a z = cyl303 (2 ^ (a - 347) * z) := by
    unfold cyl303; unfold input
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le ha]
  rw [heq] at below ⊢
  exact row303_347_paid (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) r inv below

theorem row314_ge347_paid {a z : ℕ} (ha : 347 ≤ a) (hz : 1 ≤ z)
    (r : (2 ^ (a - 347) * z) % 9 = 2) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (input D314 a z)) :
    P (input D314 a z) ↔ P (9 * input D314 a z - 1) := by
  have heq : input D314 a z = cyl314 (2 ^ (a - 347) * z) := by
    unfold cyl314; unfold input
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le ha]
  rw [heq] at below ⊢
  exact row314_347_paid (Nat.mul_pos (Nat.two_pow_pos _) (by omega)) r inv below

/-! ## Strictly smaller exact global criterion (`2^93`× wider than `criterion_without_440`) -/

private theorem z_mod9_of_row303 {z : ℕ} (hz : 1 ≤ z) (h91 : cyl303 z % 144 = 91) :
    z % 9 = 2 := by
  have hD : D303 ≤ 2 ^ 347 * z :=
    (Nat.le_of_lt D303_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 347 * z) % 9 = (cyl303 z + D303) % 9 := by
    unfold cyl303 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl303 z % 9 = 1 := by omega
  have h2 : D303 % 9 = 0 := by decide
  have h3 : (2 ^ 347) % 9 = 5 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

private theorem z_mod9_of_row314 {z : ℕ} (hz : 1 ≤ z) (h82 : cyl314 z % 288 = 82) :
    z % 9 = 2 := by
  have hD : D314 ≤ 2 ^ 347 * z :=
    (Nat.le_of_lt D314_small).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmod9 : (2 ^ 347 * z) % 9 = (cyl314 z + D314) % 9 := by
    unfold cyl314 input; rw [Nat.sub_add_cancel hD]
  have h1 : cyl314 z % 9 = 1 := by omega
  have h2 : D314 % 9 = 0 := by decide
  have h3 : (2 ^ 347) % 9 = 5 := by decide +kernel
  rw [Nat.mul_mod, h3, Nat.add_mod, h1, h2] at hmod9
  omega

/-- `ExactEvenGateCriterion.Remaining` with both 347-bit cylinders removed. -/
def RemainingWithout347 (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    ¬ 2 ^ 347 ∣ (91 + 144 * i + D303) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 347 ∣ (82 + 288 * h + D314) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces strictly to `RemainingWithout347`. -/
theorem criterion_without_347 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingWithout347 P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, fun i h1 h2 _ => h303 i h1 h2, fun h h1 h2 _ => h314 h h1 h2⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, fun i h1 h2 below => ?_, fun h h1 h2 below => ?_⟩
    · by_cases hdvd : 2 ^ 347 ∣ (91 + 144 * i + D303)
      · obtain ⟨z, hzEq⟩ := hdvd
        have hz : 1 ≤ z := by
          by_contra h0
          have hz0 : z = 0 := by omega
          rw [hz0, Nat.mul_zero] at hzEq
          have hposD : 0 < D303 := by decide
          omega
        have hB : 91 + 144 * i = cyl303 z := by
          unfold cyl303 input; rw [← hzEq, Nat.add_sub_cancel]
        have hr : z % 9 = 2 := z_mod9_of_row303 hz (by rw [← hB]; omega)
        rw [hB] at below ⊢
        exact row303_347_paid hz hr inv below
      · exact h303 i h1 h2 hdvd below
    · by_cases hdvd : 2 ^ 347 ∣ (82 + 288 * h + D314)
      · obtain ⟨z, hzEq⟩ := hdvd
        have hz : 1 ≤ z := by
          by_contra h0
          have hz0 : z = 0 := by omega
          rw [hz0, Nat.mul_zero] at hzEq
          have hposD : 0 < D314 := by decide
          omega
        have hB : 82 + 288 * h = cyl314 z := by
          unfold cyl314 input; rw [← hzEq, Nat.add_sub_cancel]
        have hr : z % 9 = 2 := z_mod9_of_row314 hz (by rw [← hB]; omega)
        rw [hB] at below ⊢
        exact row314_347_paid hz hr inv below
      · exact h314 h h1 h2 hdvd below

#print axioms W_le_tierFactor
#print axioms row303_mod1152
#print axioms row314_mod1152
#print axioms row303_price
#print axioms row314_price
#print axioms row303_347_paid
#print axioms row314_347_paid
#print axioms row303_ge347_paid
#print axioms row314_ge347_paid
#print axioms criterion_without_347

end CollatzConjecture.ExactGateLowCylinders347
