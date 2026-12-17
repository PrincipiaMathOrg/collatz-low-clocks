import Collatz.Community.Ledger.C2RowZeroIsolation
import Collatz.Community.Ledger.OriginalWalletGraphUnconditional
import Collatz.Community.Ledger.SRayOneGate

/-! # Self-paid row-0 upper-arm relays on the cylinder `C_2`

Part think-f53e2fbec9d7. On `C_2 = {B : B % 4096 = 1370 ∧ B % 3^46 = 4420194274843909107949}`,
we have the exact 3-adic root identity `96 * B_3 - 15 ≡ 0 (mod 3^31)`, i.e.,
`6 * B_3 - 1 ≡ -1/16 (mod 3^31)`. This explains why no `j = 1` relay of clock `i ≤ 26` meets
`C_2` (the backward branch `0010 1^30` stays at the 3-adic fixed point `-1` through depth 34),
and produces a burst of self-paid (`196609 * c ≤ B`) row-0 relays starting at clock `i = 58`
with zero extra binary constraints beyond `C_2`.

We certify 26 non-redundant ternary sub-classes of `C_2` (`e3 ≤ 8`, total exact density
`106 / 6561 ≈ 1.6156%` inside `C_2`, led by two flagship classes of density `1 / 243` each at
clocks `i = 58` and `i = 59`). For every `B ∈ S ∩ C_2` in any of these 26 classes:
* there is an explicit smaller row-0 gate `c` with `196609 * c ≤ B`, `T^[i] (4c - 1) = 6B - 1`
  (hence `T^[i + 1] (4c - 1) = 9B - 1` and `T^[i - 1] (9c - 1) = 9B - 1`),
* row-0 liveness of `c` is inherited from `B` via `C2RowZeroIsolation.S_iff_row0_of_mod`, so `S c`,
* in `OriginalWalletGraph`, `Reach B (vOne B) (vU B)` holds unconditionally via the single
  self-paid gate `1 — c == (9c - 1) — (9B - 1)` (zero steps needed on `c`'s lower arm),
* hence `Funded B B → Callback B` (Step at `B` reduces to `B`'s own lower arm alone).
-/

namespace CollatzConjecture.C2SelfPaidRelays

open TriplingOneFamilySparseRequests OriginalWalletGraph C2RowZeroIsolation

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- The 3-adic residue of `C_2` modulo `3^46`. -/
def B3 : ℕ := 4420194274843909107949

/-- Exact 3-adic root identity behind the 30-step `-1` spine on `C_2`:
`6 * B3 - 1 ≡ -1/16 (mod 3^31)`. -/
theorem c2_three_adic_spine : (96 * B3 - 15) % 3 ^ 31 = 0 := by decide

/-! ## Generic affine relay verifier and soundness -/

/-- One affine shortcut step on `b + s * q` when `2 ∣ s`. -/
def affineStep (b s : ℕ) : ℕ × ℕ :=
  if b % 2 = 0 then (b / 2, s / 2)
  else ((3 * b + 1) / 2, 3 * (s / 2))

/-- Run `k` affine shortcut steps from `(b, s)`, verifying at every step that `2 ∣ s`
and both base and stride stay `≥ (x0, s0)` (guaranteeing prefix liveness for all `q ≥ 0`). -/
def runAffine (x0 s0 : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, b, s => if x0 ≤ b ∧ s0 ≤ s then some (b, s) else none
  | k + 1, b, s =>
    if x0 ≤ b ∧ s0 ≤ s ∧ s % 2 = 0 then
      let p := affineStep b s
      runAffine x0 s0 k p.1 p.2
    else none

theorem affineStep_sound {b s q : ℕ} (hs : s % 2 = 0) :
    SRayOneGate.U (b + s * q) = (affineStep b s).1 + (affineStep b s).2 * q := by
  obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
  unfold SRayOneGate.U affineStep
  have h2 : (b + 2 * m * q) % 2 = b % 2 := by
    rw [show 2 * m * q = 2 * (m * q) by ring]
    omega
  rw [h2]
  split_ifs
  · dsimp only
    rw [show 2 * m * q = 2 * (m * q) by ring, show 2 * m / 2 = m by omega]
    omega
  · dsimp only
    rw [show 2 * m * q = 2 * (m * q) by ring, show 2 * m / 2 = m by omega]
    have h3 : 3 * (b + 2 * (m * q)) + 1 = (3 * b + 1) + 2 * (3 * (m * q)) := by ring
    rw [h3]
    have h4 : 3 * m * q = 3 * (m * q) := by ring
    omega

theorem runAffine_sound (x0 s0 : ℕ) :
    ∀ (k b s eb es : ℕ),
      runAffine x0 s0 k b s = some (eb, es) →
      ∀ q : ℕ,
        SRayOneGate.U^[k] (b + s * q) = eb + es * q ∧
        (∀ j ≤ k, x0 + s0 * q ≤ SRayOneGate.U^[j] (b + s * q))
  | 0, b, s, eb, es, h, q => by
    simp only [runAffine] at h
    split_ifs at h with hle
    injection h with h'
    have h1 : b = eb := congrArg Prod.fst h'
    have h2 : s = es := congrArg Prod.snd h'
    subst h1; subst h2
    refine ⟨rfl, fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    exact Nat.add_le_add hle.1 (Nat.mul_le_mul_right q hle.2)
  | k + 1, b, s, eb, es, h, q => by
    simp only [runAffine] at h
    split_ifs at h with hcond
    rcases hcond with ⟨hb, hs0, heven⟩
    obtain ⟨hend, hstay⟩ :=
      runAffine_sound x0 s0 k (affineStep b s).1 (affineStep b s).2 eb es h q
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, affineStep_sound heven]
      exact hend
    · intro j hj
      cases j with
      | zero => exact Nat.add_le_add hb (Nat.mul_le_mul_right q hs0)
      | succ m =>
        rw [Function.iterate_succ_apply, affineStep_sound heven]
        exact hstay m (Nat.le_of_succ_le_succ hj)

/-! ## Row-0 liveness inheritance and self-paid wallet-graph reachability -/

theorem drops_eq_false_iff (n f x : ℕ) :
    drops n f x = false ↔
      ∀ k ≤ f, ¬(0 < shortcutStep^[k] x ∧ shortcutStep^[k] x < n) := by
  induction f generalizing x with
  | zero => simp [drops]
  | succ f ih =>
    simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, ih]
    constructor
    · intro ⟨h0, htail⟩ k hk
      cases k with
      | zero => exact h0
      | succ m =>
        rw [Function.iterate_succ_apply]
        exact htail m (Nat.le_of_succ_le_succ hk)
    · intro h
      refine ⟨h 0 (Nat.zero_le _), fun m hm => ?_⟩
      have := h (m + 1) (Nat.succ_le_succ hm)
      rwa [Function.iterate_succ_apply] at this

theorem shortcutStep_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U
  split_ifs <;> omega

theorem shortcutStep_iter_pos : ∀ (k : ℕ) {x : ℕ}, 0 < x → 0 < shortcutStep^[k] x
  | 0, _, hx => hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    exact shortcutStep_iter_pos k (shortcutStep_pos hx)

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

theorem shortcutStep_four_sub_one {m : ℕ} (hm : 0 < m) :
    shortcutStep (4 * m - 1) = 6 * m - 1 := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U
  split_ifs <;> omega

theorem shortcutStep_six_sub_one {m : ℕ} (hm : 0 < m) :
    shortcutStep (6 * m - 1) = 9 * m - 1 := by
  rw [SRayOneGate.shortcutStep_eq_U]
  unfold SRayOneGate.U
  split_ifs <;> omega

/-- Row-0 liveness of `c` inherited from row-0 liveness of `B` via a `j = 1` relay. -/
theorem inherited_S_of_row0_relay {B c i : ℕ} (hi : 1 ≤ i)
    (hc144 : c % 144 = 10) (hc154 : 154 ≤ c) (hcB : c < B)
    (hBlive : liveRay Nat.size row0 B = true)
    (hmeet : shortcutStep^[i] (4 * c - 1) = 6 * B - 1)
    (hpref : ∀ k ≤ i, 4 * c - 1 ≤ shortcutStep^[k] (4 * c - 1)) :
    TriplingMersenneSupport.S c := by
  -- Extract survival of 4*B - 1 from hBlive
  have hBsurv : ∀ m ≤ Nat.size (4 * B - 1), ¬(0 < shortcutStep^[m] (4 * B - 1) ∧
      shortcutStep^[m] (4 * B - 1) < 4 * B - 1) := by
    unfold liveRay at hBlive
    split at hBlive
    · rename_i hguard
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hBlive
      have hsrc : source row0 ((B - row0.parentBase) / row0.parentStride) = 4 * B - 1 := by
        have hp := hBlive.1
        unfold parent row0 at hp
        unfold source row0
        dsimp only at hp ⊢
        omega
      rw [hsrc] at hBlive
      exact (drops_eq_false_iff _ _ _).mp hBlive.2
    · contradiction
  -- Show 4*c - 1 survives through Nat.size (4*c - 1)
  have hcsurv : drops (4 * c - 1) (Nat.size (4 * c - 1)) (4 * c - 1) = false := by
    rw [drops_eq_false_iff]
    intro k hk
    by_cases hki : k ≤ i
    · intro hlt
      exact absurd (hpref k hki) (not_le_of_gt hlt.2)
    · have hik : i ≤ k := by omega
      have hshift : shortcutStep^[k] (4 * c - 1) = shortcutStep^[k - i + 1] (4 * B - 1) := by
        calc shortcutStep^[k] (4 * c - 1)
            = shortcutStep^[(k - i) + i] (4 * c - 1) := by rw [Nat.sub_add_cancel hik]
          _ = shortcutStep^[k - i] (shortcutStep^[i] (4 * c - 1)) := by
                rw [Function.iterate_add_apply]
          _ = shortcutStep^[k - i] (6 * B - 1) := by rw [hmeet]
          _ = shortcutStep^[k - i] (shortcutStep (4 * B - 1)) := by
                rw [shortcutStep_four_sub_one (by omega)]
          _ = shortcutStep^[k - i + 1] (4 * B - 1) := by
                rw [← Function.iterate_succ_apply]
      have hkle : k - i + 1 ≤ Nat.size (4 * B - 1) :=
        le_trans (by omega) (le_trans hk (size_le_of_le (by omega)))
      have hposB : 0 < shortcutStep^[k - i + 1] (4 * B - 1) :=
        shortcutStep_iter_pos (k - i + 1) (by omega)
      have hgeB : 4 * B - 1 ≤ shortcutStep^[k - i + 1] (4 * B - 1) := by
        by_contra hlt
        exact hBsurv (k - i + 1) hkle ⟨hposB, lt_of_not_ge hlt⟩
      rw [hshift]
      omega
  -- Conclude S c via row0 ∈ paperRequests
  have hmem : row0 ∈ TriplingMersenneSupport.paperRequests := by
    change row0 ∈ row0 :: TriplingMersenneSupport.paperRequests.tail
    exact List.mem_cons_self
  let t := (c - 154) / 144
  have hpar : parent row0 t = c := by unfold parent row0 t; dsimp only; omega
  have hsrc : source row0 t = 4 * c - 1 := by unfold source row0 t; dsimp only; omega
  rw [← hpar]
  exact sparse_of_request hmem (by decide : 0 < row0.parentStride)
    (by rw [hpar]; exact hc144) (by rw [hsrc]; exact hcsurv)

/-- A single self-paid (`196609 * c ≤ B`) gate `c ∈ S` with `T^[i](4c-1) = 6B-1`
connects `1` to `9B - 1` unconditionally in `OriginalWalletGraph`, reducing
`Callback B` to `Funded B B` alone. -/
theorem reach_vOne_vU_of_self_paid {B c i : ℕ} (hi : 2 ≤ i)
    (hcpos : 0 < c) (hcS : TriplingMersenneSupport.S c) (hpaid : 196609 * c ≤ B)
    (hmeet : shortcutStep^[i] (4 * c - 1) = 6 * B - 1) :
    Reach B (vOne B) (vU B) := by
  have hcB : c < B := by omega
  have hBpos : 0 < B := by omega
  have ec : E B c := ⟨hcpos, hcS, hcB⟩
  have h9c : shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
    rw [Function.iterate_succ_apply, Function.iterate_one,
      shortcutStep_four_sub_one hcpos, shortcutStep_six_sub_one hcpos]
  have hmeet9 : Meet (9 * c - 1) (9 * B - 1) := by
    refine ⟨i - 1, 0, ?_⟩
    simp only [Function.iterate_zero, id]
    calc shortcutStep^[i - 1] (9 * c - 1)
        = shortcutStep^[i - 1] (shortcutStep^[2] (4 * c - 1)) := by rw [h9c]
      _ = shortcutStep^[(i - 1) + 2] (4 * c - 1) := by rw [← Function.iterate_add_apply]
      _ = shortcutStep^[1 + i] (4 * c - 1) := by congr 1; omega
      _ = shortcutStep (shortcutStep^[i] (4 * c - 1)) := by
            rw [Function.iterate_add_apply, Function.iterate_one]
      _ = shortcutStep (6 * B - 1) := by rw [hmeet]
      _ = 9 * B - 1 := shortcutStep_six_sub_one hBpos
  have e1 : Edge B (vOne B) (vLow B c ec) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, ⟨c, hcpos, hpaid, meet_refl c⟩⟩))
  have e2 : Edge B (vLow B c ec) (vHigh B c ec) :=
    Or.inr (Or.inl ⟨c, ec, Or.inl ⟨rfl, rfl⟩⟩)
  have e3 : Edge B (vHigh B c ec) (vU B) :=
    Or.inl hmeet9
  exact Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single e1) e2) e3

theorem callback_of_reach_vOne_vU {B : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (hU : Reach B (vOne B) (vU B)) (hfund : Funded B B) :
    Callback B := by
  rw [OriginalWalletGraphUnconditional.callback_iff_reach_unconditional pB hB]
  have e0 : Edge B (vB B) (vOne B) := Or.inr (Or.inr (Or.inr ⟨rfl, hfund⟩))
  exact Relation.ReflTransGen.head e0 hU

/-! ## Certified table of 26 non-redundant self-paid relay classes on `C_2` -/

structure RelayClass where
  i : ℕ
  e3 : ℕ
  relRes : ℕ
  B_base : ℕ
  c_base : ℕ
  c_stride : ℕ
deriving DecidableEq

def checkClass (cl : RelayClass) : Bool :=
  let B_stride := 3 ^ (46 + cl.e3)
  decide (2 ≤ cl.i) &&
  decide (cl.e3 ≤ 8) &&
  decide (cl.B_base < B_stride) &&
  decide (cl.B_base % 3 ^ 46 = B3) &&
  decide ((cl.B_base - B3) / 3 ^ 46 = cl.relRes) &&
  decide (cl.relRes < 3 ^ cl.e3) &&
  decide (cl.c_base % 144 = 10) &&
  decide (154 ≤ cl.c_base) &&
  decide (cl.c_stride % 144 = 0) &&
  decide (196609 * cl.c_base ≤ cl.B_base) &&
  decide (196609 * cl.c_stride ≤ B_stride) &&
  (runAffine (4 * cl.c_base - 1) (4 * cl.c_stride) cl.i (4 * cl.c_base - 1) (4 * cl.c_stride) ==
    some (6 * cl.B_base - 1, 6 * B_stride))

theorem relay_of_check {cl : RelayClass} (hchk : checkClass cl = true)
    {B : ℕ} (h2 : B % 4096 = 1370) (hmod : B % 3 ^ (46 + cl.e3) = cl.B_base)
    (hS : TriplingMersenneSupport.S B) :
    let q := B / 3 ^ (46 + cl.e3)
    let c := cl.c_base + cl.c_stride * q
    0 < c ∧ 196609 * c ≤ B ∧ c % 144 = 10 ∧ 154 ≤ c ∧
      shortcutStep^[cl.i] (4 * c - 1) = 6 * B - 1 ∧
      TriplingMersenneSupport.S c ∧
      Reach B (vOne B) (vU B) ∧
      (Funded B B → Callback B) := by
  simp only [checkClass, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, _⟩, hBlt⟩, hB3⟩, _⟩, _⟩, hc144⟩, hc154⟩, hcs144⟩, hpaid0⟩, hpaids⟩, haff⟩
  set B_stride := 3 ^ (46 + cl.e3)
  set q := B / B_stride
  set c := cl.c_base + cl.c_stride * q
  have hBeq : B = cl.B_base + B_stride * q := by
    have := Nat.mod_add_div B B_stride
    rw [hmod] at this
    exact this.symm
  have hB3_B : B % 3 ^ 46 = B3 := by
    have hdvd : 3 ^ 46 ∣ B_stride := Nat.pow_dvd_pow 3 (Nat.le_add_right 46 cl.e3)
    obtain ⟨m, hm⟩ := hdvd
    rw [hBeq, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left, hB3]
  have hBlive : liveRay Nat.size row0 B = true :=
    (S_iff_row0_of_mod B h2 hB3_B).mp hS
  have hcpos : 0 < c := by omega
  have hpaid : 196609 * c ≤ B := by
    rw [hBeq]
    have h1 : 196609 * (cl.c_base + cl.c_stride * q) =
        196609 * cl.c_base + (196609 * cl.c_stride) * q := by ring
    rw [h1]
    exact Nat.add_le_add hpaid0 (Nat.mul_le_mul_right q hpaids)
  have hcB : c < B := by omega
  have hBpos : 0 < B := by omega
  have hc144' : c % 144 = 10 := by
    obtain ⟨m, hm⟩ : ∃ m, cl.c_stride = 144 * m := ⟨cl.c_stride / 144, by omega⟩
    change (cl.c_base + cl.c_stride * q) % 144 = 10
    rw [hm, Nat.mul_assoc, Nat.add_mul_mod_self_left, hc144]
  have hc154' : 154 ≤ c := by omega
  obtain ⟨hend, hstay⟩ := runAffine_sound (4 * cl.c_base - 1) (4 * cl.c_stride)
    cl.i (4 * cl.c_base - 1) (4 * cl.c_stride) (6 * cl.B_base - 1) (6 * B_stride) haff q
  have hx : 4 * c - 1 = (4 * cl.c_base - 1) + (4 * cl.c_stride) * q := by
    change 4 * (cl.c_base + cl.c_stride * q) - 1 = (4 * cl.c_base - 1) + (4 * cl.c_stride) * q
    have h1 : 4 * (cl.c_base + cl.c_stride * q) = 4 * cl.c_base + (4 * cl.c_stride) * q := by ring
    rw [h1]
    omega
  have hy : 6 * B - 1 = (6 * cl.B_base - 1) + (6 * B_stride) * q := by
    have hBbasePos : 0 < cl.B_base := by omega
    have h1 : 6 * (cl.B_base + B_stride * q) = 6 * cl.B_base + (6 * B_stride) * q := by ring
    rw [hBeq, h1]
    omega
  have hmeet : shortcutStep^[cl.i] (4 * c - 1) = 6 * B - 1 := by
    rw [SRayOneGate.shortcutStep_eq_U_fun, hx, hend, ← hy]
  have hpref : ∀ k ≤ cl.i, 4 * c - 1 ≤ shortcutStep^[k] (4 * c - 1) := by
    intro k hk
    rw [SRayOneGate.shortcutStep_eq_U_fun, hx]
    exact hstay k hk
  have hcS : TriplingMersenneSupport.S c :=
    inherited_S_of_row0_relay (by omega) hc144' hc154' hcB hBlive hmeet hpref
  have hReach : Reach B (vOne B) (vU B) :=
    reach_vOne_vU_of_self_paid hi hcpos hcS hpaid hmeet
  exact ⟨hcpos, hpaid, hc144', hc154', hmeet, hcS, hReach,
    callback_of_reach_vOne_vU hBpos hS hReach⟩

/-- The 26 non-redundant self-paid relay classes inside `C_2` (`e3 ≤ 8`). -/
def classes : List RelayClass := [
  -- #1: i=58, o=50, density 1/3^5 inside C_2, relRes=74 mod 243
  ⟨58, 5, 74, 660277615129128990206695, 397644376992416218, 1297036692682702848⟩,
  -- #2: i=59, o=50, density 1/3^5 inside C_2, relRes=219 mod 243
  ⟨59, 5, 219, 1945403642478741649116400, 2343192625910691802, 2594073385365405696⟩,
  -- #3: i=59, o=51, density 1/3^6 inside C_2, relRes=172 mod 729
  ⟨59, 6, 172, 1528845550855074097607737, 613819422474792922, 2594073385365405696⟩,
  -- #4: i=60, o=51, density 1/3^6 inside C_2, relRes=25 mod 729
  ⟨60, 6, 25, 225993647266156436506174, 181469331510039514, 5188146770730811392⟩,
  -- #5: i=60, o=52, density 1/3^7 inside C_2, relRes=319 mod 2187
  ⟨60, 7, 319, 2831697454443991758709300, 757936119463044058, 5188146770730811392⟩,
  -- #6: i=61, o=52, density 1/3^7 inside C_2, relRes=1415 mod 2187
  ⟨61, 7, 1415, 12545477633583132959847484, 6715880342008821802, 10376293541461622784⟩,
  -- #7: i=61, o=52, density 1/3^7 inside C_2, relRes=1192 mod 2187
  ⟨61, 7, 1192, 10569042432900625215455317, 5657849496217353178, 10376293541461622784⟩,
  -- #8: i=62, o=52, density 1/3^7 inside C_2, relRes=1740 mod 2187
  ⟨62, 7, 1740, 15425932522470195816024409, 16515707095517440042, 20752587082923245568⟩,
  -- #9: i=62, o=52, density 1/3^7 inside C_2, relRes=758 mod 2187
  ⟨62, 7, 758, 6722527288971439739822131, 7197444399847285882, 20752587082923245568⟩,
  -- #10: i=63, o=52, density 1/3^7 inside C_2, relRes=318 mod 2187
  ⟨63, 7, 318, 2822834516324339257613371, 6044510823941276794, 41505174165846491136⟩,
  -- #11: i=61, o=53, density 1/3^8 inside C_2, relRes=6007 mod 6561
  ⟨61, 8, 6007, 53244089479027417992353452, 9500925202006563802, 10376293541461622784⟩,
  -- #12: i=62, o=53, density 1/3^8 inside C_2, relRes=2072 mod 6561
  ⟨62, 8, 2072, 18368427978194826179872837, 6555358989396000442, 20752587082923245568⟩,
  -- #13: i=62, o=53, density 1/3^8 inside C_2, relRes=1090 mod 6561
  ⟨62, 8, 1090, 9665022744696070103670559, 3449271424172615722, 20752587082923245568⟩,
  -- #14: i=62, o=53, density 1/3^8 inside C_2, relRes=4036 mod 6561
  ⟨62, 8, 4036, 35775238445192338332277393, 12767534119842769882, 20752587082923245568⟩,
  -- #15: i=63, o=53, density 1/3^8 inside C_2, relRes=3385 mod 6561
  ⟨63, 8, 3385, 30005465729298560118827614, 21416813647098119290, 41505174165846491136⟩,
  -- #16: i=63, o=53, density 1/3^8 inside C_2, relRes=2894 mod 6561
  ⟨63, 8, 2894, 25653763112549182080726475, 18310726081874734570, 41505174165846491136⟩,
  -- #17: i=63, o=53, density 1/3^8 inside C_2, relRes=5349 mod 6561
  ⟨63, 8, 5349, 47412276196296072271232170, 33841163907991658170, 41505174165846491136⟩,
  -- #18: i=63, o=53, density 1/3^8 inside C_2, relRes=4858 mod 6561
  ⟨63, 8, 4858, 43060573579546694233131031, 30735076342768273450, 41505174165846491136⟩,
  -- #19: i=63, o=53, density 1/3^8 inside C_2, relRes=4367 mod 6561
  ⟨63, 8, 4367, 38708870962797316195029892, 27628988777544888730, 41505174165846491136⟩,
  -- #20: i=64, o=53, density 1/3^8 inside C_2, relRes=2725 mod 6561
  ⟨64, 8, 2725, 24155926570327909395514474, 34483249318442943610, 83010348331692982272⟩,
  -- #21: i=64, o=53, density 1/3^8 inside C_2, relRes=5760 mod 6561
  ⟨64, 8, 5760, 51054943763473250221658989, 72882335919066050026, 83010348331692982272⟩,
  -- #22: i=64, o=53, density 1/3^8 inside C_2, relRes=1743 mod 6561
  ⟨64, 8, 1743, 15452521336829153319312196, 22058899057549404730, 83010348331692982272⟩,
  -- #23: i=64, o=53, density 1/3^8 inside C_2, relRes=4778 mod 6561
  ⟨64, 8, 4778, 42351538529974494145456711, 60457985658172511146, 83010348331692982272⟩,
  -- #24: i=64, o=53, density 1/3^8 inside C_2, relRes=3216 mod 6561
  ⟨64, 8, 3216, 28507629187077287433615613, 40695424448889713050, 83010348331692982272⟩,
  -- #25: i=65, o=53, density 1/3^8 inside C_2, relRes=1904 mod 6561
  ⟨65, 8, 1904, 16879454374093205995756765, 48191770400239053370, 166020696663385964544⟩,
  -- #26: i=65, o=53, density 1/3^8 inside C_2, relRes=141 mod 6561
  ⟨65, 8, 141, 1254094469145846563633938, 3580508669169177514, 166020696663385964544⟩
]

/-- Every one of the 26 classes passes the exact affine, row-0, self-paid, and `C_2` check. -/
theorem all_classes_valid : classes.all checkClass = true := by decide +kernel

/-- Exact ternary sub-class membership inside `C_2` modulo `3^8 = 6561`. -/
def covered (r : ℕ) : Bool :=
  classes.any (fun cl => r % 3 ^ cl.e3 == cl.relRes)

/-- Exact density inside `C_2`: 106 of 6561 ternary classes (`106/6561 ≈ 1.6156%`). -/
theorem covered_count : ((List.range 6561).filter covered).length = 106 := by decide +kernel

/-- Auxiliary: if `B % 3^46 = B3` and `((B - B3) / 3^46) % 3^e3 = relRes`,
then `B % 3^(46 + e3) = B_base`. -/
theorem mod_of_relRes {cl : RelayClass} (hchk : checkClass cl = true)
    {B : ℕ} (h3 : B % 3 ^ 46 = B3)
    (hrel : ((B - B3) / 3 ^ 46) % 3 ^ cl.e3 = cl.relRes) :
    B % 3 ^ (46 + cl.e3) = cl.B_base := by
  simp only [checkClass, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hBlt⟩, hB3⟩, hrelBase⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hBge : B3 ≤ B := by
    have := Nat.mod_le B (3 ^ 46)
    omega
  have hBdiv : B = B3 + 3 ^ 46 * ((B - B3) / 3 ^ 46) := by
    have h1 : (B - B3) % 3 ^ 46 = 0 := by omega
    have h2 := Nat.div_add_mod (B - B3) (3 ^ 46)
    omega
  have hBaseEq : cl.B_base = B3 + 3 ^ 46 * cl.relRes := by
    have hBbaseGe : B3 ≤ cl.B_base := by
      have := Nat.mod_le cl.B_base (3 ^ 46)
      omega
    have h1 : (cl.B_base - B3) % 3 ^ 46 = 0 := by omega
    have h2 := Nat.div_add_mod (cl.B_base - B3) (3 ^ 46)
    rw [hrelBase] at h2
    omega
  have hpow : 3 ^ (46 + cl.e3) = 3 ^ 46 * 3 ^ cl.e3 := Nat.pow_add 3 46 cl.e3
  set t := (B - B3) / 3 ^ 46
  have ht : t = cl.relRes + 3 ^ cl.e3 * (t / 3 ^ cl.e3) := by
    have := Nat.mod_add_div t (3 ^ cl.e3)
    rw [hrel] at this
    exact this.symm
  have hBexp : B = cl.B_base + 3 ^ (46 + cl.e3) * (t / 3 ^ cl.e3) := by
    calc B = B3 + 3 ^ 46 * t := hBdiv
      _ = B3 + 3 ^ 46 * (cl.relRes + 3 ^ cl.e3 * (t / 3 ^ cl.e3)) :=
            congrArg (fun x => B3 + 3 ^ 46 * x) ht
      _ = (B3 + 3 ^ 46 * cl.relRes) + (3 ^ 46 * 3 ^ cl.e3) * (t / 3 ^ cl.e3) := by ring
      _ = cl.B_base + 3 ^ (46 + cl.e3) * (t / 3 ^ cl.e3) := by rw [← hBaseEq, ← hpow]
  rw [hBexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hBlt]

/-- **Main union theorem on `C_2` (`106 / 6561 ≈ 1.6156%` of `C_2`)**:
For every `B ∈ S ∩ C_2` in the 106-of-6561 ternary union, the upper arm `9B - 1`
is unconditionally connected to `1` in `OriginalWalletGraph` via a self-paid earlier
row-0 gate `c` (`196609 * c ≤ B`), and `Callback B` reduces to `Funded B B` alone. -/
theorem c2_self_paid_union {B : ℕ} (h2 : B % 4096 = 1370) (h3 : B % 3 ^ 46 = B3)
    (hcov : covered (((B - B3) / 3 ^ 46) % 6561) = true)
    (hS : TriplingMersenneSupport.S B) :
    (∃ c i, 2 ≤ i ∧ 0 < c ∧ 196609 * c ≤ B ∧ c % 144 = 10 ∧
        shortcutStep^[i] (4 * c - 1) = 6 * B - 1 ∧ TriplingMersenneSupport.S c) ∧
      Reach B (vOne B) (vU B) ∧
      (Funded B B → Callback B) := by
  obtain ⟨cl, hmem, hhit⟩ := List.any_eq_true.mp hcov
  have hchk : checkClass cl = true := List.all_eq_true.mp all_classes_valid cl hmem
  have he3 : cl.e3 ≤ 8 := by
    simp only [checkClass, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1.2
  have hi2 : 2 ≤ cl.i := by
    simp only [checkClass, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1.1.1.1.1.1.1.1.1.1.1
  have hrel : ((B - B3) / 3 ^ 46) % 3 ^ cl.e3 = cl.relRes := by
    have hhit' : (((B - B3) / 3 ^ 46) % 6561) % 3 ^ cl.e3 = cl.relRes := beq_iff_eq.mp hhit
    have hdvd : 3 ^ cl.e3 ∣ 6561 := by
      have : 6561 = 3 ^ 8 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 3 he3
    rwa [Nat.mod_mod_of_dvd _ hdvd] at hhit'
  have hmod : B % 3 ^ (46 + cl.e3) = cl.B_base := mod_of_relRes hchk h3 hrel
  have hres := relay_of_check hchk h2 hmod hS
  exact ⟨⟨cl.c_base + cl.c_stride * (B / 3 ^ (46 + cl.e3)), cl.i, hi2,
    hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩,
    hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

/-- Flagship class 1 (`i = 58`, density `1 / 243` inside `C_2`):
`B = 660277615129128990206695 + 3^51 * q`, `c = 397644376992416218 + 9 * 2^57 * q`. -/
theorem flagship_class_74 {B : ℕ} (h2 : B % 4096 = 1370)
    (hmod : B % 3 ^ 51 = 660277615129128990206695)
    (hS : TriplingMersenneSupport.S B) :
    let q := B / 3 ^ 51
    let c := 397644376992416218 + 1297036692682702848 * q
    0 < c ∧ 196609 * c ≤ B ∧ c % 144 = 10 ∧ 154 ≤ c ∧
      shortcutStep^[58] (4 * c - 1) = 6 * B - 1 ∧
      TriplingMersenneSupport.S c ∧
      Reach B (vOne B) (vU B) ∧
      (Funded B B → Callback B) := by
  have hchk : checkClass ⟨58, 5, 74, 660277615129128990206695,
      397644376992416218, 1297036692682702848⟩ = true := by decide +kernel
  exact relay_of_check hchk h2 hmod hS

/-- Flagship class 2 (`i = 59`, density `1 / 243` inside `C_2`):
`B = 1945403642478741649116400 + 3^51 * q`, `c = 2343192625910691802 + 9 * 2^58 * q`. -/
theorem flagship_class_219 {B : ℕ} (h2 : B % 4096 = 1370)
    (hmod : B % 3 ^ 51 = 1945403642478741649116400)
    (hS : TriplingMersenneSupport.S B) :
    let q := B / 3 ^ 51
    let c := 2343192625910691802 + 2594073385365405696 * q
    0 < c ∧ 196609 * c ≤ B ∧ c % 144 = 10 ∧ 154 ≤ c ∧
      shortcutStep^[59] (4 * c - 1) = 6 * B - 1 ∧
      TriplingMersenneSupport.S c ∧
      Reach B (vOne B) (vU B) ∧
      (Funded B B → Callback B) := by
  have hchk : checkClass ⟨59, 5, 219, 1945403642478741649116400,
      2343192625910691802, 2594073385365405696⟩ = true := by decide +kernel
  exact relay_of_check hchk h2 hmod hS

#print axioms c2_three_adic_spine
#print axioms all_classes_valid
#print axioms covered_count
#print axioms c2_self_paid_union
#print axioms flagship_class_74
#print axioms flagship_class_219

end CollatzConjecture.C2SelfPaidRelays
