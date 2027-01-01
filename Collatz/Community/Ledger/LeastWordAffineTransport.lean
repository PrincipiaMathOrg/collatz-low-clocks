import Collatz.Community.Ledger.WalletPairClockOrder

/-!
# Quantitative Least-Word Transport for Positive Affine Simultaneous Purchases

Instantiates `WalletPairShortest.upper` and `WalletPairDistance.bounds` (`n-9addd2af62`,
`Collatz/Community/Ledger/WalletPairClockOrder.lean`) with the physical affine word transport
(`PairedWalk`, `WalletPairedWords`, `WalletPairedAll`, `WalletParentLiteral`):

1. `reach_to_win`: converts any abstract `WalletMergerEnvelopes.Reach d s` witness into an
   explicit physical binary cylinder `r < 2 ^ d` with `PairedWalk.Win p q d r`.
2. `pair_bound_48E`: for two positive affine forms with pure-three odd slopes and all bases
   and slopes `< 2 ^ E` (`1 ≤ E`), proves normalized `k ≤ E`, `|c| + 3 ^ k < 2 ^ (2 * E + 2)`,
   `WalletPairDistance.distance k c ≤ d ≤ 48 * E`, and a physical all-lift cylinder `r < 2 ^ d`.
3. `tailArm_bounds`: after `d` low bits (`r < 2 ^ d`), the transported `tailArm` preserves
   pure-three slopes and keeps both intercept and slope strictly below `2 ^ (E + 2 * d)`.
4. `three_forms_4704E`: merges three positive affine forms with pure-three odd slopes and data
   `< 2 ^ E` (`1 ≤ E`) on a single nonempty binary cylinder `r + 2 ^ d * n` in `d ≤ 4704 * E`
   low bits.
5. Executable applications:
   - `small_three_form_exec`: kernel-checked (`decide +kernel`) 3-form cylinder `(d = 10, r = 157)`
     for `1 + t`, `2 + 3*t`, `5 + 9*t` (`E = 4`, `10 ≤ 4704 * 4`).
   - `original_row_genuine_fee_cylinder`: original-row (`82 mod 288`) application on
     `WalletParentLiteral.O` with genuine fee `Row314CommonRank.Paid id (WalletParentLiteral.h u)`
     and preserved nonempty binary cylinder `r + 2 ^ d * m` (`d ≤ 522144 = 4704 * 111`).

Standard axioms only, no `sorry`, no `native_decide`. This does not prove Collatz and
discharges neither `noDivergentOrbit` nor `noNontrivialCycle`.
-/

namespace CollatzConjecture.LeastWordAffineTransport

open WalletPairedWords (Arm val)
open WalletPairedAll (tailArm eval_prefix)
open WalletMergerEnvelopes (Reach)
open PairedWalk (State lo hi Holds Win)

local notation "T" => shortcutStep

set_option maxHeartbeats 800000

/-- Every abstract `Reach d s` witness realizes a physical all-lift binary cylinder `r < 2 ^ d`. -/
theorem reach_to_win {d : ℕ} {s : State} {p q : Arm}
    (hit : Reach d s) (rel : Holds s p q) :
    ∃ r < 2 ^ d, Win p q d r := by
  induction d generalizing s p q with
  | zero =>
    change s = (0, 0) at hit
    refine ⟨0, by decide, ?_⟩
    intro n
    simpa [Win] using (PairedWalk.same_iff rel).mpr hit n
  | succ d ih =>
    rcases hit with hlo | hhi
    · obtain ⟨i, hi, hp⟩ := WalletPairedWords.choose p 0 (by decide)
      obtain ⟨r, hr, win⟩ := ih hlo (PairedWalk.move_lo rel hp)
      refine ⟨i + 2 * r, by rw [pow_succ]; omega, (PairedWalk.next_win p q d i r).mpr win⟩
    · obtain ⟨j, hj, hp⟩ := WalletPairedWords.choose p 1 (by decide)
      rcases PairedWalk.move_hi rel hp with hrel | hrel
      · obtain ⟨r, hr, win⟩ := ih hhi hrel
        refine ⟨j + 2 * r, by rw [pow_succ]; omega, (PairedWalk.next_win p q d j r).mpr win⟩
      · obtain ⟨r, hr, win⟩ := ih hhi hrel
        refine ⟨j + 2 * r, by rw [pow_succ]; omega,
          (PairedWalk.next_win p q d j r).mpr (fun n => (win n).symm)⟩

/-- Ordered pair bound: when `p.slope = 3 ^ a`, `q.slope = 3 ^ b`, `a ≤ b`, and all bases and
    slopes lie below `2 ^ E` (`1 ≤ E`), normalized `k = b - a ≤ E`, `|c| + 3 ^ k < 2 ^ (2 * E + 2)`,
    `WalletPairDistance.distance k c ≤ d ≤ 48 * E`, and `Win p q d r` holds on `r < 2 ^ d`. -/
theorem pair_ordered_48E {p q : Arm} {a b E : ℕ} (hE : 1 ≤ E) (hab : a ≤ b)
    (hpS : p.slope = 3 ^ a) (hqS : q.slope = 3 ^ b)
    (hpB : p.base < 2 ^ E) (hqB : q.base < 2 ^ E)
    (hqSl : q.slope < 2 ^ E) :
    let k := b - a
    let c : ℤ := (q.base : ℤ) - (3 : ℤ) ^ k * (p.base : ℤ)
    k ≤ E ∧ c.natAbs + 3 ^ k < 2 ^ (2 * E + 2) ∧
      ∃ d ≤ 48 * E, WalletPairDistance.distance k c ≤ d ∧
        k ≤ WalletPairDistance.distance k c ∧
        c.natAbs + 1 ≤ 3 ^ WalletPairDistance.distance k c ∧
        ∃ r < 2 ^ d, Win p q d r := by
  intro k c
  have h3k_le : 3 ^ k ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  have h3k_lt : 3 ^ k < 2 ^ E := lt_of_le_of_lt h3k_le (hqS ▸ hqSl)
  have hk_lt : k < E := by
    have h2k : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2k h3k_lt)
  have hk_le : k ≤ E := hk_lt.le
  have h2E_le : 2 ^ E ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprod_lt : 3 ^ k * p.base < 2 ^ (2 * E) := by
    have h1 : 3 ^ k * p.base < 2 ^ E * 2 ^ E := by
      rcases Nat.eq_zero_or_pos p.base with h0 | hp0
      · rw [h0, Nat.mul_zero]; positivity
      · exact mul_lt_mul'' h3k_lt hpB (Nat.zero_le _) (Nat.zero_le _)
    rwa [← pow_add, show E + E = 2 * E by omega] at h1
  have hc_lt : c.natAbs < 2 ^ (2 * E) := by
    have hq_lt : q.base < 2 ^ (2 * E) := lt_of_lt_of_le hqB h2E_le
    have hcast : ((3 ^ k * p.base : ℕ) : ℤ) = (3 : ℤ) ^ k * (p.base : ℤ) := by push_cast; rfl
    have habs : c.natAbs ≤ max q.base (3 ^ k * p.base) := by
      dsimp [c]
      rw [← hcast]
      omega
    exact lt_of_le_of_lt habs (max_lt hq_lt hprod_lt)
  have hwidth : c.natAbs + 3 ^ k < 2 ^ (2 * E + 2) := by
    have hpow : 2 ^ (2 * E + 2) = 4 * 2 ^ (2 * E) := by
      rw [pow_add]; norm_num; ring
    omega
  obtain ⟨d, hd, hit⟩ := WalletPairShortest.upper hwidth
  have hd48 : d ≤ 48 * E := by omega
  have hmin : WalletPairDistance.distance k c ≤ d := WalletPairDistance.minimal hit
  have hbounds := WalletPairDistance.bounds k c
  have hscale : q.slope = 3 ^ k * p.slope := by
    rw [hqS, hpS, ← pow_add, show k + a = b by omega]
  have hrel : Holds (k, c) p q := by
    intro n
    change (q.base + q.slope * n : ℕ) = (3 : ℤ) ^ k * (p.base + p.slope * n : ℕ) + c
    dsimp [c]
    rw [show (q.slope : ℤ) = (3 : ℤ) ^ k * (p.slope : ℤ) by exact_mod_cast hscale]
    ring
  obtain ⟨r, hr, win⟩ := reach_to_win hit hrel
  exact ⟨hk_le, hwidth, d, hd48, hmin, hbounds.1, hbounds.2.1, r, hr, win⟩

/-- Unordered pair bound: any two pure-three-slope positive affine forms below `2 ^ E` (`1 ≤ E`)
    synchronize identically on a binary cylinder `r < 2 ^ d` with `d ≤ 48 * E`. -/
theorem pair_bound_48E {p q : Arm} {a b E : ℕ} (hE : 1 ≤ E)
    (hpS : p.slope = 3 ^ a) (hqS : q.slope = 3 ^ b)
    (hpB : p.base < 2 ^ E) (hqB : q.base < 2 ^ E)
    (hpSl : p.slope < 2 ^ E) (hqSl : q.slope < 2 ^ E) :
    ∃ d ≤ 48 * E, ∃ r < 2 ^ d, Win p q d r := by
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨_, _, d, hd, _, _, _, r, hr, win⟩ :=
      pair_ordered_48E hE hab hpS hqS hpB hqB hqSl
    exact ⟨d, hd, r, hr, win⟩
  · obtain ⟨_, _, d, hd, _, _, _, r, hr, win⟩ :=
      pair_ordered_48E hE hba hqS hpS hqB hpB hpSl
    exact ⟨d, hd, r, hr, fun n => (win n).symm⟩

/-- Single shortcut step grows by at most factor `2`. -/
theorem shortcutStep_le_two_mul (x : ℕ) : T x ≤ 2 * x := by
  by_cases h : x % 2 = 0
  · have he := WalletPairedWords.even_step h
    have hz : (T x : ℤ) ≤ 2 * (x : ℤ) := by omega
    exact_mod_cast hz
  · have ho := WalletPairedWords.odd_step (by omega : x % 2 = 1)
    have hz : (T x : ℤ) ≤ 2 * (x : ℤ) := by omega
    exact_mod_cast hz

/-- `d` shortcut steps grow by at most `2 ^ d`. -/
theorem shortcutIterate_le_pow_mul (d x : ℕ) : T^[d] x ≤ 2 ^ d * x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    calc T^[d] (T x) ≤ 2 ^ d * T x := ih (T x)
      _ ≤ 2 ^ d * (2 * x) := Nat.mul_le_mul_left _ (shortcutStep_le_two_mul x)
      _ = 2 ^ d * 2 * x := by ring

/-- `d` shortcut steps multiply slope by at most `3 ^ d`. -/
theorem shortcutSlope_le_three_pow (d x : ℕ) : shortcutSlope d x ≤ 3 ^ d := by
  induction d generalizing x with
  | zero => simp [shortcutSlope]
  | succ d ih =>
    rw [show d + 1 = 1 + d by omega, WalletProfileSlopes.product, pow_add, pow_one]
    have h1 : shortcutSlope 1 x ≤ 3 := by
      simp only [shortcutSlope, Function.iterate_zero, id_eq, Nat.mul_one]
      split_ifs <;> decide
    exact Nat.mul_le_mul h1 (ih (T x))

/-- After fixing `d` low bits (`r < 2 ^ d`), the transported `tailArm` retains a pure-three
    slope and keeps both its physical intercept and slope strictly below `2 ^ (E + 2 * d)`. -/
theorem tailArm_bounds {p : Arm} {a E d r : ℕ}
    (hpS : p.slope = 3 ^ a) (hpB : p.base < 2 ^ E) (hpSl : p.slope < 2 ^ E) (hr : r < 2 ^ d) :
    let p' := tailArm p d r 1 (by decide)
    p'.slope = 3 ^ (shortcutOddCount d (val p r) + a) ∧
      p'.base < 2 ^ (E + 2 * d) ∧ p'.slope < 2 ^ (E + 2 * d) := by
  intro p'
  have hslope_eq : p'.slope = 3 ^ (shortcutOddCount d (val p r) + a) := by
    change shortcutSlope d (val p r) * p.slope * 1 = _
    rw [shortcutSlope_eq_three_pow, hpS, Nat.mul_one, ← pow_add]
  have h3d : 3 ^ d ≤ 2 ^ (2 * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) d
  have hslope_lt : p'.slope < 2 ^ (E + 2 * d) := by
    change shortcutSlope d (val p r) * p.slope * 1 < _
    rw [Nat.mul_one, pow_add, mul_comm (2 ^ E)]
    have hle : shortcutSlope d (val p r) ≤ 2 ^ (2 * d) :=
      (shortcutSlope_le_three_pow d (val p r)).trans h3d
    have hpos : 0 < 2 ^ (2 * d) := by positivity
    calc shortcutSlope d (val p r) * p.slope
        ≤ 2 ^ (2 * d) * p.slope := Nat.mul_le_mul_right _ hle
      _ < 2 ^ (2 * d) * 2 ^ E := Nat.mul_lt_mul_of_pos_left hpSl hpos
  have hval_lt : val p r < 2 ^ (E + d) := by
    unfold val
    have hmul : p.slope * r ≤ (2 ^ E - 1) * (2 ^ d - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hexpand : (2 ^ E - 1) + (2 ^ E - 1) * (2 ^ d - 1) = (2 ^ E - 1) * 2 ^ d := by
      have hsub : 1 + (2 ^ d - 1) = 2 ^ d := by omega
      calc (2 ^ E - 1) + (2 ^ E - 1) * (2 ^ d - 1)
          = (2 ^ E - 1) * (1 + (2 ^ d - 1)) := by ring
        _ = (2 ^ E - 1) * 2 ^ d := by rw [hsub]
    have hlt2 : (2 ^ E - 1) * 2 ^ d < 2 ^ E * 2 ^ d :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    rw [pow_add]
    omega
  have hbase_lt : p'.base < 2 ^ (E + 2 * d) := by
    change T^[d] (val p r) < 2 ^ (E + 2 * d)
    calc T^[d] (val p r)
        ≤ 2 ^ d * val p r := shortcutIterate_le_pow_mul d (val p r)
      _ < 2 ^ d * 2 ^ (E + d) := Nat.mul_lt_mul_of_pos_left hval_lt (by positivity)
      _ = 2 ^ (E + 2 * d) := by rw [← pow_add]; congr 1; omega
  exact ⟨hslope_eq, hbase_lt, hslope_lt⟩

/-- **Main Three-Form Transport Theorem (`≤ 4704 * E` low bits):**
    Any three positive affine forms `p, q, w` with pure-three odd slopes and all intercepts
    and slopes `< 2 ^ E` (`1 ≤ E`) admit a single nonempty binary cylinder `r + 2 ^ d * n`
    (`r < 2 ^ d`, `d ≤ 4704 * E`) on which all three forms agree identically at clock `d`
    for every lift `n : ℕ`. -/
theorem three_forms_4704E {p q w : Arm} {a b c E : ℕ} (hE : 1 ≤ E)
    (hpS : p.slope = 3 ^ a) (hqS : q.slope = 3 ^ b) (hwS : w.slope = 3 ^ c)
    (hpB : p.base < 2 ^ E) (hqB : q.base < 2 ^ E) (hwB : w.base < 2 ^ E)
    (hpSl : p.slope < 2 ^ E) (hqSl : q.slope < 2 ^ E) (hwSl : w.slope < 2 ^ E) :
    ∃ d ≤ 4704 * E, ∃ r < 2 ^ d, ∀ n : ℕ,
      T^[d] (val p (r + 2 ^ d * n)) = T^[d] (val q (r + 2 ^ d * n)) ∧
      T^[d] (val p (r + 2 ^ d * n)) = T^[d] (val w (r + 2 ^ d * n)) := by
  obtain ⟨d1, hd1, r1, hr1, win1⟩ := pair_bound_48E hE hpS hqS hpB hqB hpSl hqSl
  let E2 := E + 2 * d1
  have hE2_pos : 1 ≤ E2 := by dsimp [E2]; omega
  let p1 := tailArm p d1 r1 1 (by decide)
  let w1 := tailArm w d1 r1 1 (by decide)
  obtain ⟨hp1S, hp1B, hp1Sl⟩ := tailArm_bounds hpS hpB hpSl hr1
  obtain ⟨hw1S, hw1B, hw1Sl⟩ := tailArm_bounds hwS hwB hwSl hr1
  obtain ⟨d2, hd2, r2, hr2, win2⟩ :=
    pair_bound_48E hE2_pos hp1S hw1S hp1B hw1B hp1Sl hw1Sl
  refine ⟨d1 + d2, ?_, r1 + 2 ^ d1 * r2, ?_, ?_⟩
  · have hE2_le : E2 ≤ 97 * E := by dsimp [E2]; omega
    have hd2_le : d2 ≤ 4656 * E := by
      calc d2 ≤ 48 * E2 := hd2
        _ ≤ 48 * (97 * E) := Nat.mul_le_mul_left 48 hE2_le
        _ = 4656 * E := by ring
    omega
  · rw [pow_add]
    have hmul : 2 ^ d1 * (r2 + 1) ≤ 2 ^ d1 * 2 ^ d2 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · intro n
    have harg : r1 + 2 ^ d1 * r2 + 2 ^ (d1 + d2) * n = r1 + 2 ^ d1 * (r2 + 2 ^ d2 * n) := by
      rw [pow_add]; ring
    have harg1 : r1 + 2 ^ d1 * 1 * (r2 + 2 ^ d2 * n) = r1 + 2 ^ d1 * (r2 + 2 ^ d2 * n) := by ring
    rw [harg, show d1 + d2 = d2 + d1 by omega]
    constructor
    · rw [Function.iterate_add_apply, Function.iterate_add_apply]
      exact congrArg (T^[d2]) (win1 (r2 + 2 ^ d2 * n))
    · have h2 := win2 n
      rw [eval_prefix, eval_prefix, harg1] at h2
      rw [Function.iterate_add_apply, Function.iterate_add_apply]
      exact h2

/-! ### Executable small three-form witness (`decide +kernel`) -/

def smallP : Arm := ⟨1, 1, by decide⟩
def smallQ : Arm := ⟨2, 3, by decide⟩
def smallW : Arm := ⟨5, 9, by decide⟩

/-- Executable kernel-checked 3-form synchronization on the nonempty binary cylinder
    `157 + 2 ^ 10 * n` (`10 ≤ 4704 * 4`). -/
theorem small_three_form_exec :
    10 ≤ 4704 * 4 ∧ 157 < 2 ^ 10 ∧
      ∀ n : ℕ,
        T^[10] (val smallP (157 + 2 ^ 10 * n)) = T^[10] (val smallQ (157 + 2 ^ 10 * n)) ∧
        T^[10] (val smallP (157 + 2 ^ 10 * n)) = T^[10] (val smallW (157 + 2 ^ 10 * n)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n
  have hP : val smallP (157 + 2 ^ 10 * n) = 158 + 2 ^ 10 * (1 * n) := by
    dsimp [val, smallP]; ring
  have hQ : val smallQ (157 + 2 ^ 10 * n) = 473 + 2 ^ 10 * (3 * n) := by
    dsimp [val, smallQ]; ring
  have hW : val smallW (157 + 2 ^ 10 * n) = 1418 + 2 ^ 10 * (9 * n) := by
    dsimp [val, smallW]; ring
  rw [hP, hQ, hW, shortcutIterate_add_pow, shortcutIterate_add_pow, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow, shortcutSlope_eq_three_pow]
  have eP : T^[10] 158 = 38 := by decide +kernel
  have eQ : T^[10] 473 = 38 := by decide +kernel
  have eW : T^[10] 1418 = 38 := by decide +kernel
  have sP : shortcutOddCount 10 158 = 5 := by decide +kernel
  have sQ : shortcutOddCount 10 473 = 4 := by decide +kernel
  have sW : shortcutOddCount 10 1418 = 3 := by decide +kernel
  rw [eP, eQ, eW, sP, sQ, sW]
  constructor <;> ring

/-! ### Original-row application with genuine fee and preserved nonempty binary cylinder -/

/-- The post-clock-36 original-row affine arm `T^[36] (WalletParentLiteral.O t) = 68631235084741336883808158755304 + 3^69 * t`. -/
def origArm : Arm := ⟨68631235084741336883808158755304, 3 ^ 69, (by decide : Odd 3).pow⟩

/-- The shifted original-row affine arm `T^[36] (WalletParentLiteral.O (t + 1))`. -/
def origArmShift : Arm :=
  ⟨68631235084741336883808158755304 + 3 ^ 69, 3 ^ 69, (by decide : Odd 3).pow⟩

/-- Auxiliary unit affine arm `1 + t`. -/
def origUnitArm : Arm := ⟨1, 1, by decide⟩

theorem origArm_eq (t : ℕ) : T^[36] (WalletParentLiteral.O t) = val origArm t := by
  have own : WalletParentLiteral.O t = 6469550840560808351940183128493928099954 + 2 ^ 36 * (3 ^ 63 * t) := by
    unfold WalletParentLiteral.O WalletParentLiteral.h; ring
  rw [own, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  have so : shortcutOddCount 36 6469550840560808351940183128493928099954 = 6 := by decide +kernel
  have eo : T^[36] 6469550840560808351940183128493928099954 = 68631235084741336883808158755304 := by
    decide +kernel
  rw [so, eo]
  dsimp [val, origArm]
  ring

theorem origArmShift_eq (t : ℕ) : T^[36] (WalletParentLiteral.O (t + 1)) = val origArmShift t := by
  rw [origArm_eq (t + 1)]
  dsimp [val, origArm, origArmShift]
  ring

/-- Every lift `t` of `WalletParentLiteral.h` carries a genuine strict original-row fee
    (`Row314CommonRank.Paid id`). -/
theorem orig_genuine_fee (t : ℕ) :
    WalletParentLiteral.O t % 288 = 82 ∧
      WalletDenseTritUpper.C (WalletParentLiteral.n t) < WalletParentLiteral.O t ∧
      Row314CommonRank.Paid id (WalletParentLiteral.h t) := by
  have hrow : WalletParentLiteral.O t % 288 = 82 := by
    unfold WalletParentLiteral.O; omega
  have hpc := WalletParentLiteral.paid_clock t
  have hcost : WalletDenseTritUpper.C (WalletParentLiteral.n t) =
      6456055656771425230007956624967592353842 + 2 ^ 120 * (3 ^ 10 * t) := by
    unfold WalletDenseTritUpper.C WalletParentLiteral.n; ring
  have hpos : 0 < WalletDenseTritUpper.C (WalletParentLiteral.n t) := by rw [hcost]; omega
  have hmod9 : WalletDenseTritUpper.C (WalletParentLiteral.n t) % 9 = 1 := by
    rw [hcost]
    have hdiv9 : 9 ∣ 2 ^ 120 * (3 ^ 10 * t) :=
      ⟨2 ^ 120 * (3 ^ 8 * t), by ring⟩
    obtain ⟨m, hm⟩ := hdiv9
    rw [hm]; omega
  refine ⟨hrow, hpc.1, Or.inr (Or.inr (Or.inl ⟨WalletDenseTritUpper.C (WalletParentLiteral.n t),
    hpos, hmod9, hpc.1, ⟨36, 120, hpc.2.1⟩, ⟨36, 120, hpc.2.2⟩⟩))⟩

/-- **Original-Row Application with Genuine Fee and Preserved Nonempty Binary Cylinder:**
    At `E = 111` (`4704 * 111 = 522144`), there exists a nonempty binary cylinder
    `u(m) = r + 2 ^ d * m` (`r < 2 ^ d`, `d ≤ 522144`) such that every lift `u(m)` lies on
    the original row `82 mod 288`, retains its genuine fee `Row314CommonRank.Paid id (h (u m))`,
    and simultaneously merges the three positive affine arms `T^[36] (O u)`, `T^[36] (O (u + 1))`,
    and `1 + u` at clock `d`. -/
theorem original_row_genuine_fee_cylinder :
    ∃ d ≤ 4704 * 111, ∃ r < 2 ^ d, ∀ m : ℕ,
      let u := r + 2 ^ d * m
      WalletParentLiteral.O u % 288 = 82 ∧
      WalletDenseTritUpper.C (WalletParentLiteral.n u) < WalletParentLiteral.O u ∧
      Row314CommonRank.Paid id (WalletParentLiteral.h u) ∧
      T^[d + 36] (WalletParentLiteral.O u) = T^[d + 36] (WalletParentLiteral.O (u + 1)) ∧
      T^[d + 36] (WalletParentLiteral.O u) = T^[d] (1 + u) := by
  have hb1 : origArm.base < 2 ^ 111 := by decide +kernel
  have hb2 : origArmShift.base < 2 ^ 111 := by decide +kernel
  have hb3 : origUnitArm.base < 2 ^ 111 := by decide +kernel
  have hs1 : origArm.slope < 2 ^ 111 := by decide +kernel
  have hs2 : origArmShift.slope < 2 ^ 111 := by decide +kernel
  have hs3 : origUnitArm.slope < 2 ^ 111 := by decide +kernel
  obtain ⟨d, hd, r, hr, hmerge⟩ :=
    three_forms_4704E (E := 111) (a := 69) (b := 69) (c := 0) (by decide)
      rfl rfl rfl hb1 hb2 hb3 hs1 hs2 hs3
  refine ⟨d, hd, r, hr, ?_⟩
  intro m
  dsimp only
  set u := r + 2 ^ d * m
  have hfee := orig_genuine_fee u
  have hm := hmerge m
  refine ⟨hfee.1, hfee.2.1, hfee.2.2, ?_, ?_⟩
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, origArm_eq, origArmShift_eq]
    exact hm.1
  · rw [Function.iterate_add_apply, origArm_eq]
    simpa [val, origUnitArm] using hm.2

#print axioms pair_bound_48E
#print axioms three_forms_4704E
#print axioms small_three_form_exec
#print axioms original_row_genuine_fee_cylinder

end CollatzConjecture.LeastWordAffineTransport
