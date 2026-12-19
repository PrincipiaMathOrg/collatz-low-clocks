import Collatz.Community.Ledger.ForwardOddTwinDescent

/-! # 3-State Twin Automaton (`3Y+2 ↔ 3Y-1 ↔ 3Y-2`) & 27 Deeper `D = 13` Odd-`u` `E3` Families

1. **3-State Twin Automaton** extending `Row314CompFiveTwinAutomaton`:
   - `twin_minus2_step`: for every `k ≥ 1`, `(3*(2k) - 2, 2k)` steps in 1 shortcut step to
     `(3k - 1, k)` (State `-1`).
   - `twin_plus2_exit_minus2`: at `y = 16r + 12`, `(3y + 2, y)` steps in 4 steps to
     `(3*(9r + 8) - 2, 9r + 8)` (State `-2`).
   - `twin_plus2_exit_32q12`: combining both at `r = 2q` (`y = 32q + 12`), `(3y + 2, y)` steps
     in 5 steps directly to State `-1` at `9q + 4`.
   - `exists_plus2_stage2_32q12`: proves a **new 3D infinite `(a1, b, a2)` family** inside the
     `(3^a1 * u1 - 1) ≡ 12 (mod 32)` exit branch — strictly disjoint from BOTH the 1-stage
     `≡ 2 (mod 4)` branch AND the 2-stage `≡ 8 (mod 16)` branch of `Row314CompFiveTwinAutomaton`!

2. **27 kernel-certified `D = 13` (`u mod 8192`) odd-`u` strict-descent families on `E3`**:
   - Generic data-driven verifier `ForwardTwinEntry.valid` checked via `decide +kernel` on
     `forwardD13Families` (including exact fixed-clock `u = 333 + 8192*s → v = 281 + 6912*s`,
     75.8×-descending `u = 1289 + 8192*s → v = 17 + 108*s`, `u = 17 + 8192*s → v = 13 + 6144*s`,
     etc. — all completely disjoint from the 8 mod-4096 families of `ForwardOddTwinDescent`).
   - `forwardD13_infinite_descends`: proves that EVERY family in `forwardD13Families` removes
     an infinite family of full 2-adic residue classes from `ForwardOddTwinDescent.E3`.
-/

namespace CollatzConjecture.TwinAutomatonThreeState

open Function
open ForwardOddTwinDescent (OddTwinDescends)
open Row314CompFiveVariableClock (twin)
open Row314CompFiveTwinAutomaton
  (TwinPlus2Merges TwinMinus1Merges twinPlus2_eq twinMinus1_eq
   residue_mod_pow2 exists_plus2_residue exists_minus1_residue)
open private iterate_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem pow3_odd : ∀ k : ℕ, (3 ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by have ih := pow3_odd k; rw [pow_succ]; omega

/-! ## Section 1: 3-State Twin Automaton (`3Y + 2 ↔ 3Y - 1 ↔ 3Y - 2`) -/

/-- State `-2` at any positive even `2 * k` steps in 1 step into State `-1` at `k`. -/
theorem twin_minus2_step {k : ℕ} (hk : 1 ≤ k) :
    shortcutStep (3 * (2 * k) - 2) = 3 * k - 1 ∧ shortcutStep (2 * k) = k := by
  constructor
  · rw [step_even (by omega)]; omega
  · rw [step_even (by omega)]; omega

/-- State `+2` at `y = 16r + 12` exits in 4 steps into State `-2` at `9r + 8`. -/
theorem twin_plus2_exit_minus2 (r : ℕ) :
    shortcutStep^[4] (3 * (16 * r + 12) + 2) = 3 * (9 * r + 8) - 2 ∧
    shortcutStep^[4] (16 * r + 12) = 9 * r + 8 := by
  constructor
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (3 * (16 * r + 12) + 2)))) =
      3 * (9 * r + 8) - 2
    have s1 : shortcutStep (3 * (16 * r + 12) + 2) = 24 * r + 19 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (24 * r + 19) = 36 * r + 29 := by
      rw [step_odd (by omega)]; omega
    have s3 : shortcutStep (36 * r + 29) = 54 * r + 44 := by
      rw [step_odd (by omega)]; omega
    rw [s1, s2, s3, step_even (by omega)]; omega
  · show shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * r + 12)))) = 9 * r + 8
    have s1 : shortcutStep (16 * r + 12) = 8 * r + 6 := by
      rw [step_even (by omega)]; omega
    have s2 : shortcutStep (8 * r + 6) = 4 * r + 3 := by
      rw [step_even (by omega)]; omega
    have s3 : shortcutStep (4 * r + 3) = 6 * r + 5 := by
      rw [step_odd (by omega)]; omega
    rw [s1, s2, s3, step_odd (by omega)]; omega

/-- Combining both at `r = 2q`: State `+2` at `y = 32q + 12` steps in 5 steps to State `-1`
at `9q + 4`. -/
theorem twin_plus2_exit_32q12 (q : ℕ) :
    shortcutStep^[5] (3 * (32 * q + 12) + 2) = 3 * (9 * q + 4) - 1 ∧
    shortcutStep^[5] (32 * q + 12) = 9 * q + 4 := by
  obtain ⟨e1, e2⟩ := twin_plus2_exit_minus2 (2 * q)
  obtain ⟨m1, m2⟩ := twin_minus2_step (k := 9 * q + 4) (by omega)
  have h16 : 16 * (2 * q) + 12 = 32 * q + 12 := by ring
  have h9 : 9 * (2 * q) + 8 = 2 * (9 * q + 4) := by ring
  rw [h16, h9] at e1 e2
  constructor
  · rw [show (5 : ℕ) = 1 + 4 by decide, iterate_add_apply shortcutStep 1 4,
        iterate_one, e1, m1]
  · rw [show (5 : ℕ) = 1 + 4 by decide, iterate_add_apply shortcutStep 1 4,
        iterate_one, e2, m2]

/-- Equal-clock merger on the new `32q + 12` branch of State `+2`. -/
theorem twin_plus2_eq_of_32q12 {Y a1 u1 q : ℕ}
    (hu1 : Y + 1 = 2 ^ a1 * u1) (hq : 3 ^ a1 * u1 - 1 = 32 * q + 12)
    (hm : TwinMinus1Merges (9 * q + 4)) :
    ∃ k, shortcutStep^[k] (3 * Y + 2) = shortcutStep^[k] Y := by
  obtain ⟨k, hk⟩ := twinMinus1_eq hm
  have u0 : 0 < u1 := by
    rcases Nat.eq_zero_or_pos u1 with rfl | hp
    · rw [mul_zero] at hu1; omega
    · exact hp
  obtain ⟨t1, t2⟩ := twin a1 u1 u0
  obtain ⟨e1, e2⟩ := twin_plus2_exit_32q12 q
  have hY : Y = 2 ^ a1 * u1 - 1 := by omega
  have hL : shortcutStep^[a1 + 5] (3 * Y + 2) = 3 * (9 * q + 4) - 1 := by
    rw [show a1 + 5 = 5 + a1 by omega, iterate_add_apply shortcutStep 5 a1, hY, t2, hq, e1]
  have hR : shortcutStep^[a1 + 5] Y = 9 * q + 4 := by
    rw [show a1 + 5 = 5 + a1 by omega, iterate_add_apply shortcutStep 5 a1, hY, t1, hq, e2]
  exact ⟨k + (a1 + 5), by
    rw [iterate_add_apply shortcutStep k (a1 + 5),
        iterate_add_apply shortcutStep k (a1 + 5), hL, hR, hk]⟩

/-- **New 3D infinite `(a1, b, a2)` family** inside the `(3^a1 * u1 - 1) ≡ 12 (mod 32)` exit branch
of ANY odd-slope `TwinPlus2` progression — strictly disjoint from both the 1-stage `≡ 2 (mod 4)`
and 2-stage `≡ 8 (mod 16)` branches! -/
theorem exists_plus2_stage2_32q12 {c d : ℕ} (hd : d % 2 = 1) (a1 b a2 : ℕ) :
    ∃ r < 2 ^ (a1 + 2 * b + a2 + 9), ∀ s, s % 2 ^ (a1 + 2 * b + a2 + 9) = r →
      ∃ u1 q, (c + d * s) + 1 = 2 ^ a1 * u1 ∧ 3 ^ a1 * u1 - 1 = 32 * q + 12 ∧
        TwinMinus1Merges (9 * q + 4) := by
  obtain ⟨q0, hq0_lt, hq0⟩ := exists_minus1_residue (c := 4) (d := 9) (by decide) b a2
  have hpow32 : 2 ^ (2 * b + a2 + 9) = 32 * 2 ^ (2 * b + a2 + 4) := by
    rw [show 2 * b + a2 + 9 = (2 * b + a2 + 4) + 5 by omega, pow_add]; norm_num; ring
  have h32_lt : 32 * q0 + 13 < 2 ^ (2 * b + a2 + 9) := by rw [hpow32]; omega
  obtain ⟨u0, hu0_lt, hu0⟩ := residue_mod_pow2
    (c := 0) (d := 3 ^ a1) (M := 2 * b + a2 + 9) (target := 32 * q0 + 13) (pow3_odd a1)
  have hu0_mod : (3 ^ a1 * u0) % 2 ^ (2 * b + a2 + 9) = 32 * q0 + 13 := by
    have h := hu0 u0 (Nat.mod_eq_of_lt hu0_lt)
    simp only [Nat.zero_add] at h
    rw [h, Nat.mod_eq_of_lt h32_lt]
  have htarget_lt : 2 ^ a1 * u0 < 2 ^ (a1 + 2 * b + a2 + 9) := by
    rw [show a1 + 2 * b + a2 + 9 = a1 + (2 * b + a2 + 9) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hu0_lt (by positivity)
  obtain ⟨r, hr, hall⟩ := residue_mod_pow2
    (c := c + 1) (d := d) (M := a1 + 2 * b + a2 + 9) (target := 2 ^ a1 * u0) hd
  refine ⟨r, hr, fun s hs => ?_⟩
  have hmod : (c + 1 + d * s) % 2 ^ (a1 + 2 * b + a2 + 9) = 2 ^ a1 * u0 := by
    rw [hall s hs, Nat.mod_eq_of_lt htarget_lt]
  let qs := (c + 1 + d * s) / 2 ^ (a1 + 2 * b + a2 + 9)
  let u1 := u0 + 2 ^ (2 * b + a2 + 9) * qs
  have hu1_eq : (c + d * s) + 1 = 2 ^ a1 * u1 := by
    have h := Nat.div_add_mod (c + 1 + d * s) (2 ^ (a1 + 2 * b + a2 + 9))
    change 2 ^ (a1 + 2 * b + a2 + 9) * qs + (c + 1 + d * s) % 2 ^ (a1 + 2 * b + a2 + 9) = c + 1 + d * s at h
    rw [hmod] at h
    calc (c + d * s) + 1 = c + 1 + d * s := by ring
      _ = 2 ^ (a1 + 2 * b + a2 + 9) * qs + 2 ^ a1 * u0 := h.symm
      _ = 2 ^ a1 * (u0 + 2 ^ (2 * b + a2 + 9) * qs) := by
            rw [show a1 + 2 * b + a2 + 9 = a1 + (2 * b + a2 + 9) by omega, pow_add]; ring
  have h3u1_mod : (3 ^ a1 * u1) % 2 ^ (2 * b + a2 + 9) = 32 * q0 + 13 := by
    dsimp only [u1]
    rw [show 3 ^ a1 * (u0 + 2 ^ (2 * b + a2 + 9) * qs) =
          3 ^ a1 * u0 + 2 ^ (2 * b + a2 + 9) * (3 ^ a1 * qs) by ring,
        Nat.add_mul_mod_self_left, hu0_mod]
  let q1 := (3 ^ a1 * u1) / 2 ^ (2 * b + a2 + 9)
  have h3u1_div : 3 ^ a1 * u1 = 32 * (q0 + 2 ^ (2 * b + a2 + 4) * q1) + 13 := by
    have h := Nat.div_add_mod (3 ^ a1 * u1) (2 ^ (2 * b + a2 + 9))
    change 2 ^ (2 * b + a2 + 9) * q1 + (3 ^ a1 * u1) % 2 ^ (2 * b + a2 + 9) = 3 ^ a1 * u1 at h
    rw [h3u1_mod, hpow32] at h
    calc 3 ^ a1 * u1 = 32 * 2 ^ (2 * b + a2 + 4) * q1 + (32 * q0 + 13) := h.symm
      _ = 32 * (q0 + 2 ^ (2 * b + a2 + 4) * q1) + 13 := by ring
  let q' := q0 + 2 ^ (2 * b + a2 + 4) * q1
  have hq'_mod : q' % 2 ^ (2 * b + a2 + 4) = q0 := by
    dsimp only [q']
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0_lt]
  obtain ⟨m, j, u2, hm, hj, hu2, h3u2⟩ := hq0 q' hq'_mod
  refine ⟨u1, q', hu1_eq, by omega, ?_⟩
  rw [show 9 * q' + 4 = 4 + 9 * q' by ring]
  exact TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu2 h3u2)

/-! ## Section 2: Generic Data-Driven Kernel Verifier for 27 `D = 13` Odd-`u` `E3` Families -/

structure ForwardTwinEntry where
  u0 : ℕ
  us : ℕ
  v0 : ℕ
  vs : ℕ
  m1 : ℕ
  m2 : ℕ
  o1 : ℕ
  o2 : ℕ
  y0 : ℕ
  ys : ℕ
  dirUp : Bool
  kind : ℕ

def ForwardTwinEntry.loU (e : ForwardTwinEntry) : TriplingLowerAffineForm := ⟨4 * e.u0 - 1, 4 * e.us⟩
def ForwardTwinEntry.loV (e : ForwardTwinEntry) : TriplingLowerAffineForm := ⟨4 * e.v0 - 1, 4 * e.vs⟩
def ForwardTwinEntry.upU (e : ForwardTwinEntry) : TriplingLowerAffineForm := ⟨64 * e.u0 - 1, 64 * e.us⟩
def ForwardTwinEntry.upV (e : ForwardTwinEntry) : TriplingLowerAffineForm := ⟨64 * e.v0 - 1, 64 * e.vs⟩

def ForwardTwinEntry.valid (e : ForwardTwinEntry) : Bool :=
  let src1 := if e.dirUp then e.upU else e.loU
  let src2 := if e.dirUp then e.upV else e.loV
  let oth1 := if e.dirUp then e.loU else e.upU
  let oth2 := if e.dirUp then e.loV else e.upV
  let yForm : TriplingLowerAffineForm := ⟨e.y0, e.ys⟩
  let y3p2 : TriplingLowerAffineForm := ⟨3 * e.y0 + 2, 3 * e.ys⟩
  let y3m1 : TriplingLowerAffineForm := ⟨3 * e.y0 - 1, 3 * e.ys⟩
  let okOther :=
    match e.kind with
    | 0 => decide (oth1.Joins oth2 e.o1 e.o2)
    | 1 => decide (oth1.Joins y3p2 e.o1 0 ∧ oth2.Joins yForm e.o2 0 ∧ e.ys % 2 = 1)
    | 2 => decide (oth1.Joins yForm e.o1 0 ∧ oth2.Joins y3p2 e.o2 0 ∧ e.ys % 2 = 1)
    | 3 => decide (oth1.Joins y3m1 e.o1 0 ∧ oth2.Joins yForm e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | 4 => decide (oth1.Joins yForm e.o1 0 ∧ oth2.Joins y3m1 e.o2 0 ∧ e.ys % 2 = 1 ∧ 1 ≤ e.y0)
    | _ => false
  decide (1 ≤ e.v0 ∧ e.v0 < e.u0 ∧ e.vs ≤ e.us ∧ src1.Joins src2 e.m1 e.m2) && okOther

private theorem joinEq {a b : TriplingLowerAffineForm} {i j : ℕ} (join : a.Joins b i j) (t : ℕ) :
    shortcutStep^[i] (a.value t) = shortcutStep^[j] (b.value t) := by
  obtain ⟨left, right, head, rate⟩ := join
  rw [iterate_value a i t left, iterate_value b j t right, head, rate]

private theorem value_lo (a b s : ℕ) (ha : 1 ≤ a) :
    (⟨4 * a - 1, 4 * b⟩ : TriplingLowerAffineForm).value s = 4 * (a + b * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]
  rw [show 4 * b * s = 4 * (b * s) by ring]; omega

private theorem value_up (a b s : ℕ) (ha : 1 ≤ a) :
    (⟨64 * a - 1, 64 * b⟩ : TriplingLowerAffineForm).value s = 64 * (a + b * s) - 1 := by
  dsimp [TriplingLowerAffineForm.value]
  rw [show 64 * b * s = 64 * (b * s) by ring]; omega

private theorem mk_descends_of_arms {e : ForwardTwinEntry} {s : ℕ}
    (hv0 : 1 ≤ e.v0) (hvu : e.v0 < e.u0) (hvs : e.vs ≤ e.us)
    (hmatch : (if e.dirUp then e.upU else e.loU).Joins (if e.dirUp then e.upV else e.loV) e.m1 e.m2)
    (hoth : ∃ i j, shortcutStep^[i] ((if e.dirUp then e.loU else e.upU).value s) =
                   shortcutStep^[j] ((if e.dirUp then e.loV else e.upV).value s)) :
    OddTwinDescends (e.u0 + e.us * s) := by
  have hu0 : 1 ≤ e.u0 := by omega
  have hlt : e.v0 + e.vs * s < e.u0 + e.us * s := by nlinarith
  have hm := joinEq hmatch s
  cases hdir : e.dirUp
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte, ForwardTwinEntry.loU, ForwardTwinEntry.loV,
        ForwardTwinEntry.upU, ForwardTwinEntry.upV,
        value_lo e.u0 e.us s hu0, value_lo e.v0 e.vs s hv0,
        value_up e.u0 e.us s hu0, value_up e.v0 e.vs s hv0] at hm hoth
    exact ⟨e.v0 + e.vs * s, by omega, hlt, ⟨e.m1, e.m2, hm⟩, hoth⟩
  · simp only [hdir, ↓reduceIte, ForwardTwinEntry.loU, ForwardTwinEntry.loV,
        ForwardTwinEntry.upU, ForwardTwinEntry.upV,
        value_lo e.u0 e.us s hu0, value_lo e.v0 e.vs s hv0,
        value_up e.u0 e.us s hu0, value_up e.v0 e.vs s hv0] at hm hoth
    exact ⟨e.v0 + e.vs * s, by omega, hlt, hoth, ⟨e.m1, e.m2, hm⟩⟩

/-- For EVERY valid `ForwardTwinEntry` and EVERY `a : ℕ`, there is a full 2-adic residue class
of `s` (modulus `2 ^ (a + 4)`) on which `OddTwinDescends (e.u0 + e.us * s)` holds! -/
theorem entry_infinite_descends {e : ForwardTwinEntry} (ok : e.valid = true) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r → OddTwinDescends (e.u0 + e.us * s) := by
  unfold ForwardTwinEntry.valid at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  obtain ⟨hv0, hvu, hvs, hmatch⟩ := of_decide_eq_true h1
  rcases hkind : e.kind with _ | _ | _ | _ | _ | k
  · -- kind 0: EXACT fixed-clock match on ALL s
    rw [hkind] at h2
    have hj := of_decide_eq_true h2
    refine ⟨0, by positivity, fun s _ => mk_descends_of_arms hv0 hvu hvs hmatch ⟨e.o1, e.o2, joinEq hj s⟩⟩
  · -- kind 1: 3Y + 2
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] ((if e.dirUp then e.loU else e.upU).value s) =
        3 * (e.y0 + e.ys * s) + 2 := by
      dsimp only [TriplingLowerAffineForm.value]; rw [ha]; ring
    exact mk_descends_of_arms hv0 hvu hvs hmatch ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha']
      dsimp only [TriplingLowerAffineForm.value]; rw [hb, hk]⟩
  · -- kind 2: inv3Y + 2
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_plus2_residue (c := e.y0) (d := e.ys) hodd (a + 2)
    rw [show a + 2 + 2 = a + 4 by omega] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨u, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinPlus2_eq (TwinPlus2Merges.stop hu h3)
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] ((if e.dirUp then e.loV else e.upV).value s) =
        3 * (e.y0 + e.ys * s) + 2 := by
      dsimp only [TriplingLowerAffineForm.value]; rw [hb]; ring
    exact mk_descends_of_arms hv0 hvu hvs hmatch ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, hb']
      dsimp only [TriplingLowerAffineForm.value]; rw [ha, hk.symm]⟩
  · -- kind 3: 3Y - 1 (b = 0, clock a)
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j, u, hm, hj, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, TriplingLowerAffineForm.value] at ha hb
    have ha' : shortcutStep^[e.o1] ((if e.dirUp then e.loU else e.upU).value s) =
        3 * (e.y0 + e.ys * s) - 1 := by
      dsimp only [TriplingLowerAffineForm.value]
      rw [ha, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mk_descends_of_arms hv0 hvu hvs hmatch ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, ha']
      dsimp only [TriplingLowerAffineForm.value]; rw [hb, hk]⟩
  · -- kind 4: inv3Y - 1 (b = 0, clock a)
    rw [hkind] at h2
    obtain ⟨hj1, hj2, hodd, hy0⟩ := of_decide_eq_true h2
    obtain ⟨r, hr, hall⟩ := exists_minus1_residue (c := e.y0) (d := e.ys) hodd 0 a
    simp only [Nat.mul_zero, Nat.zero_add] at hr hall
    refine ⟨r, hr, fun s hs => ?_⟩
    obtain ⟨m, j, u, hm, hj, hu, h3⟩ := hall s hs
    obtain ⟨k, hk⟩ := twinMinus1_eq (TwinMinus1Merges.toPlus2 hm hj (TwinPlus2Merges.stop hu h3))
    have ha := joinEq hj1 s
    have hb := joinEq hj2 s
    simp only [iterate_zero_apply, TriplingLowerAffineForm.value] at ha hb
    have hb' : shortcutStep^[e.o2] ((if e.dirUp then e.loV else e.upV).value s) =
        3 * (e.y0 + e.ys * s) - 1 := by
      dsimp only [TriplingLowerAffineForm.value]
      rw [hb, show 3 * e.ys * s = 3 * (e.ys * s) by ring]; omega
    exact mk_descends_of_arms hv0 hvu hvs hmatch ⟨k + e.o1, k + e.o2, by
      rw [iterate_add_apply shortcutStep k e.o1, iterate_add_apply shortcutStep k e.o2, hb']
      dsimp only [TriplingLowerAffineForm.value]; rw [ha, hk.symm]⟩
  · rw [hkind] at h2; simp at h2

def forwardD13Families : List ForwardTwinEntry := [
  ⟨17, 8192, 13, 6144, 6, 4, 19, 17, 41, 19683, false, 2⟩,
  ⟨333, 8192, 281, 6912, 13, 8, 19, 14, 7202, 177147, false, 0⟩,
  ⟨733, 8192, 275, 3072, 4, 1, 19, 16, 1762, 19683, false, 3⟩,
  ⟨1289, 8192, 17, 108, 19, 8, 15, 4, 13, 81, true, 4⟩,
  ⟨1617, 8192, 1213, 6144, 6, 4, 19, 17, 3886, 19683, false, 3⟩,
  ⟨1939, 8192, 409, 1728, 15, 8, 19, 12, 41930, 177147, false, 1⟩,
  ⟨2237, 8192, 839, 3072, 4, 1, 19, 16, 5375, 19683, false, 2⟩,
  ⟨2381, 8192, 2009, 6912, 13, 8, 19, 14, 154466, 531441, false, 2⟩,
  ⟨2463, 8192, 1385, 4608, 11, 7, 19, 15, 1972, 6561, false, 1⟩,
  ⟨2525, 8192, 947, 3072, 4, 1, 19, 16, 6067, 19683, false, 2⟩,
  ⟨2737, 8192, 433, 1296, 15, 6, 19, 10, 19729, 59049, false, 4⟩,
  ⟨2975, 8192, 353, 972, 19, 8, 15, 4, 265, 729, true, 4⟩,
  ⟨3121, 8192, 2341, 6144, 6, 4, 19, 17, 7499, 19683, false, 2⟩,
  ⟨3409, 8192, 2557, 6144, 6, 4, 19, 17, 8191, 19683, false, 2⟩,
  ⟨3603, 8192, 1801, 4096, 8, 7, 19, 18, 2885, 6561, false, 1⟩,
  ⟨3643, 8192, 1729, 3888, 15, 6, 19, 10, 78778, 177147, false, 4⟩,
  ⟨4829, 8192, 1811, 3072, 4, 1, 19, 16, 11603, 19683, false, 2⟩,
  ⟨4891, 8192, 1741, 2916, 19, 8, 15, 4, 3917, 6561, true, 1⟩,
  ⟨5713, 8192, 4285, 6144, 6, 4, 19, 17, 13727, 19683, false, 2⟩,
  ⟨5817, 8192, 409, 576, 15, 8, 19, 12, 41930, 59049, false, 1⟩,
  ⟨5891, 8192, 233, 324, 19, 8, 15, 4, 175, 243, true, 4⟩,
  ⟨5929, 8192, 469, 648, 12, 2, 15, 5, 1583, 2187, true, 1⟩,
  ⟨6481, 8192, 769, 972, 19, 8, 15, 4, 1730, 2187, true, 1⟩,
  ⟨7325, 8192, 2747, 3072, 4, 1, 19, 16, 17600, 19683, false, 2⟩,
  ⟨7389, 8192, 1385, 1536, 11, 7, 19, 15, 1972, 2187, false, 1⟩,
  ⟨7913, 8192, 989, 1024, 10, 7, 19, 16, 6337, 6561, false, 1⟩,
  ⟨8099, 8192, 3037, 3072, 10, 7, 19, 16, 19459, 19683, false, 1⟩
]

private theorem checked_forwardD13 : forwardD13Families.all ForwardTwinEntry.valid = true := by
  decide +kernel

theorem forwardD13_infinite_descends {e : ForwardTwinEntry} (mem : e ∈ forwardD13Families) (a : ℕ) :
    ∃ r < 2 ^ (a + 4), ∀ s, s % 2 ^ (a + 4) = r → OddTwinDescends (e.u0 + e.us * s) :=
  entry_infinite_descends (List.all_eq_true.mp checked_forwardD13 e mem) a

#print axioms twin_minus2_step
#print axioms twin_plus2_exit_minus2
#print axioms twin_plus2_exit_32q12
#print axioms twin_plus2_eq_of_32q12
#print axioms exists_plus2_stage2_32q12
#print axioms entry_infinite_descends
#print axioms forwardD13_infinite_descends

end CollatzConjecture.TwinAutomatonThreeState
