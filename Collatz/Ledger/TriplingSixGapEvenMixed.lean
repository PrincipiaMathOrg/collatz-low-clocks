import Collatz.Ledger.TriplingClockTwoOddCycleAdjacentFree
import Collatz.Ledger.TriplingSignedThreeBasin

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1800000

private theorem sixGapEven_label {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {a y ℓ : ℕ} (h : shortcutStep^[ℓ] a = y) : P a ↔ P y := by
  subst y
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Two ordinary steps on each arm of the six-gap identify its plus-fourteen exit. -/
theorem triplingSixGapEvenMixed_coordinates {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {r : ℕ} (hr : 0 < r) :
    (P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1)) ↔
      (P (729 * r - 5) ↔ P (2187 * r - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hl : shortcutStep^[2] (243 * (4 * (j + 1)) - 7) = 729 * (j + 1) - 5 := by
    rw [show 243 * (4 * (j + 1)) - 7 = 965 + 2 ^ 2 * (243 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 965 = 724 by decide,
      show shortcutSlope 2 965 = 3 by decide]
    omega
  have hu : shortcutStep^[2] (243 * (4 * (j + 1)) - 1) = 2187 * (j + 1) - 1 := by
    rw [show 243 * (4 * (j + 1)) - 1 = 971 + 2 ^ 2 * (243 * j) by omega,
      shortcutIterate_add_pow, show shortcutStep^[2] 971 = 2186 by decide,
      show shortcutSlope 2 971 = 9 by decide]
    omega
  exact iff_congr (sixGapEven_label hp hl) (sixGapEven_label hp hu)

/-- The remaining positive pair merges after its actual common odd run. -/
theorem triplingSixGapEvenMixed_terminalFree {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {z s o : ℕ} (ho : Odd o)
    (hz : z = 1 + 2 ^ (s + 2) * o) (hphase : (3 ^ s * o) % 4 = 3) :
    P (2 * z - 5) ↔ P (z - 5) := by
  let w := 2 ^ s * o - 1
  have hpos : 0 < 2 ^ s * o := Nat.mul_pos (by positivity) ho.pos
  have hz' : z = 5 + 4 * w := by
    rw [pow_add, show (2 : ℕ) ^ s * 2 ^ 2 * o = 4 * (2 ^ s * o) by norm_num; ring] at hz
    dsimp only [w]
    omega
  have hl : shortcutStep^[3] (2 * z - 5) = 3 * w + 2 := by
    rw [show 2 * z - 5 = 5 + 2 ^ 3 * w by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 5 = 2 by decide, show shortcutSlope 3 5 = 3 by decide]
    omega
  have hr : shortcutStep^[2] (z - 5) = w := by
    rw [show z - 5 = 2 ^ 2 * w by omega, shortcutFork_halvings]
  obtain ⟨hfl, hfr⟩ := triplingAdjacentEvenOddRun_merge ho hphase
  change shortcutStep^[s + 3] (2 * w) = _ at hfl
  change shortcutStep^[s + 3] (2 * w + 1) = _ at hfr
  have free := (sixGapEven_label hp hfl).trans (sixGapEven_label hp hfr).symm
  have fwl := sixGapEven_label hp (shortcutFork_halvings 1 w)
  have fwr : P (2 * w + 1) ↔ P (3 * w + 2) := by
    have ho' : ¬ Even (2 * w + 1) := Nat.not_even_iff_odd.mpr ⟨w, by omega⟩
    have hh := hp (2 * w + 1)
    rw [shortcutStep, ite_eq_right ho',
      show (3 * (2 * w + 1) + 1) / 2 = 3 * w + 2 by omega] at hh
    exact hh
  exact (sixGapEven_label hp hl).trans (fwr.symm.trans
    (free.symm.trans (fwl.trans (sixGapEven_label hp hr).symm)))

private theorem sixGapEven_powModFour (n : ℕ) : (3 ^ (2 * n) : ℕ) % 4 = 1 := by
  rw [pow_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; decide

private theorem sixGapEven_rightFree {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {n u : ℕ} (hu : 0 < u) (hu4 : u % 4 = 1) :
    let r := 2 ^ (6 * n + 1) * u
    P (64 * r - 1) ↔ P (2187 * r - 1) := by
  let h := 6 * n + 1
  let r := 2 ^ h * u
  let A := 3 ^ (h + 6) * u
  have hA : A % 4 = 3 := by
    dsimp only [A, h]
    rw [show 6 * n + 1 + 6 = 2 * (3 * n + 3) + 1 by omega,
      pow_succ, Nat.mul_mod _ u, hu4, Nat.mul_mod _ 3, sixGapEven_powModFour]
  have hl := adaptive_odd_shift (h + 6) u hu
  rw [show 2 ^ (h + 6) * u = 64 * r by dsimp only [r]; rw [pow_add]; ring] at hl
  have hr := adaptive_odd_shift h (2187 * u) (by positivity : 0 < 2187 * u)
  rw [show 2 ^ h * (2187 * u) = 2187 * r by dsimp only [r]; ring,
    show 3 ^ h * (2187 * u) = 3 * A by dsimp only [A]; rw [pow_add]; ring] at hr
  let j := A / 4
  have hform : A = 3 + 4 * j := by dsimp only [j]; omega
  have m1 : shortcutStep^[2] (A - 1) = 2 + 3 * j := by
    rw [show A - 1 = 2 + 2 ^ 2 * j by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
  have m2 : shortcutStep^[2] (3 * A - 1) = 2 + 3 * j := by
    rw [show 3 * A - 1 = 8 + 2 ^ 2 * (3 * j) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide]
    omega
  exact (sixGapEven_label hp hl).trans ((sixGapEven_label hp m1).trans
    ((sixGapEven_label hp m2).symm.trans (sixGapEven_label hp hr).symm))

private theorem sixGapEven_leftLabels {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {n u : ℕ} (hu : 0 < u) :
    let r := 2 ^ (6 * n + 1) * u
    let z := 3 ^ (6 + 4 * n) * u
    (P (729 * r - 5) ↔ P (2 * z - 5)) ∧
      (P (9 * (64 * r - 1) - 1) ↔ P (z - 5)) := by
  let h := 6 * n + 1
  let r := 2 ^ h * u
  let z := 3 ^ (6 + 4 * n) * u
  have hl := triplingSignedBasin_label hp .minusFive (h := h) (q := 6)
    (h' := 1) (q' := 6 + 4 * n) hu (by decide) (by omega)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.odds, TriplingSignedBasin.clock, h]; omega)
  have hlval : (TriplingSignedLift.mk 5 h 6).value u = 729 * r - 5 := by
    dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride, r]
    ring
  have hlterm : (TriplingSignedLift.mk 5 1 (6 + 4 * n)).value u = 2 * z - 5 := by
    dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride, z]; ring
  change P ((TriplingSignedLift.mk 5 h 6).value u) ↔
    P ((TriplingSignedLift.mk 5 1 (6 + 4 * n)).value u) at hl
  rw [hlval, hlterm] at hl
  let c : TriplingSignedLift := ⟨5, h + 5, 2⟩
  let a : TriplingSignedLift := ⟨5, h + 2, 4⟩
  have hclt : 5 < c.stride := by
    have hb : 0 < 2 ^ (h + 5) := by positivity
    dsimp only [c, TriplingSignedLift.stride]; norm_num; omega
  have landing : TriplingSignedLanding c a 3 2 :=
    ⟨hclt, by dsimp [c, a]; omega, rfl, by change TriplingSignedClock 5 5 3 2; decide⟩
  have hstep := sixGapEven_label hp (triplingSignedLanding_replay landing hu)
  have hcval : c.value u = 288 * r - 5 := by
    dsimp only [TriplingSignedLift.value, TriplingSignedLift.stride, c, r]
    rw [pow_add]; ring
  have hrlo : 0 < r := Nat.mul_pos (by positivity) hu
  have hQ : 9 * (64 * r - 1) - 1 = 2 ^ 1 * (288 * r - 5) := by omega
  have hhalf : P (9 * (64 * r - 1) - 1) ↔ P (288 * r - 5) := by
    rw [hQ]
    exact sixGapEven_label hp (shortcutFork_halvings 1 _)
  have hnext := triplingSignedBasin_label hp .minusFive (h := h + 2) (q := 4)
    (h' := 0) (q' := 6 + 4 * n) hu (by decide) (by omega)
    (by dsimp [TriplingSignedBasin.index, TriplingSignedBasin.odds, TriplingSignedBasin.clock, h]; omega)
  have hend : (TriplingSignedLift.mk 5 0 (6 + 4 * n)).value u = z - 5 := by
    simp only [TriplingSignedLift.value, TriplingSignedLift.stride, z, pow_zero, one_mul]
  change P (a.value u) ↔ P ((TriplingSignedLift.mk 5 0 (6 + 4 * n)).value u) at hnext
  rw [hend] at hnext
  constructor
  · exact hl
  · exact hhalf.trans ((hcval ▸ hstep).trans hnext)

/-- A first comparison at `64r-1` and an unbounded free odd run close a
family in the common six-gap without transferring the parent induction hypothesis. -/
theorem triplingSixGapEvenMixed_of_price {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} {b r n u s o : ℕ}
    (hr : r = 2 ^ (6 * n + 1) * u) (hu : 0 < u) (hr9 : r % 9 = 2) (ho : Odd o)
    (hz : 3 ^ (6 + 4 * n) * u = 1 + 2 ^ (s + 2) * o) (hphase : (3 ^ s * o) % 4 = 3)
    (hprice : W (64 * r - 1) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1) := by
  have hroot : 0 < 2 ^ (6 * n + 1) * u := Nat.mul_pos (by positivity) hu
  have hrpos : 0 < r := by rw [hr]; exact hroot
  have hpaid := hbelow (64 * r - 1) (by omega) (by omega) hprice
  have hz4 : (3 ^ (6 + 4 * n) * u) % 4 = 1 := by
    rw [hz, pow_add]
    have h4 : 2 ^ (2 : ℕ) = (4 : ℕ) := by decide
    rw [h4, show (2 : ℕ) ^ s * 4 * o = 4 * (2 ^ s * o) by ring]
    omega
  have hu4 : u % 4 = 1 := by
    rw [show 6 + 4 * n = 2 * (3 + 2 * n) by omega, Nat.mul_mod,
      sixGapEven_powModFour, one_mul, Nat.mod_mod] at hz4
    exact hz4
  obtain ⟨hlo, hhi⟩ := sixGapEven_leftLabels hp (n := n) hu
  have hright := sixGapEven_rightFree hp (n := n) hu hu4
  rw [hr] at hpaid ⊢
  exact (triplingSixGapEvenMixed_coordinates hp hroot).mpr
    (hlo.trans ((triplingSixGapEvenMixed_terminalFree hp ho hz hphase).trans
      (hhi.symm.trans (hpaid.symm.trans hright))))

private theorem sixGapEven_avoid {c m r : ℕ} (hd : 64 ∣ m)
    (hc : c % 64 = 63) (hr : r % 64 ≠ 63) : c % m ≠ r := by
  intro he
  have h := congrArg (fun a : ℕ => a % 64) he
  rw [Nat.mod_mod_of_dvd _ hd, hc] at h
  exact hr h.symm

/-- The protected numerical price is sufficient outside the two ternary
charges and the dyadic minus-one charge. -/
theorem triplingSixGapEvenMixed_price {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b r : ℕ} (hr : 0 < r) (hbudget : 128 * r - 1 ≤ W b)
    (hone : (64 * r - 1) % 4782969 ≠ 1) (hminus : (64 * r - 1) % 4782969 ≠ 4782952)
    (hbinary : (64 * r) % 1099511627776 ≠ 0) : W (64 * r - 1) < W b := by
  let c := 64 * r - 1
  have hc64 : c % 64 = 63 := by dsimp only [c]; omega
  have hc16 : c % 16 ≠ 1 := by omega
  have hc4 : c % 4 ≠ 1 := by omega
  have hc40 : c % 1099511627776 ≠ 1099511627775 := by dsimp only [c]; omega
  have hwc : W c ≤ c := by
    apply hw.2.2 c _ (.inl hc4) (sixGapEven_avoid (by decide) hc64 (by decide))
    change c % 4782969 ≠ 1 at hone
    change c % 4782969 ≠ 4782952 at hminus
    simp only [extendedTriplingWeight, sixGapEven_avoid (by decide : 64 ∣ 8192) hc64
      (by decide : 2031 % 64 ≠ 63), hc16, hone, hminus,
      sixGapEven_avoid (by decide : 64 ∣ 1099511627776) hc64 (by decide : 1099511627759 % 64 ≠ 63),
      sixGapEven_avoid (by decide : 64 ∣ 1099511627776) hc64 (by decide : 1099511627768 % 64 ≠ 63),
      sixGapEven_avoid (by decide : 64 ∣ 1099511627776) hc64 (by decide : 0 % 64 ≠ 63),
      hc40, ite_false, one_mul]
  exact hwc.trans_lt ((show c < 128 * r - 1 by dsimp only [c]; omega).trans_le hbudget)

/-- The physical depth-38 equation supplies the ternary guard and the
original numerical allowance at every uncharged relevant binary depth. -/
theorem triplingSixGapEvenMixed_depthThirtyEight {P : ℕ → Prop}
    (hp : ∀ a, P a ↔ P (shortcutStep a)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {U r n u s o : ℕ} (hU : 0 < U) (hphysical : 3 ^ 29 * U + 205 = 2 ^ 15 * r)
    (hr : r = 2 ^ (6 * n + 1) * u) (hu : Odd u) (hn : n ≤ 5) (ho : Odd o)
    (hz : 3 ^ (6 + 4 * n) * u = 1 + 2 ^ (s + 2) * o) (hphase : (3 ^ s * o) % 4 = 3)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ 38 * U)) :
    P (243 * (4 * r) - 7) ↔ P (243 * (4 * r) - 1) := by
  have hrpos : 0 < r := by rw [hr]; exact Nat.mul_pos (by positivity) hu.pos
  have hm : 32768 * r ≡ 32768 * 4523006 [MOD 4782969] := by
    change (32768 * r) % 4782969 = (32768 * 4523006) % 4782969
    rw [show 32768 * r = 3 ^ 29 * U + 205 from hphysical.symm, Nat.add_mod, Nat.mul_mod _ U]
    norm_num
  have hres : r % 4782969 = 4523006 :=
    hm.cancel_left_of_coprime (by decide : Nat.Coprime 4782969 32768)
  have hr9 : r % 9 = 2 := by
    rw [← Nat.mod_mod_of_dvd r (show 9 ∣ 4782969 by decide), hres]
  have hc3 : (64 * r - 1) % 4782969 = 2494243 := by clear * - hres; omega
  have hb : 128 * r - 1 ≤ 2 ^ 38 * U := by
    have hm := Nat.mul_le_mul_right U (by decide : 3 ^ 29 + 205 ≤ (2 : ℕ) ^ 46)
    clear * - hU hphysical hm
    norm_num at hphysical hm ⊢
    omega
  have hdy : (64 * r) % 1099511627776 ≠ 0 := by
    intro hd
    clear * - hr hu hn hd
    have hle : 6 * n + 8 ≤ 40 := by omega
    have hpow : (2 : ℕ) ^ (6 * n + 8) ∣ 2 ^ (40 : ℕ) := Nat.pow_dvd_pow 2 hle
    have hd' : (2 : ℕ) ^ (40 : ℕ) ∣ 64 * r := by
      rw [show (2 : ℕ) ^ (40 : ℕ) = 1099511627776 by norm_num]
      exact Nat.dvd_of_mod_eq_zero hd
    have hg := hpow.trans hd'
    rw [hr, show 64 * (2 ^ (6 * n + 1) * u) = 2 ^ (6 * n + 7) * u by
      rw [show 6 * n + 7 = 6 * n + 1 + 6 by omega, pow_add]; ring,
      show (2 : ℕ) ^ (6 * n + 8) = 2 ^ (6 * n + 7) * 2 by
        rw [← pow_succ, show 6 * n + 7 + 1 = 6 * n + 8 by omega]] at hg
    have hdu : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity) hg
    have hodd := Nat.odd_iff.mp hu
    rw [Nat.mod_eq_zero_of_dvd hdu] at hodd
    omega
  have hbudget := hb.trans ((extendedTriplingWeight_ge (2 ^ 38 * U)).trans (hw.1 _))
  exact triplingSixGapEvenMixed_of_price hp hr hu.pos hr9 ho hz hphase
    (triplingSixGapEvenMixed_price hw hrpos hbudget (by rw [hc3]; decide) (by rw [hc3]; decide) hdy) hbelow

#print axioms triplingSixGapEvenMixed_coordinates
#print axioms triplingSixGapEvenMixed_terminalFree
#print axioms triplingSixGapEvenMixed_of_price
#print axioms triplingSixGapEvenMixed_price
#print axioms triplingSixGapEvenMixed_depthThirtyEight

end CollatzConjecture
