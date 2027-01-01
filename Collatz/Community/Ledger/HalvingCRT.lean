import Mathlib
import Collatz.Community.Ledger.UnboundedClockSurvival
import Collatz.Community.Ledger.TriplingPositivePoleOriginalRequest

/-!
# The halving-family CRT class lands in the literal sparse set S

For `h ≥ 230` let `r(h)` be the least natural `R` with `18 · 196609 · 3^h ≤ 2^(h+R)`.
Under the tower equation `17 + 243 k = 2^h w` (`w > 0`), the halving condition
`2^r(h) ∣ 3^(h+2) w - 1`, and the two explicit size/budget hypotheses of
`UnboundedClockSurvival.survives_size`, the parent `B = (2^(h+4) w - 2) / 27`
has `B % 144 = 10`, satisfies `64 x - 27 B = -62` for `x = 2^(h-2) w - 1`,
and lies in the literal `S` via row #13203 of `paperRequests`.

The size/budget hypotheses are the exact remaining gap for unbounded lifts of the
CRT class `w ≡ w*(h) (mod 243 · 2^r(h))`; see the critique note for why they are
needed (the landed `cofinal_original_support` is cofinal in a ternary parameter,
not pointwise in the base cofactor).

Authorship: the proof is @naveengeorgesunny's draft (scratch check 4e1bccb1, part
lean-93a89feefbe1), landed unchanged apart from this note and a removed `#print`, at
their explicit hand-off request.
-/

namespace CollatzConjecture.HalvingCRT

open Function TriplingMersenneSupport TriplingPositivePoleOriginalRequest

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Existence of the halving precision at every height. -/
private theorem exists_prec (h : ℕ) : ∃ R : ℕ, 18 * 196609 * 3 ^ h ≤ 2 ^ (h + R) := by
  refine ⟨h + 22, ?_⟩
  have h3 : 3 ^ h ≤ 2 ^ (2 * h) := by
    induction h with
    | zero => norm_num
    | succ h ih =>
      calc
        3 ^ (h + 1) = 3 * 3 ^ h := by rw [pow_succ']
        _ ≤ 4 * 2 ^ (2 * h) := Nat.mul_le_mul (by norm_num) ih
        _ = 2 ^ (2 * (h + 1)) := by
          rw [show 2 * (h + 1) = 2 * h + 2 by omega, pow_add]
          norm_num
          ring
  have hc : 18 * 196609 ≤ 2 ^ 22 := by norm_num
  calc 18 * 196609 * 3 ^ h ≤ 2 ^ 22 * 2 ^ (2 * h) := Nat.mul_le_mul hc h3
    _ = 2 ^ (h + (h + 22)) := by rw [← pow_add]; congr 1; omega

/-- The least precision `r(h)` with `18 · 196609 · 3^h ≤ 2^(h+r(h))`. -/
noncomputable def prec (h : ℕ) : ℕ := Nat.find (exists_prec h)

theorem prec_spec (h : ℕ) : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + prec h) :=
  Nat.find_spec (exists_prec h)

private theorem two_pow_le_three_pow (h : ℕ) : 2 ^ h ≤ 3 ^ h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    calc
      2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
      _ ≤ 3 * 3 ^ h := Nat.mul_le_mul (by norm_num) ih
      _ = 3 ^ (h + 1) := by rw [pow_succ']

theorem eleven_le_prec {h : ℕ} (hh : 230 ≤ h) : 11 ≤ prec h := by
  by_contra bad
  have hle : prec h ≤ 10 := by omega
  have hp : 2 ^ (h + prec h) ≤ 2 ^ (h + 10) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h23 : 2 ^ h ≤ 3 ^ h := two_pow_le_three_pow h
  have hc : 2 ^ 10 < 18 * 196609 := by norm_num
  have h3pos : 0 < 3 ^ h := by positivity
  have hc' : 2 ^ 10 * 3 ^ h < 18 * 196609 * 3 ^ h := (Nat.mul_lt_mul_right h3pos).2 hc
  have hsmall : 2 ^ (h + 10) < 18 * 196609 * 3 ^ h := by
    rw [pow_add]
    have hle' : 2 ^ h * 2 ^ 10 ≤ 3 ^ h * 2 ^ 10 := Nat.mul_le_mul_right (2 ^ 10) h23
    have hc'' : 3 ^ h * 2 ^ 10 < 18 * 196609 * 3 ^ h := by
      calc 3 ^ h * 2 ^ 10 = 2 ^ 10 * 3 ^ h := by ring
        _ < 18 * 196609 * 3 ^ h := hc'
    exact lt_of_le_of_lt hle' hc''
  have := prec_spec h
  omega

/-- Every halving-family CRT member satisfying the size and budget conditions of
`UnboundedClockSurvival.survives_size` has its row-#13203 source live, so its
parent is in the literal sparse set `S`. -/
theorem halving_crt_mem_S {h k w : ℕ} (hh : 230 ≤ h)
    (shape : 17 + 243 * k = 2 ^ h * w)
    (hm : prec h + 11 ≤ Nat.size w)
    (budget : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 3 + prec h / 2))
    (run : 2 ^ prec h ∣ 3 ^ (h + 2) * w - 1) :
    let B := (2 ^ (h + 4) * w - 2) / 27
    let x := 2 ^ (h - 2) * w - 1
    B = 10 + 144 * k ∧ B % 144 = 10 ∧ 64 * x + 62 = 27 * B ∧ S B := by
  dsimp only
  have hwpos : 0 < w := by
    by_contra h0
    have : w = 0 := by omega
    simp [this] at shape
  have htwo : 2 ^ h = 4 * 2 ^ (h - 2) := by
    calc 2 ^ h = 2 ^ (2 + (h - 2)) := by congr 1; omega
      _ = 4 * 2 ^ (h - 2) := by rw [pow_add]; norm_num
  have hfour : 2 ^ (h + 4) = 16 * 2 ^ h := by
    calc 2 ^ (h + 4) = 2 ^ (h + 4) := rfl
      _ = 2 ^ h * 2 ^ 4 := by rw [pow_add]
      _ = 16 * 2 ^ h := by ring
  have hnum : 2 ^ (h + 4) * w - 2 = 27 * (10 + 144 * k) := by
    calc
      2 ^ (h + 4) * w - 2 = 16 * (2 ^ h * w) - 2 := by rw [hfour]; ring
      _ = 16 * (17 + 243 * k) - 2 := by rw [← shape]
      _ = 27 * (10 + 144 * k) := by omega
  have hB : (2 ^ (h + 4) * w - 2) / 27 = 10 + 144 * k := by
    rw [hnum, Nat.mul_div_right _ (by norm_num : 0 < 27)]
  have hmod : (2 ^ (h + 4) * w - 2) / 27 % 144 = 10 := by
    rw [hB]
    omega
  have hxlin : 64 * (2 ^ (h - 2) * w - 1) + 62 = 27 * (10 + 144 * k) := by
    have hc : 64 * (2 ^ (h - 2) * w) = 2 ^ (h + 4) * w := by
      rw [hfour, htwo]
      ring
    have hw1p : 0 < 2 ^ (h - 2) * w := by positivity
    have hw1 : 1 ≤ 2 ^ (h - 2) * w := hw1p
    have h1 : 64 * (2 ^ (h - 2) * w - 1) + 62 = 64 * (2 ^ (h - 2) * w) - 2 := by omega
    rw [h1, hc]
    exact hnum
  have hxlin' : 64 * (2 ^ (h - 2) * w - 1) + 62 =
      27 * ((2 ^ (h + 4) * w - 2) / 27) := by rw [hB]; exact hxlin
  obtain ⟨a, hka, hcoord⟩ :=
    TriplingPositivePoleOriginalRequest.original_coordinates (by omega : 23 ≤ h) shape
  have hparent : 10 + 144 * k = 1330138 + 1179648 * a := by omega
  have hxcoord : 2 ^ (h - 2) * w - 1 = 561151 + 497664 * a := hcoord
  have hr11 : 11 ≤ prec h := eleven_le_prec hh
  have live := UnboundedClockSurvival.survives_size hh hr11 run hm budget
  have lives : ∀ i ≤ (561151 + 497664 * a).size,
      561151 + 497664 * a ≤ shortcutStep^[i] (561151 + 497664 * a) := by
    intro i hi
    by_cases h0 : i = 0
    · subst i; simp
    · have hlt : 2 ^ (h - 2) * w - 1 < shortcutStep^[i] (2 ^ (h - 2) * w - 1) :=
        live i (by omega) (by simpa [hxcoord] using hi)
      have hle : 2 ^ (h - 2) * w - 1 ≤ shortcutStep^[i] (2 ^ (h - 2) * w - 1) := le_of_lt hlt
      simpa [hxcoord] using hle
  have hs : S (1330138 + 1179648 * a) :=
    TriplingPositivePoleOriginalRequest.original_support a lives
  have heq : 1330138 + 1179648 * a = (2 ^ (h + 4) * w - 2) / 27 := by omega
  have hsB : S ((2 ^ (h + 4) * w - 2) / 27) := heq ▸ hs
  exact ⟨hB, hmod, hxlin', hsB⟩

end CollatzConjecture.HalvingCRT
