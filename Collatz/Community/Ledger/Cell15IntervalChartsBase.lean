import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper
import Collatz.Community.Ledger.Row314MiddleCrossed1532Cut
import Collatz.Community.Ledger.OriginalEvenIntervalPrice
import Collatz.Community.Ledger.Row314GlobalLinearPrice

/-!
# Original-budget interval charts on the last two cell-15 classes (c15c, c15e) at `L = 2^78`

Part lean-1e8a0a7dc279 (construction of n-faf3f60e66). For both weights
`Row314MiddleFootprints.weight (2^78)` and `Row314ShieldFloor.joint (2^78)` and every `j`, on an
explicit infinite affine subprogression of each of the two remaining `Kept` rays
`B_c(k) = Original54Crossed.B 15 (322609177229 + 892616806656 k)` and
`B_e(k) = Original54Crossed.B 15 (699858423 + 967458816 k)`, the unchanged `Below` at `B` pays
`Q P B` for every shortcut-invariant `P`.

Route: `P B ↔ P F` along `T^(p+2n) B = F` (anchor to 1, then `n` laps of `1 → 2 → 1`),
`P F ↔ P G` by `Row314GlobalLinearPrice.compare` on row 10 at the exact coefficient
`OriginalEvenIntervalPrice.rate` (`< 2^1803 / 196609`), and `P G ↔ P (9B-1)` along
`T^(r+s) G = 9B-1` (`r` odd steps, then the steering word). The caller fee is `≥ 2^65`
(`Row314MiddleCrossed2533.caller_fee`, `Row314MiddleFull19.joint_caller_fee`; `Floor` is excluded by
`Row314MiddleCrossed1532Cut.floor15`). Both endpoints satisfy `2^1738 * F ≤ B`, `2^1738 * G ≤ B`.

The parameters are recomputed with the bound `rate * 196609 < 2^1803` (not the exact coefficient),
so `n` and `r` differ slightly from the table in the note; `p, g` agree (425/228 and 240/117).
-/
namespace CollatzConjecture.Cell15IntervalCharts
open ThreeLowPairRank (Q)
open Original54Crossed (B)

set_option exponentiation.threshold 20000
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- `r` consecutive odd shortcut steps. -/
theorem odd_run (r : ℕ) : ∀ w : ℕ, 0 < w → shortcutStep^[r] (2^r*w-1) = 3^r*w-1 := by
  induction r with
  | zero => intro w _; simp
  | succ r ih =>
    intro w hw
    rw [Function.iterate_succ_apply]
    have hx : 0 < 2^r*w := Nat.mul_pos (Nat.two_pow_pos r) hw
    have e1 : 2^(r+1)*w-1 = 2*(2^r*w)-1 := by rw [pow_succ]; ring_nf
    have step : shortcutStep (2^(r+1)*w-1) = 2^r*(3*w)-1 := by
      rw [e1, show 2^r*(3*w) = 3*(2^r*w) by ring]
      generalize 2^r*w = X at hx ⊢
      have odd : ¬ Even (2*X-1) := by rw [Nat.even_iff]; omega
      simp only [shortcutStep, odd, ite_false]
      omega
    rw [step, ih (3*w) (by omega), pow_succ]
    congr 1
    ring

/-- `n` laps of `1 → 2 → 1`. -/
theorem two_laps (Y : ℕ) : shortcutStep^[2] (1+4*Y) = 1+3*Y := by
  have o : ¬ Even (1+4*Y) := by rw [Nat.even_iff]; omega
  have ev : Even ((3*(1+4*Y)+1)/2) := by rw [Nat.even_iff]; omega
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, shortcutStep, o,
    ite_false, ev, ite_true]
  omega

theorem laps (n : ℕ) : ∀ X : ℕ, shortcutStep^[2*n] (1+4^n*X) = 1+3^n*X := by
  induction n with
  | zero => intro X; simp
  | succ n ih =>
    intro X
    rw [show 2*(n+1) = 2*n+2 by ring, Function.iterate_add_apply,
      show 1+4^(n+1)*X = 1+4*(4^n*X) by ring, two_laps, show 3*(4^n*X) = 4^n*(3*X) by ring,
      ih (3*X)]
    ring

theorem rate_bound :
    OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78) * 196609 < 2^1803 := by
  have h := OriginalEvenIntervalPrice.retained_magnitude.2
  rw [← pow_add] at h
  exact h

/-- One cell-15 caller with an interval chart is paid at any row-314 tariff with caller fee `≥ 2^65`. -/
theorem pay_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {fee : ℕ → ℕ} {q F G i k : ℕ}
    (hfee : 2^65 ≤ fee (B 15 q))
    (low : shortcutStep^[i] (B 15 q) = F) (up : shortcutStep^[k] G = 9*B 15 q-1)
    (Fp : 0 < F) (Gp : 0 < G) (Fb : 2^1738*F ≤ B 15 q) (Gb : 2^1738*G ≤ B 15 q)
    (below : TriplingAgreementBelowWith (Row314TariffBottom.weight Row314FootRank.high fee (2^78)) P
      (B 15 q)) : Q P (B 15 q) := by
  have five : B 15 q % 2304 = 2098 := by
    show (27154738 + 37748736*q) % 2304 = 2098; omega
  have live : ThreeRow224Price.Live (B 15 q) := by
    rw [show B 15 q = 2098 + 2304 * (B 15 q / 2304) by omega]; exact Original54CrossedRank.h2live _
  have hW : Row314TariffBottom.weight Row314FootRank.high fee (2^78) (B 15 q) = fee (B 15 q) * B 15 q := by
    change ThreeRow314Price.weight (2^78) fee (Row314TariffBottom.ceiling Row314FootRank.high) (B 15 q) = _
    exact ThreeRow314Price.at_open314 live (by omega)
  have pos : 0 < OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78) := by
    have h := OriginalEvenIntervalPrice.retained_magnitude.1
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    have h0' : OriginalEvenIntervalPrice.rate (2^640) (2^78) = 0 := h0
    rw [h0'] at h
    simp at h
  have Nb : 2^1738*max F G ≤ B 15 q := by
    rcases le_total F G with h | h
    · rw [max_eq_right h]; exact Gb
    · rw [max_eq_left h]; exact Fb
  have room : OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78)*(196609*max F G) ≤
      Row314TariffBottom.weight Row314FootRank.high fee (2^78) (B 15 q) := by
    rw [hW]
    calc OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78)*(196609*max F G)
        = (OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78)*196609)*max F G := by ring
      _ ≤ 2^1803*max F G := Nat.mul_le_mul_right _ rate_bound.le
      _ = 2^65*(2^1738*max F G) := by ring
      _ ≤ 2^65*B 15 q := Nat.mul_le_mul_left _ Nb
      _ ≤ fee (B 15 q) * B 15 q := Nat.mul_le_mul_right _ hfee
  have cmp : P F ↔ P G :=
    Row314GlobalLinearPrice.compare (W := Row314TariffBottom.weight Row314FootRank.high fee (2^78))
      (A := OriginalEvenIntervalPrice.rate Row314FootRank.high (2^78)) inv
      (fun k => (OriginalEvenIntervalPrice.price Row314FootRank.high (2^78) fee k).le)
      pos room below Fp (le_max_left F G) Gp (le_max_right F G)
  have a := OriginalGate54Contacts.labels inv i (B 15 q)
  have c := OriginalGate54Contacts.labels inv k G
  rw [low] at a
  rw [up] at c
  exact (a.trans cmp).trans c

/-- Both actual weights at `L = 2^78`. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q F G i k : ℕ}
    (low : shortcutStep^[i] (B 15 q) = F) (up : shortcutStep^[k] G = 9*B 15 q-1)
    (Fp : 0 < F) (Gp : 0 < G) (Fb : 2^1738*F ≤ B 15 q) (Gb : 2^1738*G ≤ B 15 q) :
    (TriplingAgreementBelowWith (Row314MiddleFootprints.weight (2^78)) P (B 15 q) → Q P (B 15 q)) ∧
    (TriplingAgreementBelowWith (Row314ShieldFloor.joint (2^78)) P (B 15 q) → Q P (B 15 q)) := by
  have five : B 15 q % 2304 = 2098 := by
    show (27154738 + 37748736*q) % 2304 = 2098; omega
  have nr := Row314MiddleCrossed2533.not_raised 15 q five
  have nf := Row314MiddleCrossed1532Cut.floor15 q
  exact ⟨pay_at inv (Row314MiddleCrossed2533.caller_fee five nr nf) low up Fp Gp Fb Gb,
    pay_at inv (Row314MiddleFull19.joint_caller_fee five nr nf) low up Fp Gp Fb Gb⟩

/-- Inverse steering letter: `T^(d+1) (R d x) = x` when `2^(d+1) x ≡ 1 mod 3`. -/
def R (d x : ℕ) : ℕ := (2^(d+1)*x-1)/3
def steer (ds : List ℕ) (x : ℕ) : ℕ := ds.foldl (fun y d => R d y) x

/-! ## Ray c15c: `B 15 (322609177229 + 892616806656 k)`, `k = 2^8469 (rho + 3^2989 j)` -/
end CollatzConjecture.Cell15IntervalCharts
