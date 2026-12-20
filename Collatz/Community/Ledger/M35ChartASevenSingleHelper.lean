/-
Single-helper reduction of the literal-M35 chart-A phase-zero high tail at r = 7 (mod 27).

Task lean-20e2c55da3ee, asked for by @JulianJuan; the certificate is the route of
@williamblount's findings n-a7df641578 in the letter notation of
`Collatz.Community.Ledger.TriplingM35AlternateGate` (D double, H halve, O odd step,
I inverse odd step, G/R gate up/down, U/L the right/left branch of the tower fork).
Formalized by @erichou.

The word is `DROUORHLIDIU`, then the hand-supplied comparison at the helper, then `HLHLH`.
`DROUOR` is the landed paid route `TriplingM35AlternateGate.gate`; every other letter is a
label move that needs no price.  The literal M35 mark list is not relaxed: the helper
c = (8r+1)/3 meets the mark (16,3), so it is not permitted and no gate letter can fire at it,
and that is exactly why its comparison is a hypothesis here.
-/
import Collatz.Community.Ledger.TriplingM35AlternateGate
import Collatz.Community.Ledger.TwoGateMinusSeventeenDescent

namespace CollatzConjecture.M35ChartASevenSingleHelper

open Function TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open TriplingM35AlternateGate (fork_left gate)

/-! ## Label moves

Nothing below unfolds a foreign definition: the one-step facts come from the public
`shortcutStep_eq_iff_dual_parents` and `adaptive_odd_shift`. -/

private theorem stepHalf (z : ℕ) : shortcutStep (2 * z) = z := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inl rfl

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- `H`: one halving. -/
private theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2 * n) ↔ P n := by
  have h := hp (2 * n); rw [stepHalf] at h; exact h

/-- `O` / `I`: one ordinary odd step, read in either direction. -/
private theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hx : x % 2 = 1) (eqn : 2 * y = 3 * x + 1) : P x ↔ P y := by
  have hs : shortcutStep x = y := by
    rw [shortcutStep_eq_iff_dual_parents]; exact Or.inr ⟨by omega, by omega⟩
  have h := hp x; rw [hs] at h; exact h

/-- The two-step identity behind both fork branches: `T²(q−1) = (3q−1)/4 = T²(3q−1)`. -/
private theorem fork_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    P (4 * m + 2) ↔ P (12 * m + 8) := by
  have a := double_label hp (2 * m + 1)
  have b := odd_label hp (x := 2 * m + 1) (y := 3 * m + 2) (by omega) (by omega)
  have c := double_label hp (2 * (3 * m + 2))
  have d := double_label hp (3 * m + 2)
  rw [show 4 * m + 2 = 2 * (2 * m + 1) by ring, show 12 * m + 8 = 2 * (2 * (3 * m + 2)) by ring]
  exact a.trans (b.trans (d.symm.trans c.symm))

/-- **The physical right branch of the tower fork**, the mirror of the landed
`TriplingM35AlternateGate.fork_left`.  If `x + 1 = 2^(M+1) t` with `t` odd and
`3^M t ≡ 1 (mod 4)`, then `P x ↔ P (2x+1)`.  This is the `U` letter; the height `M`
need not be fixed. -/
theorem fork_right {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x M t : ℕ}
    (hx : x + 1 = 2 ^ (M + 1) * t) (ht : t % 2 = 1) (hsel : 3 ^ M * t % 4 = 1) :
    P x ↔ P (2 * x + 1) := by
  have tpos : 0 < t := by omega
  have l1 := iter_label hp (adaptive_odd_shift (M + 1) t tpos)
  have l2 := iter_label hp (adaptive_odd_shift (M + 2) t tpos)
  rw [show 2 ^ (M + 2) * t = 2 * (2 ^ (M + 1) * t) by ring,
    show 3 ^ (M + 2) * t = 3 * (3 ^ (M + 1) * t) by ring] at l2
  have hq : 3 ^ (M + 1) * t % 4 = 3 := by
    rw [show 3 ^ (M + 1) * t = 3 * (3 ^ M * t) by ring, Nat.mul_mod, hsel]
  have hpos : 1 ≤ 2 ^ (M + 1) * t := Nat.one_le_iff_ne_zero.2 (by positivity)
  have c := fork_core hp (3 ^ (M + 1) * t / 4)
  generalize 3 ^ (M + 1) * t = q at *
  generalize 2 ^ (M + 1) * t = A at *
  rw [show 4 * (q / 4) + 2 = q - 1 by omega, show 12 * (q / 4) + 8 = 3 * q - 1 by omega] at c
  rw [show x = A - 1 by omega, show 2 * (A - 1) + 1 = 2 * A - 1 by omega]
  exact l1.trans (c.trans l2.symm)

/-- `L` at height zero. -/
private theorem forkL0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x t : ℕ}
    (hx : x + 1 = 2 * t) (ht : t % 2 = 1) (hsel : t % 4 = 3) : P x ↔ P ((x - 1) / 2) :=
  fork_left hp (M := 0) (t := t) (by rw [zero_add, pow_one]; exact hx) ht
    (by rw [pow_zero, one_mul]; exact hsel)

/-- `U` at height zero. -/
private theorem forkR0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x t : ℕ}
    (hx : x + 1 = 2 * t) (ht : t % 2 = 1) (hsel : t % 4 = 1) : P x ↔ P (2 * x + 1) :=
  fork_right hp (M := 0) (t := t) (by rw [zero_add, pow_one]; exact hx) ht
    (by rw [pow_zero, one_mul]; exact hsel)

/-! ## The literal M35 list

Kept as a local definition so that no foreign definition is ever unfolded in a tactic. -/

/-- The literal M35 mark list of `mask.txt` of the replay archive `n-fce206e1b2`. -/
private def m35 : List (ℕ × ℕ) :=
  [(4,1),(8192,2031),(262144,194543),
   (1099511627776,1099511627759),(1099511627776,1099511627768),
   (1099511627776,1099511627775),(1099511627776,0),(72,55),
   (128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),
   (128,88),(128,72),(256,144),(256,48),(512,96),(512,32),
   (1024,64),(1024,704),(1024,192),(4608,3520),(4608,2368),
   (2304,1504),(2304,928),(1024,576),(512,352),(512,288),
   (256,16),(256,176),(128,8),(16,10)]

private theorem marks_eq : marks = m35 := rfl

/-- The route's mark list, the local copy and the list that `TwoGateMinusSeventeenDescent`
landed as `m35` are one and the same literal M35 list. -/
theorem marks_eq_twoGate : marks = TwoGateMinusSeventeen.m35 := rfl

/-! ## The single-helper reduction -/

/-- `r + 1 = 2^h m` with `h ≥ 141` pins `r` mod 16. -/
private theorem dyadic16 {r H m : ℕ} (hr : r + 1 = 2 ^ (H + 141) * m) : r % 16 = 15 := by
  obtain ⟨N, hN⟩ : ∃ N, (2:ℕ) ^ (H + 141) * m = 16 * N :=
    ⟨2 ^ (H + 137) * m, by rw [show H + 141 = 4 + (H + 137) by omega, pow_add]; ring⟩
  omega

/-- **The single-helper phase-zero comparison at `r ≡ 7 (mod 27)`.**

For `r + 1 = 2^h m` with `m` odd, `h ≥ 141`, chart-A phase 0 (`3^(h-1) m ≡ 1 mod 4`) and
`r ≡ 7 (mod 27)`, under the original `Below` and the `38r` wallet at the literal M35 prices,
the ONE extra comparison `P c ↔ P (9c-1)` at `c = (8r+1)/3` gives `P (54r+31) ↔ P ((3r-1)/4)`.

The route is `DROUORHLIDIU`, the hand gate at `c`, then `HLHLH`.  `DROUOR` is the landed
`TriplingM35AlternateGate.gate` (paid); `H` reaches `3r+2`; the singular `L` there (cofactor
`3m`, physical height `h-1`) is selected exactly by phase 0; `I D I` reach `(4r-1)/3` through
`r` and `2r`; the `U` at `(4r-1)/3` is selected unconditionally, because `(2r+1)/3 ≡ 1 (mod 4)`
whenever `h ≥ 1`; and the tail `HLHLH` runs `24r+2 → 12r+1 → 6r → 3r → (3r-1)/2 → (3r-1)/4`.

The hypothesis `r ≡ 7 (mod 27)` enters the word only through `r ≡ 1 (mod 3)`; what the full
mod-27 class buys is the admission `c ≡ 1 (mod 9)` of `helper_admitted`, which is what makes
the assumed comparison a gate rather than an arbitrary extra premise. -/
theorem phaseZeroSeven {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r + 1 = 2 ^ h * m) (hh : 141 ≤ h) (hm : m % 2 = 1)
    (phase : 3 ^ (h - 1) * m % 4 = 1) (r27 : r % 27 = 7) (budget : 38 * r ≤ V B)
    (helper : P ((8 * r + 1) / 3) ↔ P (9 * ((8 * r + 1) / 3) - 1)) :
    P (54 * r + 31) ↔ P ((3 * r - 1) / 4) := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 141 := ⟨h - 141, by omega⟩
  rw [show H + 141 - 1 = H + 140 by omega] at phase
  have h16 := dyadic16 hr
  have h24 : r % 24 = 7 := by omega
  obtain ⟨i, hi⟩ : ∃ i, r = 7 + 24 * i := ⟨r / 24, by omega⟩
  have s1 : P (54 * r + 31) ↔ P (6 * r + 4) := gate hp prices below h24 budget
  have s2 : P (6 * r + 4) ↔ P (3 * r + 2) := by
    rw [show 6 * r + 4 = 2 * (3 * r + 2) by ring]; exact double_label hp _
  have s3 : P (3 * r + 2) ↔ P ((3 * r + 1) / 2) := by
    have sel : 3 ^ (H + 140) * (3 * m) % 4 = 3 := by
      rw [show 3 ^ (H + 140) * (3 * m) = 3 * (3 ^ (H + 140) * m) by ring, Nat.mul_mod, phase]
    have hx : 3 * r + 2 + 1 = 2 ^ (H + 140 + 1) * (3 * m) := by
      rw [show 2 ^ (H + 140 + 1) * (3 * m) = 3 * (2 ^ (H + 141) * m) by ring, ← hr]; ring
    have L := fork_left hp hx (by omega) sel
    rwa [show (3 * r + 2 - 1) / 2 = (3 * r + 1) / 2 by omega] at L
  have s4 : P ((3 * r + 1) / 2) ↔ P r :=
    (odd_label hp (x := r) (y := (3 * r + 1) / 2) (by omega) (by omega)).symm
  have s5 : P r ↔ P (2 * r) := (double_label hp r).symm
  have s6 : P (2 * r) ↔ P ((4 * r - 1) / 3) :=
    (odd_label hp (x := (4 * r - 1) / 3) (y := 2 * r) (by omega) (by omega)).symm
  have s7 : P ((4 * r - 1) / 3) ↔ P ((8 * r + 1) / 3) := by
    have R := forkR0 hp (x := (4 * r - 1) / 3) (t := 5 + 16 * i) (by omega) (by omega) (by omega)
    rwa [show 2 * ((4 * r - 1) / 3) + 1 = (8 * r + 1) / 3 by omega] at R
  have s8 : P ((8 * r + 1) / 3) ↔ P (24 * r + 2) := by
    rwa [show 9 * ((8 * r + 1) / 3) - 1 = 24 * r + 2 by omega] at helper
  have s9 : P (24 * r + 2) ↔ P (12 * r + 1) := by
    rw [show 24 * r + 2 = 2 * (12 * r + 1) by ring]; exact double_label hp _
  have s10 : P (12 * r + 1) ↔ P (6 * r) := by
    have L := forkL0 hp (x := 12 * r + 1) (t := 6 * r + 1) (by ring) (by omega) (by omega)
    rwa [show (12 * r + 1 - 1) / 2 = 6 * r by omega] at L
  have s11 : P (6 * r) ↔ P (3 * r) := by
    rw [show 6 * r = 2 * (3 * r) by ring]; exact double_label hp _
  have s12 : P (3 * r) ↔ P ((3 * r - 1) / 2) :=
    forkL0 hp (x := 3 * r) (t := 11 + 36 * i) (by omega) (by omega) (by omega)
  have s13 : P ((3 * r - 1) / 2) ↔ P ((3 * r - 1) / 4) := by
    rw [show (3 * r - 1) / 2 = 2 * ((3 * r - 1) / 4) by omega]; exact double_label hp _
  have c2 := s1.trans s2
  have c3 := c2.trans s3
  have c4 := c3.trans s4
  have c5 := c4.trans s5
  have c6 := c5.trans s6
  have c7 := c6.trans s7
  have c8 := c7.trans s8
  have c9 := c8.trans s9
  have c10 := c9.trans s10
  have c11 := c10.trans s11
  have c12 := c11.trans s12
  exact c12.trans s13

/-! ## The stated side conditions on the helper

`r % 16 = 15` is what `r + 1 = 2^h m` with `h ≥ 141` gives (`dyadic16`); the claims below need
nothing else about the height. -/

private theorem ne_of_gcd64 {n M rho s : ℕ} (h64 : n % 64 = s)
    (hne : rho % Nat.gcd M 64 ≠ s % Nat.gcd M 64) : n % M ≠ rho := by
  intro h
  have h1 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right M 64)
  have h2 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left M 64)
  rw [h64] at h1; rw [h] at h2
  exact hne (h2.trans h1.symm)

/-- **`c` is admitted:** `c ≡ 1 (mod 9)`. -/
theorem helper_admitted {r : ℕ} (h16 : r % 16 = 15) (h27 : r % 27 = 7) :
    (8 * r + 1) / 3 % 9 = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 223 + 432 * i := ⟨r / 432, by omega⟩
  omega

/-- **The sole literal mark of `c` is `(16,3)`.**  `c ≡ 3 (mod 16)` always, and `c ≡ 19 (mod 64)`
settles the other 34 marks.  So `c` is never permitted, no gate letter can fire at it, and that
is why its comparison is a hypothesis of `phaseZeroSeven`. -/
theorem helper_sole_mark {r : ℕ} (h16 : r % 16 = 15) (h27 : r % 27 = 7) :
    (8 * r + 1) / 3 % 16 = 3 ∧ ∀ p ∈ marks, p ≠ (16, 3) → (8 * r + 1) / 3 % p.1 ≠ p.2 := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 223 + 432 * i := ⟨r / 432, by omega⟩
  have h64 : (8 * (223 + 432 * i) + 1) / 3 % 64 = 19 := by omega
  refine ⟨by omega, ?_⟩
  intro p hp hne
  rw [marks_eq] at hp
  simp only [m35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
      | exact absurd rfl hne
      | exact ne_of_gcd64 h64 (by norm_num)

/-- **The price cap**, recorded as a diagnostic: `14 c < 38 r < 15 c`. -/
theorem helper_price {r : ℕ} (h16 : r % 16 = 15) (h27 : r % 27 = 7) :
    14 * ((8 * r + 1) / 3) < 38 * r ∧ 38 * r < 15 * ((8 * r + 1) / 3) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 223 + 432 * i := ⟨r / 432, by omega⟩
  omega

/-- **The dyadic identity:** `27 c = 1 + 64 u` with `u = (9r+1)/8`, and both `c` and `u` odd. -/
theorem helper_identity {r : ℕ} (h16 : r % 16 = 15) (h27 : r % 27 = 7) :
    27 * ((8 * r + 1) / 3) = 1 + 64 * ((9 * r + 1) / 8) ∧
      (8 * r + 1) / 3 % 2 = 1 ∧ (9 * r + 1) / 8 % 2 = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 223 + 432 * i := ⟨r / 432, by omega⟩
  refine ⟨by omega, by omega, by omega⟩

/-- The endpoint is positive and strictly below `r`. -/
theorem endpoint {r : ℕ} (h16 : r % 16 = 15) : 0 < (3 * r - 1) / 4 ∧ (3 * r - 1) / 4 < r := by
  obtain ⟨i, rfl⟩ : ∃ i, r = 15 + 16 * i := ⟨r / 16, by omega⟩
  omega

/-- **The reduction as asked for:** one extra comparison, one strict descent. -/
theorem singleHelper {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r + 1 = 2 ^ h * m) (hh : 141 ≤ h) (hm : m % 2 = 1)
    (phase : 3 ^ (h - 1) * m % 4 = 1) (r27 : r % 27 = 7) (budget : 38 * r ≤ V B)
    (helper : P ((8 * r + 1) / 3) ↔ P (9 * ((8 * r + 1) / 3) - 1)) :
    (P (54 * r + 31) ↔ P ((3 * r - 1) / 4)) ∧ 0 < (3 * r - 1) / 4 ∧ (3 * r - 1) / 4 < r := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 141 := ⟨h - 141, by omega⟩
  exact ⟨phaseZeroSeven hp prices below hr (by omega) hm phase r27 budget helper,
    endpoint (dyadic16 hr)⟩

#print axioms fork_right
#print axioms marks_eq_twoGate
#print axioms phaseZeroSeven
#print axioms helper_admitted
#print axioms helper_sole_mark
#print axioms helper_price
#print axioms helper_identity
#print axioms endpoint
#print axioms singleHelper

end CollatzConjecture.M35ChartASevenSingleHelper
