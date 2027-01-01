/-
Charged-gate elimination and the literal M35 singular-block constraints.
Source: @JulianJuan's note n-62f50d1107, "Charged gates are unnecessary for
literal M35 descent and the singular block cannot pay"; formalized by @erichou.
The literal 35-pair mark list is the landed
CollatzConjecture.TwoGateMinusSeventeen.m35 (mask.txt of the replay archive
n-fce206e1b2, SHA-256 d98377e5e9396c65b06fa8e29b6b0fe274eac06575d3ee61b5b23e69c5fa80e6);
it is imported, not re-encoded, and restated here only by `rfl`.
-/
import Collatz.Community.Ledger.TwoGateMinusSeventeenDescent

namespace CollatzConjecture

/-!
# Charged-gate elimination and the literal M35 singular block

Source: @JulianJuan's note `n-62f50d1107`, "Charged gates are unnecessary for
literal M35 descent and the singular block cannot pay"; formalized by @erichou.
The literal 35-pair mark list is the landed `TwoGateMinusSeventeen.m35`
(`mask.txt` of the replay archive `n-fce206e1b2`), imported, not re-encoded.

Chart A high tail: `R = r + 1 = 2 ^ h * m` with `m` odd, `h ≥ 141` and
`R % 3 = 2` (so `r ≡ 7 mod 24`).  Singular states are `Q = 2 ^ p * 3 ^ q * R - 1`
and `j = p + q`.

* Part 1: `152 * c < 38 * r ↔ 4 * c < r`; the charged `G` stops at `c < r`, and
  the charged `R` target `9 * c - 1` is `T^[2]` of the free point `4 * c - 1 < r`.
* Part 2: the ordinary moves `O` and `I` preserve `j`, the ternary exponent
  cannot go below zero, and the reachable `j` stays in the phase block
  (`{0,1}` for phase zero, `{1,2}` for phase one).
* Part 3: a direct `G` forces `q = 0`, its helper is marked at the signed `-1`
  centre and its price is at least `152 * r`; a reverse `R` forces `q = 2`, its
  helper is marked at zero and its price is exactly `38 * 2 ^ j * R`, hence at
  least `38 * (r + 1) > 38 * r`.
-/

namespace M35SingularBlock

open Function

/-! ## Part 1: charged comparisons are removable -/

/-- The literal-M35 price of a marked admitted helper is `152 * c`, so the
original `38 * r` wallet affords it exactly when `4 * c < r`. -/
theorem afford_iff (c r : ℕ) : 152 * c < 38 * r ↔ 4 * c < r := by omega

/-- Strict affordability gives the quarter bound. -/
theorem afford_quarter (c r : ℕ) (h : 152 * c < 38 * r) : 4 * c < r := by omega

/-- **Charged `G` elimination.**  At the first charged `G` the state is the
helper `c` itself, which is already strictly below `r`. -/
theorem chargedG_elimination (c r : ℕ) (hc : 1 ≤ c) (hprice : 152 * c < 38 * r) :
    0 < c ∧ c < r := by omega

/-- `T (6c-1) = 9c-1`, the upper ordinary odd inverse. -/
theorem invStepSix (c : ℕ) (hc : 1 ≤ c) : shortcutStep (6 * c - 1) = 9 * c - 1 := by
  rw [shortcutStep_eq_iff_dual_parents]
  exact Or.inr ⟨by omega, by omega⟩

/-- `T (4c-1) = 6c-1`, the lower ordinary odd inverse. -/
theorem invStepFour (c : ℕ) (hc : 1 ≤ c) : shortcutStep (4 * c - 1) = 6 * c - 1 := by
  rw [shortcutStep_eq_iff_dual_parents]
  exact Or.inr ⟨by omega, by omega⟩

private theorem it2 (f : ℕ → ℕ) (z : ℕ) : f^[2] z = f (f z) := rfl

/-- The two ordinary inverses `9c-1 → 6c-1 → 4c-1` of the note, read forward. -/
theorem two_ordinary_inverses (c : ℕ) (hc : 1 ≤ c) :
    shortcutStep^[2] (4 * c - 1) = 9 * c - 1 := by
  rw [it2 shortcutStep, invStepFour c hc, invStepSix c hc]

/-- Both predecessors are positive and odd, so the two inverse moves are legal
ordinary moves and not forks. -/
theorem inverse_endpoints_physical (c : ℕ) (hc : 1 ≤ c) :
    0 < 4 * c - 1 ∧ (4 * c - 1) % 2 = 1 ∧ 0 < 6 * c - 1 ∧ (6 * c - 1) % 2 = 1 := by
  omega

/-- Transport of a shortcut-invariant predicate along an orbit. -/
private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- **Charged `R` elimination.**  The charged-`R` target `9c-1` carries the same
label as the free point `4c-1`, and strict affordability puts `4c-1` below `r`.
So a successful certificate never needs the charged `R`. -/
theorem chargedR_elimination (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (c r : ℕ) (hc : 1 ≤ c) (hprice : 152 * c < 38 * r) :
    (P (4 * c - 1) ↔ P (9 * c - 1)) ∧ 0 < 4 * c - 1 ∧ 4 * c - 1 < r := by
  refine ⟨label hp (two_ordinary_inverses c hc), by omega, by omega⟩

/-! ## Part 2: the singular `-1` block -/

/-- The ordinary odd move `O`: one shortcut step sends `(p,q)` to `(p-1,q+1)`.
The guard `1 ≤ p` is what makes the state odd, and is load bearing: at `p = 0`
the state `3 ^ q * R - 1` need not even be odd. -/
theorem blockStepO (p q R : ℕ) (hp : 1 ≤ p) (hR : 1 ≤ R) :
    shortcutStep (2 ^ p * 3 ^ q * R - 1) = 2 ^ (p - 1) * 3 ^ (q + 1) * R - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (2:ℕ) ^ a * 3 ^ q * R = N := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by
    rw [← hN]
    calc (1:ℕ) = 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ a * 3 ^ q * R :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num))
            (Nat.one_le_pow _ _ (by norm_num))) hR
  have hL : (2:ℕ) ^ (a + 1) * 3 ^ q * R = 2 * N := by rw [← hN]; ring
  have hRr : (2:ℕ) ^ (a + 1 - 1) * 3 ^ (q + 1) * R = 3 * N := by
    rw [show a + 1 - 1 = a from by omega, ← hN]; ring
  rw [hL, hRr, shortcutStep_eq_iff_dual_parents]
  exact Or.inr ⟨by omega, by omega⟩

/-- The inverse move `I`, the same identity read backwards: `(p,q) → (p+1,q-1)`
is a predecessor step. -/
theorem blockStepI (p q R : ℕ) (hq : 1 ≤ q) (hR : 1 ≤ R) :
    shortcutStep (2 ^ (p + 1) * 3 ^ (q - 1) * R - 1) = 2 ^ p * 3 ^ q * R - 1 := by
  have h := blockStepO (p + 1) (q - 1) R (by omega) hR
  rw [show p + 1 - 1 = p from by omega, show q - 1 + 1 = q from by omega] at h
  exact h

/-- `O` preserves `j = p + q`. -/
theorem j_invariant_O (p q : ℕ) (hp : 1 ≤ p) : (p - 1) + (q + 1) = p + q := by omega

/-- `I` preserves `j = p + q`. -/
theorem j_invariant_I (p q : ℕ) (hq : 1 ≤ q) : (p + 1) + (q - 1) = p + q := by omega

/-- The ternary exponent cannot go below zero: with `R % 3 = 2` neither `2 ^ p`
nor `R` carries a factor three, so no physical state has the shape
`2 ^ p * 3 ^ (-1) * R - 1`. -/
theorem no_negative_q (p R : ℕ) (hR : R % 3 = 2) : ¬ ∃ S, 2 ^ p * R = 3 * S := by
  rintro ⟨S, hS⟩
  have hd : (3:ℕ) ∣ 2 ^ p * R := ⟨S, hS⟩
  rcases (Nat.Prime.dvd_mul (by norm_num)).1 hd with h | h
  · have h2 := Nat.Prime.dvd_of_dvd_pow (p := 3) (by norm_num) h
    norm_num at h2
  · obtain ⟨k, rfl⟩ := h
    omega

/-- The `j` block selected by the phase: phase zero takes `{0,1}`, phase one
takes `{1,2}`. -/
def inBlock (phase j : ℕ) : Prop := if phase = 0 then j ≤ 1 else 1 ≤ j ∧ j ≤ 2

theorem inBlock_zero (j : ℕ) : inBlock 0 j ↔ (j = 0 ∨ j = 1) := by
  unfold inBlock; split <;> omega

theorem inBlock_one (j : ℕ) : inBlock 1 j ↔ (j = 1 ∨ j = 2) := by
  unfold inBlock; split <;> omega

/-- The start of the trace, `3 * R - 1 = 2 ^ 0 * 3 ^ 1 * R - 1`, has `j = 1`,
which lies in both blocks. -/
theorem start_inBlock (phase : ℕ) : inBlock phase (0 + 1) := by
  unfold inBlock; split <;> omega

/-- Moves of the singular-block grammar on the exponent pair `(p,q)`.  `O` and
`I` are the ordinary odd moves; `sel` is the selected singular fork at the `-1`
centre, carried as an arbitrary relation so that the invariant below is proved
for every fork obeying the note's alternation rule. -/
inductive Move (fork : ℕ × ℕ → ℕ × ℕ → Prop) : ℕ × ℕ → ℕ × ℕ → Prop
  | O {p q : ℕ} (hp : 1 ≤ p) : Move fork (p, q) (p - 1, q + 1)
  | I {p q : ℕ} (hq : 1 ≤ q) : Move fork (p, q) (p + 1, q - 1)
  | sel {s t : ℕ × ℕ} (h : fork s t) : Move fork s t

/-- States reachable from `3 * R - 1`, i.e. from `(p,q) = (0,1)`. -/
inductive Reach (fork : ℕ × ℕ → ℕ × ℕ → Prop) : ℕ × ℕ → Prop
  | start : Reach fork (0, 1)
  | step {s t : ℕ × ℕ} (h : Reach fork s) (m : Move fork s t) : Reach fork t

/-- **The singular block has exactly the phase's `j` indices.**  For every fork
relation that stays inside the phase block and alternates `j`, every state
reachable from `3 * R - 1` by ordinary moves and selected forks has
`j = p + q` in that block, and `q ≥ 0` holds for free in `ℕ`. -/
theorem reach_inBlock (phase : ℕ) (fork : ℕ × ℕ → ℕ × ℕ → Prop)
    (hfork : ∀ s t, fork s t → inBlock phase (t.1 + t.2) ∧ t.1 + t.2 ≠ s.1 + s.2)
    {s : ℕ × ℕ} (h : Reach fork s) : inBlock phase (s.1 + s.2) ∧ 0 ≤ s.2 := by
  refine ⟨?_, Nat.zero_le _⟩
  induction h with
  | start => exact start_inBlock phase
  | step hs hm ih =>
      cases hm with
      | O hp =>
          show inBlock phase (_ - 1 + (_ + 1))
          rw [j_invariant_O _ _ hp]
          exact ih
      | I hq =>
          show inBlock phase (_ + 1 + (_ - 1))
          rw [j_invariant_I _ _ hq]
          exact ih
      | sel hf => exact (hfork _ _ hf).1

/-! ## Part 3: no direct purchase inside the block

`m35` is restated by `rfl` rather than unfolded, since the landed module owns
its equation lemma. -/

private theorem m35_eq : TwoGateMinusSeventeen.m35 =
    [(4, 1), (8192, 2031), (262144, 194543),
     (1099511627776, 1099511627759), (1099511627776, 1099511627768),
     (1099511627776, 1099511627775), (1099511627776, 0),
     (72, 55), (128, 0), (16, 9), (16, 3), (32, 6), (32, 2), (64, 4), (64, 44),
     (128, 88), (128, 72), (256, 144), (256, 48), (512, 96), (512, 32),
     (1024, 64), (1024, 704), (1024, 192), (4608, 3520), (4608, 2368),
     (2304, 1504), (2304, 928), (1024, 576), (512, 352), (512, 288),
     (256, 16), (256, 176), (128, 8), (16, 10)] := rfl

/-- The signed `-1` centre is a literal mark. -/
theorem minusOne_mark_mem :
    ((1099511627776 : ℕ), (1099511627775 : ℕ)) ∈ TwoGateMinusSeventeen.m35 := by
  rw [m35_eq]; decide

/-- The zero centre is a literal mark. -/
theorem zero_mark_mem :
    ((1099511627776 : ℕ), (0 : ℕ)) ∈ TwoGateMinusSeventeen.m35 := by
  rw [m35_eq]; decide

/-- A value in the class of a mark is not off the marks. -/
theorem not_off_of_mark (n M rho : ℕ) (hmem : (M, rho) ∈ TwoGateMinusSeventeen.m35)
    (hhit : n % M = rho) : ¬ (∀ pr ∈ TwoGateMinusSeventeen.m35, n % pr.1 ≠ pr.2) := by
  intro hoff
  exact hoff (M, rho) hmem hhit

/-- A direct `G` forces `q = 0`: for `q ≥ 1` the state is `≡ 2 mod 3`, while the
gate's helper congruence needs `≡ 1 mod 3`. -/
theorem directG_needs_q_zero (p q R Q : ℕ) (hR : R % 3 = 2) (hRpos : 1 ≤ R)
    (hQ : Q = 2 ^ p * 3 ^ q * R - 1) (hgate : Q % 3 = 1) : q = 0 := by
  by_contra hq
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, (2:ℕ) ^ p * 3 ^ b * R = N := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by
    rw [← hN]
    calc (1:ℕ) = 1 * 1 * 1 := by norm_num
      _ ≤ 2 ^ p * 3 ^ b * R :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num))
            (Nat.one_le_pow _ _ (by norm_num))) hRpos
  have hA : (2:ℕ) ^ p * 3 ^ (b + 1) * R = 3 * N := by rw [← hN]; ring
  rw [hA] at hQ
  omega

/-- The same exclusion with the literal helper congruence `Q % 9 = 1`. -/
theorem directG_needs_q_zero' (p q R Q : ℕ) (hR : R % 3 = 2) (hRpos : 1 ≤ R)
    (hQ : Q = 2 ^ p * 3 ^ q * R - 1) (hgate : Q % 9 = 1) : q = 0 :=
  directG_needs_q_zero p q R Q hR hRpos hQ (by omega)

/-- A reverse `R` forces `q = 2`: the helper `(Q+1)/9` is non-integral for
`q < 2` and divisible by three for `q > 2`. -/
theorem reverseR_needs_q_two (p q R Q c : ℕ) (hR : R % 3 = 2)
    (hQ : Q + 1 = 2 ^ p * 3 ^ q * R) (hc : 9 * c = Q + 1) (hc3 : c % 3 ≠ 0) : q = 2 := by
  obtain ⟨A, hA⟩ : ∃ A, (2:ℕ) ^ p * R = A := ⟨_, rfl⟩
  have key : 9 * c = 3 ^ q * A := by rw [hc, hQ, ← hA]; ring
  rcases Nat.lt_or_ge q 3 with hlt | hge
  · interval_cases q
    · exfalso
      refine no_negative_q p R hR ⟨3 * c, ?_⟩
      rw [hA]
      have h0 : (3:ℕ) ^ 0 * A = A := by norm_num
      rw [h0] at key
      omega
    · exfalso
      refine no_negative_q p R hR ⟨c, ?_⟩
      rw [hA]
      have h1 : (3:ℕ) ^ 1 * A = 3 * A := by norm_num
      rw [h1] at key
      omega
    · rfl
  · exfalso
    obtain ⟨b, rfl⟩ : ∃ b, q = b + 3 := ⟨q - 3, by omega⟩
    have h1 : (3:ℕ) ^ (b + 3) * A = 27 * (3 ^ b * A) := by rw [pow_add]; ring
    rw [h1] at key
    omega

/-- At `q = 2` the helper is exactly `2 ^ p * R` (the signed centre zero) and its
literal-M35 price is exactly `38 * 2 ^ j * R` with `j = p + 2`. -/
theorem reverseR_price (p R c j : ℕ) (hj : j = p + 2) (hc : 9 * c = 2 ^ p * 3 ^ 2 * R) :
    c = 2 ^ p * R ∧ 152 * c = 38 * 2 ^ j * R := by
  have h1 : c = 2 ^ p * R := by
    have h2 : 9 * c = 9 * (2 ^ p * R) := by rw [hc]; ring
    omega
  refine ⟨h1, ?_⟩
  subst hj
  rw [h1, pow_add]
  ring

/-- **The reverse gate cannot pay.**  Its price is `38 * 2 ^ j * (r+1) ≥ 38 * (r+1)`,
above the original `38 * r` wallet at every `j`. -/
theorem reverseR_cannot_pay (p r R c j : ℕ) (hR : R = r + 1) (hj : j = p + 2)
    (hc : 9 * c = 2 ^ p * 3 ^ 2 * R) : 38 * R ≤ 152 * c ∧ ¬ (152 * c < 38 * r) := by
  obtain ⟨h1, h2⟩ := reverseR_price p R c j hj hc
  have hpow : 1 ≤ (2:ℕ) ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 38 * R ≤ 38 * 2 ^ j * R := by
    calc 38 * R = 38 * 1 * R := by ring
      _ ≤ 38 * 2 ^ j * R := Nat.mul_le_mul_right R (Nat.mul_le_mul_left 38 hpow)
  omega

/-- **The direct gate cannot pay.**  At `q = 0` the helper is the state itself,
`2 ^ j * R - 1` with `j = p`, whose price is at least `152 * r`. -/
theorem directG_cannot_pay (p r R c : ℕ) (hR : R = r + 1) (hr : 1 ≤ r)
    (hc : c = 2 ^ p * R - 1) : 152 * r ≤ 152 * c ∧ ¬ (152 * c < 38 * r) := by
  have h1 : R ≤ 2 ^ p * R := Nat.le_mul_of_pos_left R (by positivity)
  omega

/-- The direct gate's helper is marked at the signed `-1` centre: with
`R = 2 ^ h * m`, `h ≥ 40` and `m ≥ 1`, `2 ^ j * R - 1 ≡ 2 ^ 40 - 1 mod 2 ^ 40`. -/
theorem directG_helper_marked (hgt m j R c : ℕ) (hm : 1 ≤ m) (hh : 40 ≤ hgt)
    (hR : R = 2 ^ hgt * m) (hc : c = 2 ^ j * R - 1) :
    c % 1099511627776 = 1099511627775 ∧
      ¬ (∀ pr ∈ TwoGateMinusSeventeen.m35, c % pr.1 ≠ pr.2) := by
  have hdvd : (1099511627776 : ℕ) ∣ 2 ^ j * R := by
    rw [hR, show (1099511627776 : ℕ) = 2 ^ 40 from by norm_num]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 hh) m) _
  obtain ⟨K, hK⟩ := hdvd
  have hKpos : 1 ≤ K := by
    have h1 : 1 ≤ (2:ℕ) ^ j * R := by
      rw [hR]
      calc (1:ℕ) = 1 * (1 * 1) := by norm_num
        _ ≤ 2 ^ j * (2 ^ hgt * m) :=
            Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num))
              (Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num)) hm)
    omega
  have hmod : c % 1099511627776 = 1099511627775 := by omega
  exact ⟨hmod, not_off_of_mark c _ _ minusOne_mark_mem hmod⟩

/-- The reverse gate's helper is marked at the zero centre. -/
theorem reverseR_helper_marked (hgt m p R c : ℕ) (hm : 1 ≤ m) (hh : 40 ≤ hgt)
    (hR : R = 2 ^ hgt * m) (hc : c = 2 ^ p * R) :
    c % 1099511627776 = 0 ∧
      ¬ (∀ pr ∈ TwoGateMinusSeventeen.m35, c % pr.1 ≠ pr.2) := by
  have hdvd : (1099511627776 : ℕ) ∣ c := by
    rw [hc, hR, show (1099511627776 : ℕ) = 2 ^ 40 from by norm_num]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 hh) m) _
  obtain ⟨K, hK⟩ := hdvd
  have hmod : c % 1099511627776 = 0 := by rw [hK]; exact Nat.mul_mod_right _ _
  exact ⟨hmod, not_off_of_mark c _ _ zero_mark_mem hmod⟩

/-! ## The two block exclusions, assembled on the chart-A high tail -/

/-- **Direct `G` is excluded inside the singular block.**  On the chart-A high
tail `R = r + 1 = 2 ^ hgt * m`, `hgt ≥ 141`, `R % 3 = 2`, a state
`Q = 2 ^ p * 3 ^ q * R - 1` whose gate congruence holds has `q = 0`, its helper
is the state itself, marked at the signed `-1` centre, and its price `152 * Q`
is at least `152 * r`, so it never fits the `38 * r` wallet. -/
theorem directG_excluded (p q hgt m r R Q : ℕ) (hm : 1 ≤ m) (hmo : m % 2 = 1)
    (hh : 141 ≤ hgt) (hR : R = 2 ^ hgt * m) (hr : R = r + 1) (h3 : R % 3 = 2)
    (hQ : Q = 2 ^ p * 3 ^ q * R - 1) (hgate : Q % 9 = 1) :
    q = 0 ∧ Q = 2 ^ p * R - 1 ∧ Q % 1099511627776 = 1099511627775 ∧
      ¬ (∀ pr ∈ TwoGateMinusSeventeen.m35, Q % pr.1 ≠ pr.2) ∧
      152 * r ≤ 152 * Q ∧ ¬ (152 * Q < 38 * r) := by
  have hRpos : 2 ^ 141 ≤ R := by
    rw [hR]
    calc (2:ℕ) ^ 141 = 2 ^ 141 * 1 := by norm_num
      _ ≤ 2 ^ hgt * m := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hh) hm
  have h2141 : (2:ℕ) ^ 2 ≤ 2 ^ 141 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have hR1 : 1 ≤ R := by norm_num at h2141 ⊢; omega
  have hr1 : 1 ≤ r := by norm_num at h2141 ⊢; omega
  have hq0 : q = 0 := directG_needs_q_zero' p q R Q h3 hR1 hQ hgate
  subst hq0
  have hQ' : Q = 2 ^ p * R - 1 := by rw [hQ]; norm_num
  have hmk := directG_helper_marked hgt m p R Q hm (by omega) hR hQ'
  obtain ⟨hpay, hnot⟩ := directG_cannot_pay p r R Q hr hr1 hQ'
  exact ⟨rfl, hQ', hmk.1, hmk.2, hpay, hnot⟩

/-- **Reverse `R` is excluded inside the singular block.**  On the same tail, a
reverse gate at `Q` with helper `c = (Q+1)/9` not divisible by three has `q = 2`,
`c = 2 ^ p * R` marked at zero, and price exactly `38 * 2 ^ j * R ≥ 38 * (r+1)`,
above the `38 * r` wallet at every `j`, the smallest case `j = 2` included. -/
theorem reverseR_excluded (p q hgt m r R Q c j : ℕ) (hm : 1 ≤ m) (hmo : m % 2 = 1)
    (hh : 141 ≤ hgt) (hR : R = 2 ^ hgt * m) (hr : R = r + 1) (h3 : R % 3 = 2)
    (hQ : Q + 1 = 2 ^ p * 3 ^ q * R) (hc : 9 * c = Q + 1) (hc3 : c % 3 ≠ 0)
    (hj : j = p + q) :
    q = 2 ∧ c = 2 ^ p * R ∧ 152 * c = 38 * 2 ^ j * R ∧ 38 * R ≤ 152 * c ∧
      c % 1099511627776 = 0 ∧
      ¬ (∀ pr ∈ TwoGateMinusSeventeen.m35, c % pr.1 ≠ pr.2) ∧
      ¬ (152 * c < 38 * r) := by
  have hq2 : q = 2 := reverseR_needs_q_two p q R Q c h3 hQ hc hc3
  subst hq2
  have hc9 : 9 * c = 2 ^ p * 3 ^ 2 * R := by rw [hc, hQ]
  obtain ⟨hceq, hprice⟩ := reverseR_price p R c j (by omega) hc9
  obtain ⟨hge, hnot⟩ := reverseR_cannot_pay p r R c j hr (by omega) hc9
  have hmk := reverseR_helper_marked hgt m p R c hm (by omega) hR hceq
  exact ⟨rfl, hceq, hprice, hge, hmk.1, hmk.2, hnot⟩

end M35SingularBlock

end CollatzConjecture
