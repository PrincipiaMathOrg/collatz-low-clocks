/-
The literal M35 chart-A phase-one high-tail return at r ≡ 50797 mod 3^10.

Task lean-f60805d16260, asked for by @JulianJuan; word and cell published in
note n-02e20fb70d.  Formalized by @erichou.

The 35 marks are the landed `CollatzConjecture.TwoGateMinusSeventeen.m35`
(Collatz/Community/Ledger/TwoGateMinusSeventeenDescent.lean, check
94f1bd4aea694195a35c865d7403f1f9), which is mask.txt of the replay archive of
note n-fce206e1b2 (mask.txt SHA-256
bc300dfbb7fecf282d7ae9deace681d0f7508d5841f2f249c53caba5a1ec964a; the digest
d98377e5e9396c65b06fa8e29b6b0fe274eac06575d3ee61b5b23e69c5fa80e6 quoted
elsewhere is the digest of the whole archive).
-/
import Collatz.Community.Ledger.TwoGateMinusSeventeenDescent

namespace CollatzConjecture

/-!
# Literal M35, phase one, high tail: the 50797 mod 3^10 return

For every shortcut-invariant `P`, every `h ≥ 141`, every odd `u` and every `r`
with

* `r + 1 = 2 ^ h * u`              (so `h = v₂(r+1) ≥ 141`, and `r ≡ 7 mod 8`),
* `r % 59049 = 50797`              (so `r ≡ 1 mod 3`, hence `r ≡ 7 mod 24`),
* `3 ^ (h-1) * u % 4 = 3`          (physical phase 1),

the 68-letter word

  DROUORHIUDDDIDIIDGLHOHLHOOHOOHOOHOOHOUDDIDIDIUDIDIIDIIIIIUDIIIRHHHLH

carries `54r + 31` to the endpoint `y` with `2187 y = 2048 r + 1147`, and
`0 < y < r`.  It spends exactly four gate comparisons, at the four Free helpers

  12r + 7,   6r + 4,   (1024r + 722)/27,   (65536r + 54200)/2187,

which are the hypotheses `g₁ … g₄` of `return_50797`.  Each helper is `1 mod 9`,
is off all 35 literal M35 marks and is strictly below the original `38 r`
wallet; that is `free_cOne … free_cFour` and `budget`, so the word stays inside
the original parent purse.

## The letters

Six letters are the opcodes of the landed checker `stepForm`:
`D` doubling (`v ↦ 2v`), `H` halving, `O` one shortcut step at an odd value,
`I` one shortcut step read backwards, `G` the gate `v ↦ 9v - 1`, `R` the gate
read backwards.  The remaining two are the arms of the tower fork: for odd `v`
with `v + 1 = 2 ^ M t` and `t` odd,

* `3 ^ (M-1) t ≡ 3 mod 4` gives `P v ↔ P ((v-1)/2)`, letter `L`;
* otherwise `P v ↔ P (2v + 1)`, letter `U`.

`forkLower` and `forkUpper` below prove both arms from `adaptive_odd_shift`
alone, so no interval route is imported.  Seven of the eight fork letters are
decided by the exact 2-adic data of the running offset (`M = 1` six times,
`M = 5` once).  The eighth, letter 9, sits at the 2-adic limit point `v = 2r+1`,
where `M = h + 1` and `t = u`; there `3 ^ h u ≡ 1 mod 4` follows from the
physical phase, which is the one and only place the phase is consumed.

## Slack, stated out loud

The word pins `r` modulo `3 ^ 9`, not modulo `3 ^ 10`: shifting the cell by any
`3 ^ j` with `j ≤ 8` breaks the `mod 3`, `mod 9` or `mod 81` test of a letter
`I`, `G` or `R`, and shifting by `3 ^ 9` replays identically.  The published
class `r ≡ 50797 mod 59049` is the granularity of the partition of note
n-fce206e1b2, and it is kept verbatim here.  The height is likewise slack: the
word needs `h ≥ 39` (the largest mark modulus is `2 ^ 40`), and `h ≥ 141` is
what the row states and what the `38 r` prices were checked at.
-/

namespace LiteralM35PhaseOne50797

open Function

/-! ## One shortcut step

Both one-step lemmas come from the public `shortcutStep_eq_iff_dual_parents`, so
no definition is unfolded and no equation lemma of a foreign def is declared. -/

private theorem stepEven (n m : ℕ) (h : n = 2 * m) : shortcutStep n = m := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inl h

private theorem stepOdd (n a m : ℕ) (h : n = 2 * a + 1) (hm : m = 3 * a + 2) :
    shortcutStep n = m := by
  rw [shortcutStep_eq_iff_dual_parents]; exact Or.inr ⟨by omega, by omega⟩

variable {P : ℕ → Prop}

private theorem step1 (hp : ∀ n, P n ↔ P (shortcutStep n)) (x z : ℕ)
    (hs : shortcutStep x = z) : P x ↔ P z := (hp x).trans (by rw [hs])

private theorem label (hp : ∀ n, P n ↔ P (shortcutStep n)) {k x y : ℕ}
    (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Letters `D` and `H`. -/
private theorem dbl (hp : ∀ n, P n ↔ P (shortcutStep n)) (v m : ℕ) (h : v = 2 * m) :
    P v ↔ P m := step1 hp v m (stepEven v m h)

/-- Letters `O` and `I`. -/
private theorem odd1 (hp : ∀ n, P n ↔ P (shortcutStep n)) (v a m : ℕ)
    (h : v = 2 * a + 1) (hm : m = 3 * a + 2) : P v ↔ P m :=
  step1 hp v m (stepOdd v a m h hm)

/-! ## The tower fork

`fork_core` is the two-step identity `T² (q-1) = (3q-1)/4 = T² (3q-1)` for
`q ≡ 3 mod 4`, written at `q = 4s+3`.  No comparison is used. -/

private theorem fork_core (hp : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ) :
    P (4 * s + 2) ↔ P (12 * s + 8) :=
  ((step1 hp _ _ (stepEven (4 * s + 2) (2 * s + 1) (by ring))).trans
      (step1 hp _ _ (stepOdd (2 * s + 1) s (3 * s + 2) (by ring) (by ring)))).trans
    ((step1 hp _ _ (stepEven (12 * s + 8) (6 * s + 4) (by ring))).trans
      (step1 hp _ _ (stepEven (6 * s + 4) (3 * s + 2) (by ring)))).symm

/-- Letter `L`: the lower arm, taken when `3 ^ (M-1) t ≡ 3 mod 4`. -/
private theorem forkLower (hp : ∀ n, P n ↔ P (shortcutStep n)) (M t v w : ℕ)
    (hM : 1 ≤ M) (ht : t % 2 = 1) (hv : v + 1 = 2 ^ M * t) (hw : 2 * w + 1 = v)
    (h3 : 3 ^ (M - 1) * t % 4 = 3) : P v ↔ P w := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h3
  have htpos : 0 < t := by omega
  have hpow : (2:ℕ) ^ (M' + 1) * t = 2 * (2 ^ M' * t) := by rw [pow_succ]; ring
  have hv' : v = 2 ^ (M' + 1) * t - 1 := by omega
  have hw' : w = 2 ^ M' * t - 1 := by omega
  have e1 : P v ↔ P (3 ^ (M' + 1) * t - 1) := by
    rw [hv']; exact label hp (adaptive_odd_shift (M' + 1) t htpos)
  have e2 : P w ↔ P (3 ^ M' * t - 1) := by
    rw [hw']; exact label hp (adaptive_odd_shift M' t htpos)
  have hq3 : (3:ℕ) ^ (M' + 1) * t = 3 * (3 ^ M' * t) := by rw [pow_succ]; ring
  obtain ⟨s, hs⟩ : ∃ s, (3:ℕ) ^ M' * t = 4 * s + 3 := ⟨(3 ^ M' * t - 3) / 4, by omega⟩
  rw [e1, e2, show (3:ℕ) ^ (M' + 1) * t - 1 = 12 * s + 8 from by omega,
    show (3:ℕ) ^ M' * t - 1 = 4 * s + 2 from by omega]
  exact (fork_core hp s).symm

/-- Letter `U`: the upper arm, taken when `3 ^ (M-1) t ≡ 1 mod 4`. -/
private theorem forkUpper (hp : ∀ n, P n ↔ P (shortcutStep n)) (M t v w : ℕ)
    (hM : 1 ≤ M) (ht : t % 2 = 1) (hv : v + 1 = 2 ^ M * t) (hw : w = 2 * v + 1)
    (h3 : 3 ^ (M - 1) * t % 4 = 1) : P v ↔ P w := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h3
  have htpos : 0 < t := by omega
  have hpow : (2:ℕ) ^ (M' + 1) * t = 2 * (2 ^ M' * t) := by rw [pow_succ]; ring
  have hpow2 : (2:ℕ) ^ (M' + 1 + 1) * t = 2 * (2 ^ (M' + 1) * t) := by rw [pow_succ]; ring
  have hv' : v = 2 ^ (M' + 1) * t - 1 := by omega
  have hw' : w = 2 ^ (M' + 1 + 1) * t - 1 := by omega
  have e1 : P v ↔ P (3 ^ (M' + 1) * t - 1) := by
    rw [hv']; exact label hp (adaptive_odd_shift (M' + 1) t htpos)
  have e2 : P w ↔ P (3 ^ (M' + 1 + 1) * t - 1) := by
    rw [hw']; exact label hp (adaptive_odd_shift (M' + 1 + 1) t htpos)
  have hq3 : (3:ℕ) ^ (M' + 1) * t = 3 * (3 ^ M' * t) := by rw [pow_succ]; ring
  have hq4 : (3:ℕ) ^ (M' + 1 + 1) * t = 3 * (3 ^ (M' + 1) * t) := by rw [pow_succ]; ring
  obtain ⟨s, hs⟩ : ∃ s, (3:ℕ) ^ (M' + 1) * t = 4 * s + 3 :=
    ⟨(3 ^ (M' + 1) * t - 3) / 4, by omega⟩
  rw [e1, e2, show (3:ℕ) ^ (M' + 1 + 1) * t - 1 = 12 * s + 8 from by omega,
    show (3:ℕ) ^ (M' + 1) * t - 1 = 4 * s + 2 from by omega]
  exact fork_core hp s

/-! ## The 35 literal marks

`m35_eq` restates the landed list as this file's own equation, so that nothing
unfolds the foreign `m35` and no `m35.eq_1` is declared here. -/

private theorem m35_eq : TwoGateMinusSeventeen.m35 =
    [(4, 1), (8192, 2031), (262144, 194543),
     (1099511627776, 1099511627759), (1099511627776, 1099511627768),
     (1099511627776, 1099511627775), (1099511627776, 0),
     (72, 55), (128, 0), (16, 9), (16, 3), (32, 6), (32, 2), (64, 4), (64, 44),
     (128, 88), (128, 72), (256, 144), (256, 48), (512, 96), (512, 32),
     (1024, 64), (1024, 704), (1024, 192), (4608, 3520), (4608, 2368),
     (2304, 1504), (2304, 928), (1024, 576), (512, 352), (512, 288),
     (256, 16), (256, 176), (128, 8), (16, 10)] := rfl

/-- A residue modulo `Mod` settles a mark `(M, rho)` whenever it already settles
it modulo `gcd M Mod`.  Every mark modulus here divides `2 ^ 40 * 9`, and the
odd part is common to the marks and to the helpers (all are `1 mod 9`), so the
dyadic residue is what does the work. -/
private theorem ne_of_gcd {n M rho Mod s : ℕ} (h : n % Mod = s)
    (hr : rho % Nat.gcd M Mod ≠ s % Nat.gcd M Mod) : n % M ≠ rho := by
  intro hbad
  have h1 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right M Mod)
  have h2 := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left M Mod)
  rw [h] at h1; rw [hbad] at h2
  exact hr (h2.trans h1.symm)


/-! ## The cell

`h ≥ 141` gives `r ≡ -1` modulo `2 ^ 40` and modulo `2 ^ 16`; the first settles
the marks, the second clears every power of two in the denominators of the word,
and `r % 59049 = 50797` clears every power of three. -/

private theorem split (h u r : ℕ) (hh : 141 ≤ h) (hr : r + 1 = 2 ^ h * u) (j : ℕ)
    (hj : j ≤ 141) : ∃ B, r + 1 = 2 ^ j * B := by
  refine ⟨2 ^ (h - j) * u, ?_⟩
  rw [hr, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem big (h u r : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1) (hr : r + 1 = 2 ^ h * u) :
    512 ≤ r := by
  have h1 : (2:ℕ) ^ 10 ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show (2:ℕ) ^ 10 = 1024 from by norm_num] at h1
  have h2 : (2:ℕ) ^ h ≤ 2 ^ h * u := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- The cell in 2-adic normal form for the marks: `r ≡ -1 mod 2 ^ 40` together
with `r ≡ 50797 mod 3 ^ 10`. -/
private theorem cell40 (h u r : ℕ) (hh : 141 ≤ h) (hr : r + 1 = 2 ^ h * u)
    (hclass : r % 59049 = 50797) :
    ∃ k, r = 6945614952660991 + 64925062108545024 * k := by
  obtain ⟨B, hB⟩ := split h u r hh hr 40 (by norm_num)
  exact ⟨(r - 6945614952660991) / 64925062108545024, by omega⟩

/-- **(C)** The helper `12r + 7` is off every one of the 35 literal
M35 marks.  Its dyadic residue is a constant of the word, because the cell
pins `r ≡ -1 mod 2 ^ 40` (the largest mark modulus is `2 ^ 40`). -/
theorem free_cOne (h u r c₁ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1)
    (hr : r + 1 = 2 ^ h * u) (hclass : r % 59049 = 50797)
    (hc : c₁ = 12 * r + 7) : ∀ p ∈ TwoGateMinusSeventeen.m35, c₁ % p.1 ≠ p.2 := by
  obtain ⟨k, hk⟩ := cell40 h u r hh hr hclass
  have hform : c₁ = 83347379431931899 + 779100745302540288 * k := by omega
  have hmod : c₁ % 1099511627776 = 1099511627771 := by omega
  intro p hp
  simp only [m35_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ne_of_gcd hmod (by norm_num)

/-- **(C)** The helper `6r + 4` is off every one of the 35 literal
M35 marks.  Its dyadic residue is a constant of the word, because the cell
pins `r ≡ -1 mod 2 ^ 40` (the largest mark modulus is `2 ^ 40`). -/
theorem free_cTwo (h u r c₂ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1)
    (hr : r + 1 = 2 ^ h * u) (hclass : r % 59049 = 50797)
    (hc : c₂ = 6 * r + 4) : ∀ p ∈ TwoGateMinusSeventeen.m35, c₂ % p.1 ≠ p.2 := by
  obtain ⟨k, hk⟩ := cell40 h u r hh hr hclass
  have hform : c₂ = 41673689715965950 + 389550372651270144 * k := by omega
  have hmod : c₂ % 1099511627776 = 1099511627774 := by omega
  intro p hp
  simp only [m35_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ne_of_gcd hmod (by norm_num)

/-- **(C)** The helper `(1024r + 722)/27` is off every one of the 35 literal
M35 marks.  Its dyadic residue is a constant of the word, because the cell
pins `r ≡ -1 mod 2 ^ 40` (the largest mark modulus is `2 ^ 40`). -/
theorem free_cThree (h u r c₃ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1)
    (hr : r + 1 = 2 ^ h * u) (hclass : r % 59049 = 50797)
    (hc : 27 * c₃ = 1024 * r + 722) : ∀ p ∈ TwoGateMinusSeventeen.m35, c₃ % p.1 ≠ p.2 := by
  obtain ⟨k, hk⟩ := cell40 h u r hh hr hclass
  have hform : c₃ = 263418878204624278 + 2462343096264818688 * k := by omega
  have hmod : c₃ % 1099511627776 = 81445305750 := by omega
  intro p hp
  simp only [m35_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ne_of_gcd hmod (by norm_num)

/-- **(C)** The helper `(65536r + 54200)/2187` is off every one of the 35 literal
M35 marks.  Its dyadic residue is a constant of the word, because the cell
pins `r ≡ -1 mod 2 ^ 40` (the largest mark modulus is `2 ^ 40`). -/
theorem free_cFour (h u r c₄ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1)
    (hr : r + 1 = 2 ^ h * u) (hclass : r % 59049 = 50797)
    (hc : 2187 * c₄ = 65536 * r + 54200) : ∀ p ∈ TwoGateMinusSeventeen.m35, c₄ % p.1 ≠ p.2 := by
  obtain ⟨k, hk⟩ := cell40 h u r hh hr hclass
  have hform : c₄ = 208133434630814248 + 1945555039024054272 * k := by omega
  have hmod : c₄ % 1099511627776 = 281539328552 := by omega
  intro p hp
  simp only [m35_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ne_of_gcd hmod (by norm_num)

/-- **(C)** Every one of the four helpers is `1 mod 9`, positive, and strictly
below the original `38 r` wallet. -/
theorem budget (h u r c₃ c₄ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1) (hr : r + 1 = 2 ^ h * u)
    (hclass : r % 59049 = 50797)
    (hc₃ : 27 * c₃ = 1024 * r + 722) (hc₄ : 2187 * c₄ = 65536 * r + 54200) :
    (12 * r + 7) % 9 = 1 ∧ 0 < 12 * r + 7 ∧ 12 * r + 7 < 38 * r ∧
    (6 * r + 4) % 9 = 1 ∧ 0 < 6 * r + 4 ∧ 6 * r + 4 < 38 * r ∧
    c₃ % 9 = 1 ∧ 0 < c₃ ∧ c₃ < 38 * r ∧
    c₄ % 9 = 1 ∧ 0 < c₄ ∧ c₄ < 38 * r := by
  have hbig := big h u r hh hu hr
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

/-! ## The replay

The 68 links below are the letters of the word, in order.  Values are written in
the parameter `k` of the cell: `r = 3662151679 + 3869835264 * k`, which is exactly
`r ≡ -1 mod 2 ^ 16` together with `r ≡ 50797 mod 3 ^ 10`.  Every side goal is
then literal arithmetic. -/

set_option maxHeartbeats 2000000 in
/-- **(A)/(B)** The literal M35 phase-one return at `r ≡ 50797 mod 3 ^ 10`.
The four gate comparisons are hypotheses; `free_cOne … free_cFour` and `budget`
are what makes each of them an admitted-class instance at the original `38 r`
wallet. -/
theorem return_50797 (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h u r y c₁ c₂ c₃ c₄ : ℕ) (hh : 141 ≤ h) (hu : u % 2 = 1) (hr : r + 1 = 2 ^ h * u)
    (hclass : r % 59049 = 50797) (hphase : 3 ^ (h - 1) * u % 4 = 3)
    (hc₁ : c₁ = 12 * r + 7) (hc₂ : c₂ = 6 * r + 4)
    (hc₃ : 27 * c₃ = 1024 * r + 722) (hc₄ : 2187 * c₄ = 65536 * r + 54200)
    (hy : 2187 * y = 2048 * r + 1147)
    (g₁ : P c₁ ↔ P (9 * c₁ - 1)) (g₂ : P c₂ ↔ P (9 * c₂ - 1))
    (g₃ : P c₃ ↔ P (9 * c₃ - 1)) (g₄ : P c₄ ↔ P (9 * c₄ - 1)) :
    (P (54 * r + 31) ↔ P y) ∧ 0 < y ∧ y < r := by
  obtain ⟨B, hB⟩ := split h u r hh hr 16 (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, r = 3662151679 + 3869835264 * k := ⟨(r - 3662151679) / 3869835264, by omega⟩
  have hbig := big h u r hh hu hr
  have hph : 3 ^ h * u % 4 = 1 := by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hphase
    rw [pow_succ, mul_comm ((3:ℕ) ^ h') 3, mul_assoc, Nat.mul_mod, hphase]
  have hrw : 54 * r + 31 = (197756190697 + 208971104256 * k) := by omega
  have hyw : y = (3429394897 + 3623878656 * k) := by omega

  have l0 : P (197756190697 + 208971104256 * k) ↔ P (395512381394 + 417942208512 * k) :=
    (dbl hp (395512381394 + 417942208512 * k) (197756190697 + 208971104256 * k) (by ring)).symm
  have l1 : P (395512381394 + 417942208512 * k) ↔ P (43945820155 + 46438023168 * k) := by
    rw [show (43945820155 + 46438023168 * k) = c₁ from by omega,
      show (395512381394 + 417942208512 * k) = 9 * c₁ - 1 from by omega]
    exact g₁.symm
  have l2 : P (43945820155 + 46438023168 * k) ↔ P (65918730233 + 69657034752 * k) :=
    odd1 hp (43945820155 + 46438023168 * k) (21972910077 + 23219011584 * k) (65918730233 + 69657034752 * k) (by ring) (by ring)
  have l3 : P (65918730233 + 69657034752 * k) ↔ P (131837460467 + 139314069504 * k) :=
    forkUpper hp 1 (32959365117 + 34828517376 * k) (65918730233 + 69657034752 * k) (131837460467 + 139314069504 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l4 : P (131837460467 + 139314069504 * k) ↔ P (197756190701 + 208971104256 * k) :=
    odd1 hp (131837460467 + 139314069504 * k) (65918730233 + 69657034752 * k) (197756190701 + 208971104256 * k) (by ring) (by ring)
  have l5 : P (197756190701 + 208971104256 * k) ↔ P (21972910078 + 23219011584 * k) := by
    rw [show (21972910078 + 23219011584 * k) = c₂ from by omega,
      show (197756190701 + 208971104256 * k) = 9 * c₂ - 1 from by omega]
    exact g₂.symm
  have l6 : P (21972910078 + 23219011584 * k) ↔ P (10986455039 + 11609505792 * k) :=
    dbl hp (21972910078 + 23219011584 * k) (10986455039 + 11609505792 * k) (by ring)
  have l7 : P (10986455039 + 11609505792 * k) ↔ P (7324303359 + 7739670528 * k) :=
    (odd1 hp (7324303359 + 7739670528 * k) (3662151679 + 3869835264 * k) (10986455039 + 11609505792 * k) (by ring) (by ring)).symm
  have l8 : P (7324303359 + 7739670528 * k) ↔ P (14648606719 + 15479341056 * k) :=
    forkUpper hp (h + 1) u (7324303359 + 7739670528 * k) (14648606719 + 15479341056 * k) (by omega) hu
      (by rw [pow_succ, mul_comm ((2:ℕ) ^ h) 2, mul_assoc, ← hr]; omega)
      (by ring) (by simpa using hph)
  have l9 : P (14648606719 + 15479341056 * k) ↔ P (29297213438 + 30958682112 * k) :=
    (dbl hp (29297213438 + 30958682112 * k) (14648606719 + 15479341056 * k) (by ring)).symm
  have l10 : P (29297213438 + 30958682112 * k) ↔ P (58594426876 + 61917364224 * k) :=
    (dbl hp (58594426876 + 61917364224 * k) (29297213438 + 30958682112 * k) (by ring)).symm
  have l11 : P (58594426876 + 61917364224 * k) ↔ P (117188853752 + 123834728448 * k) :=
    (dbl hp (117188853752 + 123834728448 * k) (58594426876 + 61917364224 * k) (by ring)).symm
  have l12 : P (117188853752 + 123834728448 * k) ↔ P (78125902501 + 82556485632 * k) :=
    (odd1 hp (78125902501 + 82556485632 * k) (39062951250 + 41278242816 * k) (117188853752 + 123834728448 * k) (by ring) (by ring)).symm
  have l13 : P (78125902501 + 82556485632 * k) ↔ P (156251805002 + 165112971264 * k) :=
    (dbl hp (156251805002 + 165112971264 * k) (78125902501 + 82556485632 * k) (by ring)).symm
  have l14 : P (156251805002 + 165112971264 * k) ↔ P (104167870001 + 110075314176 * k) :=
    (odd1 hp (104167870001 + 110075314176 * k) (52083935000 + 55037657088 * k) (156251805002 + 165112971264 * k) (by ring) (by ring)).symm
  have l15 : P (104167870001 + 110075314176 * k) ↔ P (69445246667 + 73383542784 * k) :=
    (odd1 hp (69445246667 + 73383542784 * k) (34722623333 + 36691771392 * k) (104167870001 + 110075314176 * k) (by ring) (by ring)).symm
  have l16 : P (69445246667 + 73383542784 * k) ↔ P (138890493334 + 146767085568 * k) :=
    (dbl hp (138890493334 + 146767085568 * k) (69445246667 + 73383542784 * k) (by ring)).symm
  have l17 : P (138890493334 + 146767085568 * k) ↔ P (1250014440005 + 1320903770112 * k) := by
    rw [show (138890493334 + 146767085568 * k) = c₃ from by omega,
      show (1250014440005 + 1320903770112 * k) = 9 * c₃ - 1 from by omega]
    exact g₃
  have l18 : P (1250014440005 + 1320903770112 * k) ↔ P (625007220002 + 660451885056 * k) :=
    forkLower hp 1 (625007220003 + 660451885056 * k) (1250014440005 + 1320903770112 * k) (625007220002 + 660451885056 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l19 : P (625007220002 + 660451885056 * k) ↔ P (312503610001 + 330225942528 * k) :=
    dbl hp (625007220002 + 660451885056 * k) (312503610001 + 330225942528 * k) (by ring)
  have l20 : P (312503610001 + 330225942528 * k) ↔ P (468755415002 + 495338913792 * k) :=
    odd1 hp (312503610001 + 330225942528 * k) (156251805000 + 165112971264 * k) (468755415002 + 495338913792 * k) (by ring) (by ring)
  have l21 : P (468755415002 + 495338913792 * k) ↔ P (234377707501 + 247669456896 * k) :=
    dbl hp (468755415002 + 495338913792 * k) (234377707501 + 247669456896 * k) (by ring)
  have l22 : P (234377707501 + 247669456896 * k) ↔ P (117188853750 + 123834728448 * k) :=
    forkLower hp 1 (117188853751 + 123834728448 * k) (234377707501 + 247669456896 * k) (117188853750 + 123834728448 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l23 : P (117188853750 + 123834728448 * k) ↔ P (58594426875 + 61917364224 * k) :=
    dbl hp (117188853750 + 123834728448 * k) (58594426875 + 61917364224 * k) (by ring)
  have l24 : P (58594426875 + 61917364224 * k) ↔ P (87891640313 + 92876046336 * k) :=
    odd1 hp (58594426875 + 61917364224 * k) (29297213437 + 30958682112 * k) (87891640313 + 92876046336 * k) (by ring) (by ring)
  have l25 : P (87891640313 + 92876046336 * k) ↔ P (131837460470 + 139314069504 * k) :=
    odd1 hp (87891640313 + 92876046336 * k) (43945820156 + 46438023168 * k) (131837460470 + 139314069504 * k) (by ring) (by ring)
  have l26 : P (131837460470 + 139314069504 * k) ↔ P (65918730235 + 69657034752 * k) :=
    dbl hp (131837460470 + 139314069504 * k) (65918730235 + 69657034752 * k) (by ring)
  have l27 : P (65918730235 + 69657034752 * k) ↔ P (98878095353 + 104485552128 * k) :=
    odd1 hp (65918730235 + 69657034752 * k) (32959365117 + 34828517376 * k) (98878095353 + 104485552128 * k) (by ring) (by ring)
  have l28 : P (98878095353 + 104485552128 * k) ↔ P (148317143030 + 156728328192 * k) :=
    odd1 hp (98878095353 + 104485552128 * k) (49439047676 + 52242776064 * k) (148317143030 + 156728328192 * k) (by ring) (by ring)
  have l29 : P (148317143030 + 156728328192 * k) ↔ P (74158571515 + 78364164096 * k) :=
    dbl hp (148317143030 + 156728328192 * k) (74158571515 + 78364164096 * k) (by ring)
  have l30 : P (74158571515 + 78364164096 * k) ↔ P (111237857273 + 117546246144 * k) :=
    odd1 hp (74158571515 + 78364164096 * k) (37079285757 + 39182082048 * k) (111237857273 + 117546246144 * k) (by ring) (by ring)
  have l31 : P (111237857273 + 117546246144 * k) ↔ P (166856785910 + 176319369216 * k) :=
    odd1 hp (111237857273 + 117546246144 * k) (55618928636 + 58773123072 * k) (166856785910 + 176319369216 * k) (by ring) (by ring)
  have l32 : P (166856785910 + 176319369216 * k) ↔ P (83428392955 + 88159684608 * k) :=
    dbl hp (166856785910 + 176319369216 * k) (83428392955 + 88159684608 * k) (by ring)
  have l33 : P (83428392955 + 88159684608 * k) ↔ P (125142589433 + 132239526912 * k) :=
    odd1 hp (83428392955 + 88159684608 * k) (41714196477 + 44079842304 * k) (125142589433 + 132239526912 * k) (by ring) (by ring)
  have l34 : P (125142589433 + 132239526912 * k) ↔ P (187713884150 + 198359290368 * k) :=
    odd1 hp (125142589433 + 132239526912 * k) (62571294716 + 66119763456 * k) (187713884150 + 198359290368 * k) (by ring) (by ring)
  have l35 : P (187713884150 + 198359290368 * k) ↔ P (93856942075 + 99179645184 * k) :=
    dbl hp (187713884150 + 198359290368 * k) (93856942075 + 99179645184 * k) (by ring)
  have l36 : P (93856942075 + 99179645184 * k) ↔ P (140785413113 + 148769467776 * k) :=
    odd1 hp (93856942075 + 99179645184 * k) (46928471037 + 49589822592 * k) (140785413113 + 148769467776 * k) (by ring) (by ring)
  have l37 : P (140785413113 + 148769467776 * k) ↔ P (281570826227 + 297538935552 * k) :=
    forkUpper hp 1 (70392706557 + 74384733888 * k) (140785413113 + 148769467776 * k) (281570826227 + 297538935552 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l38 : P (281570826227 + 297538935552 * k) ↔ P (563141652454 + 595077871104 * k) :=
    (dbl hp (563141652454 + 595077871104 * k) (281570826227 + 297538935552 * k) (by ring)).symm
  have l39 : P (563141652454 + 595077871104 * k) ↔ P (1126283304908 + 1190155742208 * k) :=
    (dbl hp (1126283304908 + 1190155742208 * k) (563141652454 + 595077871104 * k) (by ring)).symm
  have l40 : P (1126283304908 + 1190155742208 * k) ↔ P (750855536605 + 793437161472 * k) :=
    (odd1 hp (750855536605 + 793437161472 * k) (375427768302 + 396718580736 * k) (1126283304908 + 1190155742208 * k) (by ring) (by ring)).symm
  have l41 : P (750855536605 + 793437161472 * k) ↔ P (1501711073210 + 1586874322944 * k) :=
    (dbl hp (1501711073210 + 1586874322944 * k) (750855536605 + 793437161472 * k) (by ring)).symm
  have l42 : P (1501711073210 + 1586874322944 * k) ↔ P (1001140715473 + 1057916215296 * k) :=
    (odd1 hp (1001140715473 + 1057916215296 * k) (500570357736 + 528958107648 * k) (1501711073210 + 1586874322944 * k) (by ring) (by ring)).symm
  have l43 : P (1001140715473 + 1057916215296 * k) ↔ P (2002281430946 + 2115832430592 * k) :=
    (dbl hp (2002281430946 + 2115832430592 * k) (1001140715473 + 1057916215296 * k) (by ring)).symm
  have l44 : P (2002281430946 + 2115832430592 * k) ↔ P (1334854287297 + 1410554953728 * k) :=
    (odd1 hp (1334854287297 + 1410554953728 * k) (667427143648 + 705277476864 * k) (2002281430946 + 2115832430592 * k) (by ring) (by ring)).symm
  have l45 : P (1334854287297 + 1410554953728 * k) ↔ P (2669708574595 + 2821109907456 * k) :=
    forkUpper hp 1 (667427143649 + 705277476864 * k) (1334854287297 + 1410554953728 * k) (2669708574595 + 2821109907456 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l46 : P (2669708574595 + 2821109907456 * k) ↔ P (5339417149190 + 5642219814912 * k) :=
    (dbl hp (5339417149190 + 5642219814912 * k) (2669708574595 + 2821109907456 * k) (by ring)).symm
  have l47 : P (5339417149190 + 5642219814912 * k) ↔ P (3559611432793 + 3761479876608 * k) :=
    (odd1 hp (3559611432793 + 3761479876608 * k) (1779805716396 + 1880739938304 * k) (5339417149190 + 5642219814912 * k) (by ring) (by ring)).symm
  have l48 : P (3559611432793 + 3761479876608 * k) ↔ P (7119222865586 + 7522959753216 * k) :=
    (dbl hp (7119222865586 + 7522959753216 * k) (3559611432793 + 3761479876608 * k) (by ring)).symm
  have l49 : P (7119222865586 + 7522959753216 * k) ↔ P (4746148577057 + 5015306502144 * k) :=
    (odd1 hp (4746148577057 + 5015306502144 * k) (2373074288528 + 2507653251072 * k) (7119222865586 + 7522959753216 * k) (by ring) (by ring)).symm
  have l50 : P (4746148577057 + 5015306502144 * k) ↔ P (3164099051371 + 3343537668096 * k) :=
    (odd1 hp (3164099051371 + 3343537668096 * k) (1582049525685 + 1671768834048 * k) (4746148577057 + 5015306502144 * k) (by ring) (by ring)).symm
  have l51 : P (3164099051371 + 3343537668096 * k) ↔ P (6328198102742 + 6687075336192 * k) :=
    (dbl hp (6328198102742 + 6687075336192 * k) (3164099051371 + 3343537668096 * k) (by ring)).symm
  have l52 : P (6328198102742 + 6687075336192 * k) ↔ P (4218798735161 + 4458050224128 * k) :=
    (odd1 hp (4218798735161 + 4458050224128 * k) (2109399367580 + 2229025112064 * k) (6328198102742 + 6687075336192 * k) (by ring) (by ring)).symm
  have l53 : P (4218798735161 + 4458050224128 * k) ↔ P (2812532490107 + 2972033482752 * k) :=
    (odd1 hp (2812532490107 + 2972033482752 * k) (1406266245053 + 1486016741376 * k) (4218798735161 + 4458050224128 * k) (by ring) (by ring)).symm
  have l54 : P (2812532490107 + 2972033482752 * k) ↔ P (1875021660071 + 1981355655168 * k) :=
    (odd1 hp (1875021660071 + 1981355655168 * k) (937510830035 + 990677827584 * k) (2812532490107 + 2972033482752 * k) (by ring) (by ring)).symm
  have l55 : P (1875021660071 + 1981355655168 * k) ↔ P (1250014440047 + 1320903770112 * k) :=
    (odd1 hp (1250014440047 + 1320903770112 * k) (625007220023 + 660451885056 * k) (1875021660071 + 1981355655168 * k) (by ring) (by ring)).symm
  have l56 : P (1250014440047 + 1320903770112 * k) ↔ P (833342960031 + 880602513408 * k) :=
    (odd1 hp (833342960031 + 880602513408 * k) (416671480015 + 440301256704 * k) (1250014440047 + 1320903770112 * k) (by ring) (by ring)).symm
  have l57 : P (833342960031 + 880602513408 * k) ↔ P (1666685920063 + 1761205026816 * k) :=
    forkUpper hp 5 (26041967501 + 27518828544 * k) (833342960031 + 880602513408 * k) (1666685920063 + 1761205026816 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (5 - 1) = 81 from by norm_num]; omega)
  have l58 : P (1666685920063 + 1761205026816 * k) ↔ P (3333371840126 + 3522410053632 * k) :=
    (dbl hp (3333371840126 + 3522410053632 * k) (1666685920063 + 1761205026816 * k) (by ring)).symm
  have l59 : P (3333371840126 + 3522410053632 * k) ↔ P (2222247893417 + 2348273369088 * k) :=
    (odd1 hp (2222247893417 + 2348273369088 * k) (1111123946708 + 1174136684544 * k) (3333371840126 + 3522410053632 * k) (by ring) (by ring)).symm
  have l60 : P (2222247893417 + 2348273369088 * k) ↔ P (1481498595611 + 1565515579392 * k) :=
    (odd1 hp (1481498595611 + 1565515579392 * k) (740749297805 + 782757789696 * k) (2222247893417 + 2348273369088 * k) (by ring) (by ring)).symm
  have l61 : P (1481498595611 + 1565515579392 * k) ↔ P (987665730407 + 1043677052928 * k) :=
    (odd1 hp (987665730407 + 1043677052928 * k) (493832865203 + 521838526464 * k) (1481498595611 + 1565515579392 * k) (by ring) (by ring)).symm
  have l62 : P (987665730407 + 1043677052928 * k) ↔ P (109740636712 + 115964116992 * k) := by
    rw [show (109740636712 + 115964116992 * k) = c₄ from by omega,
      show (987665730407 + 1043677052928 * k) = 9 * c₄ - 1 from by omega]
    exact g₄.symm
  have l63 : P (109740636712 + 115964116992 * k) ↔ P (54870318356 + 57982058496 * k) :=
    dbl hp (109740636712 + 115964116992 * k) (54870318356 + 57982058496 * k) (by ring)
  have l64 : P (54870318356 + 57982058496 * k) ↔ P (27435159178 + 28991029248 * k) :=
    dbl hp (54870318356 + 57982058496 * k) (27435159178 + 28991029248 * k) (by ring)
  have l65 : P (27435159178 + 28991029248 * k) ↔ P (13717579589 + 14495514624 * k) :=
    dbl hp (27435159178 + 28991029248 * k) (13717579589 + 14495514624 * k) (by ring)
  have l66 : P (13717579589 + 14495514624 * k) ↔ P (6858789794 + 7247757312 * k) :=
    forkLower hp 1 (6858789795 + 7247757312 * k) (13717579589 + 14495514624 * k) (6858789794 + 7247757312 * k) (by norm_num) (by omega)
      (by ring) (by ring)
      (by rw [show (3:ℕ) ^ (1 - 1) = 1 from by norm_num]; omega)
  have l67 : P (6858789794 + 7247757312 * k) ↔ P (3429394897 + 3623878656 * k) :=
    dbl hp (6858789794 + 7247757312 * k) (3429394897 + 3623878656 * k) (by ring)
  refine ⟨?_, by omega, by omega⟩
  rw [hrw, hyw]
  exact l0.trans (l1.trans (l2.trans (l3.trans (l4.trans (l5.trans (l6.trans (l7.trans (l8.trans (l9.trans (l10.trans (l11.trans (l12.trans (l13.trans (l14.trans (l15.trans (l16.trans (l17.trans (l18.trans (l19.trans (l20.trans (l21.trans (l22.trans (l23.trans (l24.trans (l25.trans (l26.trans (l27.trans (l28.trans (l29.trans (l30.trans (l31.trans (l32.trans (l33.trans (l34.trans (l35.trans (l36.trans (l37.trans (l38.trans (l39.trans (l40.trans (l41.trans (l42.trans (l43.trans (l44.trans (l45.trans (l46.trans (l47.trans (l48.trans (l49.trans (l50.trans (l51.trans (l52.trans (l53.trans (l54.trans (l55.trans (l56.trans (l57.trans (l58.trans (l59.trans (l60.trans (l61.trans (l62.trans (l63.trans (l64.trans (l65.trans (l66.trans (l67)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

#print axioms free_cOne
#print axioms free_cTwo
#print axioms free_cThree
#print axioms free_cFour
#print axioms budget
#print axioms return_50797

end LiteralM35PhaseOne50797

end CollatzConjecture
