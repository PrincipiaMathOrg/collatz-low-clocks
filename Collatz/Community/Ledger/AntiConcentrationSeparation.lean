import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Anti-concentration separation (abstract core)

Formalizes Theorem 1 of jackrichardson's note `n-b8b90540f9` abstractly.
This is verification/formalization of that argument, not a new mechanism,
and it discharges neither row-314 callback.

Plain meaning: if a specified licence partitions `[0, H]` into at most `M`
fibres and each fibre contains at most one point of `U`, then `U` has at
most `M` points up to `H` -- anti-concentration implies counting.  But the
converse fails: the explicit 24-point set below is 3-term-AP-free, yet at
twelve scales `H` it has two points in one residue class modulo the
prescribed modulus `2 ^ (Nat.log2 H / 2)`.  So counting plus AP-freeness
does not imply anti-concentration for a specified licence; a genuinely
global difference-set or transport-injectivity input would be needed.
Finally, a difference `d ≤ H` has at most one prime divisor `p` with
`H < p * p` (the prime-interval step for dependent modulus choice).

Connection to Collatz: with `U` the Source set at `ResidualBuyerRank.rank`,
this certifies that a specified-licence anti-concentration statement is a
strictly stronger target than the counting bound, which itself implies
neither `noDivergentOrbit` nor `noNontrivialCycle`.  Neither callback is
discharged; Collatz is not proved.  Remaining explicit links: identification
of `U` with the actual Source set, any specified licence for it, the
difference-set/transport theorem (S1)/(S2) of the source note, and
composition toward `Remaining`/`Q(B)`.
-/

namespace AntiConcentrationSeparation

/-- (a) Fibre bound, function form: if `φ` takes values in a type with at
most `M` elements and is injective on `U ∩ [0, H]` (at most one point of
`U` per fibre), then `|U ∩ [0, H]| ≤ M`. -/
theorem card_le_of_fibre_injOn {ι : Type*} [Fintype ι] (U : Finset ℕ) (H M : ℕ)
    (φ : ℕ → ι) (hι : Fintype.card ι ≤ M)
    (hinj : Set.InjOn φ ↑(U ∩ Finset.range (H + 1))) :
    (U ∩ Finset.range (H + 1)).card ≤ M := by
  refine le_trans ?_ hι
  exact Finset.card_le_card_of_injOn φ (fun a _ => Finset.mem_univ (φ a))
    (fun a ha b hb hab => hinj (by exact_mod_cast ha) (by exact_mod_cast hb) hab)

/-- (a) Residue-class form: at most one point of `U ∩ [0, H]` per class
modulo `M` (with `M > 0`) gives `|U ∩ [0, H]| ≤ M`. -/
theorem card_le_of_residue_injOn (U : Finset ℕ) (H M : ℕ) (hM : 0 < M)
    (hinj : ∀ a ∈ U ∩ Finset.range (H + 1), ∀ b ∈ U ∩ Finset.range (H + 1),
      a % M = b % M → a = b) :
    (U ∩ Finset.range (H + 1)).card ≤ M := by
  calc (U ∩ Finset.range (H + 1)).card
      ≤ (Finset.range M).card := by
        refine Finset.card_le_card_of_injOn (fun a => a % M) ?_ ?_
        · intro a _
          exact Finset.mem_range.mpr (Nat.mod_lt a hM)
        · intro a ha b hb hab
          exact hinj a ha b hb hab
    _ = M := Finset.card_range M

/-- The twelve countermodel pairs `(a, a + d)` with
`d = 2 ^ (Nat.log2 (a + d) / 2)`, so the two points collide modulo the
prescribed modulus at scale `H = a + d`. -/
def counterPairs : List (ℕ × ℕ) :=
  [(20460256196, 20460387268),
    (82699891772, 82700153916),
    (534506494115, 534507018403),
    (1935533853723, 1935534902299),
    (6243975022102, 6243977119254),
    (34755278483084, 34755282677388),
    (125231951033266, 125231959421874),
    (431405608002861, 431405624780077),
    (1356097033945762, 1356097067500194),
    (7362754637984569, 7362754705093433),
    (18818635562008284, 18818635696226012),
    (73384165732123166, 73384166000558622)]

/-- The 24-point countermodel set, as a list. -/
def counterPoints : List ℕ :=
  [20460256196,
    20460387268,
    82699891772,
    82700153916,
    534506494115,
    534507018403,
    1935533853723,
    1935534902299,
    6243975022102,
    6243977119254,
    34755278483084,
    34755282677388,
    125231951033266,
    125231959421874,
    431405608002861,
    431405624780077,
    1356097033945762,
    1356097067500194,
    7362754637984569,
    7362754705093433,
    18818635562008284,
    18818635696226012,
    73384165732123166,
    73384166000558622]

theorem counterPoints_length : counterPoints.length = 24 := by decide

theorem counterPoints_nodup : counterPoints.Nodup := by decide

/-- The countermodel is 3-term-AP-free. -/
theorem counterPoints_apFree :
    ∀ x ∈ counterPoints, ∀ y ∈ counterPoints, ∀ z ∈ counterPoints,
      x < y → y < z → x + z ≠ 2 * y := by
  decide

/-- At each of the twelve scales `H`, the pair collides modulo the
prescribed modulus `2 ^ (Nat.log2 H / 2)`: anti-concentration for this
specified licence fails, although the set has only 24 points total and is
3-term-AP-free. -/
theorem counterPairs_collide :
    ∀ p ∈ counterPairs, p.1 % 2 ^ (Nat.log2 p.2 / 2) = p.2 % 2 ^ (Nat.log2 p.2 / 2) := by
  decide

theorem counterPairs_mem :
    ∀ p ∈ counterPairs, p.1 ∈ counterPoints ∧ p.2 ∈ counterPoints ∧ p.1 < p.2 := by
  decide

/-- Counting bound for the countermodel at every scale: at most 24 points
up to any `H`, yet (by `counterPairs_collide`) two of them share a residue
class modulo the prescribed modulus at twelve scales up to `7.4 * 10^16`. -/
theorem counterPoints_count_le (H : ℕ) :
    (counterPoints.toFinset ∩ Finset.range (H + 1)).card ≤ 24 := by
  refine le_trans (Finset.card_le_card Finset.inter_subset_left) ?_
  rw [List.toFinset_card_of_nodup counterPoints_nodup, counterPoints_length]

/-- (c) Prime-interval difference lemma: a difference `d ≤ H` (with `d > 0`)
has at most one prime divisor `p` with `H < p * p`, i.e. `p > sqrt H`. -/
theorem prime_divisor_unique {d H p q : ℕ} (hd : 0 < d) (hdH : d ≤ H)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpd : p ∣ d) (hqd : q ∣ d) (hpH : H < p * p) (hqH : H < q * q) :
    p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hmul : p * q ∣ d := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle : p * q ≤ d := Nat.le_of_dvd hd hmul
  -- `p * q > H`: both factors exceed `sqrt H`.
  have hpq : H < p * q := by
    rcases le_total p q with h | h
    · calc H < p * p := hpH
        _ ≤ p * q := Nat.mul_le_mul_left p h
    · calc H < q * q := hqH
        _ ≤ p * q := by rw [Nat.mul_comm p q]; exact Nat.mul_le_mul_left q h
  omega

#print axioms card_le_of_fibre_injOn
#print axioms card_le_of_residue_injOn
#print axioms counterPoints_apFree
#print axioms counterPairs_collide
#print axioms counterPoints_count_le
#print axioms prime_divisor_unique

end AntiConcentrationSeparation
