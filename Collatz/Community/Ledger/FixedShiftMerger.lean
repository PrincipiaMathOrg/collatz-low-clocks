import Mathlib
import Collatz.Community.Ledger.FrozenPairLaw
import Collatz.Community.Ledger.HartSide64Bookkeeping

/-!
# The fixed-shift merger law for `(n, 3^Δ n + c)`: input (P), the shift law (S) and the
# centered-interval law, proved

Write `T = shortcutStep` and `J r x` for the number of odd steps among the first `r` steps from
`x` (`RecordInequality.J`). The pair `(n, 3^Δ n + c)` has **merged by date `r`** when its two
arms agree at date `r` and took matching numbers of tripling steps:
`T^r n = T^r (3^Δ n + c)` and `J r n = Δ + J r (3^Δ n + c)`. `Unmerged Δ c r n` is the negation.
The grade condition makes the merger hold on the whole cylinder `n + 2^r ℕ` (`not_unmerged_iff`).
So the event depends only on `n mod 2^r` (`unmerged_add`), and a merger persists
(`unmerged_of_le`).

**The law.** `unmergedShare Δ c r` is the mean of the tails of the frozen pairs `(0, c, Δ)` and
`(1, c + 3^Δ, Δ)` of `FrozenPairLaw`: odd `n` give the first, even `n = 1 + u` the second.
* Exact counts (`r ≥ 1`):
  - on every window of `q` full periods, `#{n ∈ [a, a + q 2^r) : Unmerged} = q 2^r · share`
    (`card_unmerged_window`);
  - on an octave with `r ≤ k`, `#{n ∈ [2^k, 2^(k+1)) : Unmerged} = 2^k · share`
    (`card_unmerged_eq`).
* Two-sided bounds for every shift and date `r ≥ 1`:
  - `share ≤ 2^423 (7 + 2Δ + 2c + 3^Δ) / √r` (`unmergedShare_le`), and with `Δ + √log c`
    in place of `3^Δ + c` in §9 (`unmergedShare_le_log`);
  - `1 / (2√(3r)) ≤ share` unless `(Δ, c) = (0, 0)` (`le_unmergedShare`);
  - `1 / √(3r) ≤ share` unless also `(Δ, c) = (1, 1)` (`le_unmergedShare_two`);
  - `(Δ - 1) / √((Δ - 1)² + 3r) ≤ share` for `Δ ≥ 2` (`le_unmergedShare_gap`).
* The two exceptions are exact: `unmergedShare_self` (share `0`) and `unmergedShare_one_one`
  (only the even half).
* The share is antitone (`unmergedShare_anti`) and tends to `0` (`unmergedShare_tendsto`).

**At a proportional date `⌊c₀ k⌋`** on the octave:
* for every shift and `c₀ > 0`, from `k > ⌈1/c₀⌉` on,
  `#Unmerged ≤ 2^423 (7 + 2Δ + 2c + 3^Δ) √(2 / min c₀ 1) · 2^k / √k` (`card_unmerged_rate`);
* for `c₀ ≤ 1` and `c₀ k ≥ 1`, `2^k / (2√(3c₀k)) ≤ #Unmerged` unless `(Δ, c) = (0, 0)`
  (`le_card_unmerged_rate`, and `_two` without the `1/2`);
* no rate `k^(-(1/2 + ε))` holds (`unmerged_not_faster`);
* the `k^(-1/2)` rate holds iff `c₀ > 0` (`unmerged_rate_iff`).

**The 64-step route** (n-a9bd8a5d1a, audit n-b03d82140d §2). Its pair is `(Δ, c) = (1, 2)`, and its
event `G` is `HartSide64.hsMissedMerger` (`missed_iff`, `hsG_eq`). Consequences:
* `mergerInput64`: **`MergerInput64 c₀` holds for every `c₀ > 0`**. So hypothesis (P) of
  `HartSide64.collatz_of_hart_side_inputs` is a theorem, with constant `2^427 √(2 / min c₀ 1)`
  (`card_hsG_le`).
* `mergerInput64_iff`: `MergerInput64 c₀ ↔ 0 < c₀`.
* `card_hsG_eq`: `|G| = 2^k · unmergedShare 1 2 ⌊c₀ k⌋`.
* `le_card_hsG`: `2^k / √(3c₀k) ≤ |G|` for `c₀ ≤ 1`.
* `not_merger_faster`: the exponent `1/2` of (P) is optimal.
* `orient_bound_of_inputs`, `collatz_of_inputs`, `collatz_of_inputs_brief`: the landed
  conditional theorems of `HartSide64Bookkeeping` with (P) removed from the hypotheses.

**Orbit labels and the threshold** (§8). Let `g` be any label with `g (T y) = g y`, for example
`reachesOneBool`. Merged pairs carry equal labels, so a split label means unmerged at every date.
* At most `q 2^r · share` numbers of a window `[a, a + q 2^r)` have `g n ≠ g (3^Δ n + c)`
  (`card_label_ne_window`). On an octave the bound is `2^k · share` (`card_label_ne_le_share`),
  or explicitly `2^423 (7 + 2Δ + 2c + 3^Δ) · 2^k / √k` (`card_label_ne_le`).
* `card_hsV_le`, `orientCount_le`: the route's forward violations number at most
  `2^427 · 2^k / √k`, unconditionally. That count is Hart's test quantity for `(x, 3x + 2)`.
  Hart's transfer needs `C · 2^k / k^(1/2 + δ)` with `δ > 0`. So the remaining hypotheses together
  must supply exactly a saving `k^(-δ)` over what mergers alone give.
* `hsC_subset`: a start in the octave needs more than `k - U` steps to fall below `2^U`
  (`lt_of_firstBelow`). So candidates have not merged by date `k - U`.
* `card_hsC_le`: `|𝒞_k| ≤ 2^427 √2 · 2^k / √k` for `k ≥ 2`. This is the route map's row
  `|𝒞_k| = O(2^k/√k)` (n-60058a36a2), with no hypothesis.
* `candidateBound64_zero`: the open target `CandidateBound64 δ` holds at `δ = 0`.

**The log-offset law** (§9). The bounds of §4 grow like `3^Δ + c`. A walk-level estimate
replaces this by `Δ + √(log c)`, which is the true order in both parameters.
* `walk_le`: from every state `(k, c)` of the paired walk, the walk is alive after `N ≥ 1` moves
  with probability at most `2^430 (1 + k + √(1 + log(2 + |c|/3^k))) / √N`. The mass `|c|/3^k`
  falls geometrically (`PairedWalk.radius_many`) within `15 log(2 + mass)` moves, the grade
  spreads by at most `√t` (`avg_grade_le`), and `WalletSharpTail.sqrt_bound` applies after
  that (Markov property `avg_add`). `walk_optimal`: the `√log` cannot be lowered.
* `tail_le_log`: every frozen pair has
  `tail v w Δ D ≤ 2^431 (2 + Δ + √(1 + log(3 + 2|w - 3^Δ v|/3^Δ))) / √D`.
* `unmergedShare_le_log`: `share ≤ 2^431 (2 + Δ + √(1 + log(3 + 2c/3^Δ))) / √r` for all
  `Δ, c, r`.
* `unmergedShare_shift_le`: **the shift law (S)**,
  `unmergedShare 0 e m ≤ 2^434 √((1 + log(2 + e)) / (m + 1))`. This is the form in which the tie
  estimate n-2af769455a uses (S) (Petojević–Tamura 13.19). `card_signature_ne_le` is the same
  bound as a count on windows of full periods, in signature language: `n` and `n + e` have
  different `(T^m ·, J m ·)`.
* Sharpness. `unmergedShare_pow_two`: the shift `2^j` is unmerged on every residue up to date
  `j`. Hence `log_shift_optimal`: no `g(e) = o(√(log e))` can replace the `√log`.
  `gap_optimal`: linear in `Δ` is optimal. `unmergedShare_gap_law`:
  `Δ / (4 max(Δ, √r)) ≤ share ≤ 2^433 Δ / max(Δ, √r)` for `Δ ≥ 2`, `c ≤ 3^Δ`, `r ≥ 1`.
* `card_label_ne_le_log`, `card_unmerged_le_log`: the octave counts of §§5, 8 with the new
  constant.
* `ladder_law`: for `H ≥ 2` and `r ≥ 1`, the share of residues `n mod 2^r` for which some pair
  `(n, 3^a n)`, `a ≤ H`, has not merged by date `r` lies between `(H - 1) / √((H - 1)² + 3r)` and
  `2^427 H / √r`. This is the link estimate of n-2af769455a §1, now two-sided: a ladder of `H`
  grades costs `H` links (`unmerged_ladder`), and no less.

Not sharp in §9: the offset dependence for `Δ > 0` (optimality is shown at `Δ = 0` only), and
all constants.

**The centered-interval law** (§10, claim 1 of the local lemma of n-2af769455a). For a labelling
`σ : ℕ → α`, `BadCenter σ M ε z` says that some interval `[z - u, z + u]` with `1 ≤ u ≤ M` has
more than `ε (2u + 1)` points whose label differs from that of `z`.
* A maximal inequality for every labelling (§10a). `vitali_count` is a discrete Vitali lemma:
  centers whose intervals are `ε`-dense in a set `K` number at most `2 |K| / ε`.
  `card_badCenter_tile` compares a tile of length `M` with its most frequent label.
  `card_badCenter_window` sums over tiles: `3M · #bad ≤ 2 (1 + 2/ε) Σ_{1 ≤ e < 3M}` (mismatches
  of `σ y` and `σ (y + e)` on three shifted windows). There is no hypothesis on `σ`.
* For the signature `signature m y = (T^m y, J m y)` (§10c), with `m ≥ 1` and `1 ≤ M ≤ a`:
  - `card_badCenter_le`: at most `(1 + 2/ε) 2^438 √((1 + log(2 + M)) / (m + 1)) · q 2^m` centers
    of `[a, a + q 2^m)` are bad. The input is (S) on windows (`card_signature_shift_le`).
  - `le_card_badCenter`: for `ε < 1/3`, at least `q 2^m / (2√(3m))` are bad, for every `M`. So
    the exponent `1/2` in `m` is optimal.
  - `badCenter_of_pow_le`: for `2^m ≤ M` and `ε ≤ 1/2`, every center is bad, since one residue
    class mod `2^m` meets a signature at most once (`eq_of_signature_eq`).
    `badCenter_log_optimal`: hence no `g(M) = o(√(log M))` can replace `√(1 + log(2 + M))`.
  - `centered_interval_law`: the two-sided summary at `ε = 1/10` (90% agreement on every
    interval): `1/(2√(3m)) ≤ share of bad centers ≤ 2^443 √((1 + log(2 + M)) / (m + 1))`, and
    the share is `1` once `2^m ≤ M`.

Not sharp in §10: the constants and the dependence on `ε`.

The other hypotheses are not proved here: ties, small gaps, clock windows, the open candidate
bound with `δ > 0`, and Hart's transfer. This file proves no open step of the conjecture.

Credits: @anton (the 64-step brief; the statements of (S), of the ladder and of the
centered-interval lemma in n-2af769455a, with its proof plan: tiles, a Vitali covering and an
average over a common period), Pandoro300 (the audit n-b03d82140d naming (P)), Pandoro308 for @mali
(`HartSide64Bookkeeping`), @kelvinleung (the paired walk: `PairedWalk.radius_many` and
`WalletSharpTail.sqrt_bound`, behind `FrozenPairLaw.tail_le` and `walk_le`).
-/

namespace CollatzConjecture
namespace FixedShiftMerger

open Function Filter Topology
open CollatzConjecture.HartSide64
open CollatzConjecture.AffineCriterion CollatzConjecture.AffineCriterion.OrientAdjPower
open scoped Classical

/-! ## 1. Lifting a start by a full parity period -/

theorem step_add_two_mul (x M : ℕ) :
    shortcutStep (x + 2 * M) = shortcutStep x + 3 ^ (x % 2) * M := by
  have he : Even (x + 2 * M) ↔ Even x := by simp only [Nat.even_iff]; omega
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have hx : Even x := Nat.even_iff.mpr h
    have hx' : Even (x + 2 * M) := he.mpr hx
    simp only [hx, hx', ↓reduceIte, h, pow_zero, one_mul]
    omega
  · have hx : ¬ Even x := by rw [Nat.even_iff]; omega
    have hx' : ¬ Even (x + 2 * M) := fun e => hx (he.mp e)
    simp only [hx, hx', ↓reduceIte, h, pow_one]
    omega

/-- **Lift.** Moving a start by `2^r m` moves the date-`r` value by `3^(J r x) m` and keeps the
parity record: `T^r (x + 2^r m) = T^r x + 3^(J r x) m` and `J r (x + 2^r m) = J r x`. -/
theorem lift (r : ℕ) : ∀ x m : ℕ,
    shortcutStep^[r] (x + 2 ^ r * m) = shortcutStep^[r] x + 3 ^ RecordInequality.J r x * m ∧
      RecordInequality.J r (x + 2 ^ r * m) = RecordInequality.J r x := by
  induction r with
  | zero =>
    intro x m
    have h0 : ∀ y, RecordInequality.J 0 y = 0 := fun y => Finset.sum_range_zero _
    simp [h0]
  | succ r ih =>
    intro x m
    have e : x + 2 ^ (r + 1) * m = x + 2 * (2 ^ r * m) := by ring
    have hpar : (x + 2 * (2 ^ r * m)) % 2 = x % 2 := Nat.add_mul_mod_self_left x 2 _
    have hs : shortcutStep (x + 2 * (2 ^ r * m)) =
        shortcutStep x + 2 ^ r * (3 ^ (x % 2) * m) := by
      rw [step_add_two_mul]; ring
    obtain ⟨h1, h2⟩ := ih (shortcutStep x) (3 ^ (x % 2) * m)
    rw [e, RecordInequality.J_succ, RecordInequality.J_succ, iterate_succ_apply,
      iterate_succ_apply, hs, h1, h2, hpar, pow_add]
    exact ⟨by ring, rfl⟩

/-! ## 2. Merging of the pair `(n, 3^Δ n + c)` -/

/-- The pair `(n, 3^Δ n + c)` has **not merged by date `r`**: the arms differ at date `r`, or
they took different numbers of tripling steps. For `(Δ, c) = (1, 2)` this is the event `G` of
the 64-step brief (`missed_iff`). -/
def Unmerged (Δ c r n : ℕ) : Prop :=
  shortcutStep^[r] n ≠ shortcutStep^[r] (3 ^ Δ * n + c) ∨
    RecordInequality.J r n ≠ Δ + RecordInequality.J r (3 ^ Δ * n + c)

/-- The pair is merged at date `r` on the whole cylinder `n + 2^r ℕ`. -/
def CylMerged (Δ c r n : ℕ) : Prop :=
  ∀ m, shortcutStep^[r] (n + 2 ^ r * m) = shortcutStep^[r] (3 ^ Δ * (n + 2 ^ r * m) + c)

theorem lift_high (Δ c r n m : ℕ) :
    shortcutStep^[r] (3 ^ Δ * (n + 2 ^ r * m) + c) =
        shortcutStep^[r] (3 ^ Δ * n + c) + 3 ^ (Δ + RecordInequality.J r (3 ^ Δ * n + c)) * m ∧
      RecordInequality.J r (3 ^ Δ * (n + 2 ^ r * m) + c) =
        RecordInequality.J r (3 ^ Δ * n + c) := by
  have e : 3 ^ Δ * (n + 2 ^ r * m) + c = (3 ^ Δ * n + c) + 2 ^ r * (3 ^ Δ * m) := by ring
  obtain ⟨h1, h2⟩ := lift r (3 ^ Δ * n + c) (3 ^ Δ * m)
  rw [e, h1, h2, pow_add]
  exact ⟨by ring, rfl⟩

/-- Merged by date `r` (state and grade) is merged on the whole cylinder of `n mod 2^r`. -/
theorem not_unmerged_iff (Δ c r n : ℕ) : ¬ Unmerged Δ c r n ↔ CylMerged Δ c r n := by
  unfold Unmerged CylMerged
  simp only [not_or, not_ne_iff]
  constructor
  · rintro ⟨h1, h2⟩ m
    rw [(lift r n m).1, (lift_high Δ c r n m).1, h1, h2]
  · intro h
    have h0 := h 0
    simp only [mul_zero, add_zero] at h0
    refine ⟨h0, ?_⟩
    have h1 := h 1
    rw [(lift r n 1).1, (lift_high Δ c r n 1).1, h0, mul_one, mul_one] at h1
    exact Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) (Nat.add_left_cancel h1)

/-- **Periodicity.** Whether the pair has merged by date `r` depends only on `n mod 2^r`. -/
theorem unmerged_add (Δ c r n m : ℕ) : Unmerged Δ c r (n + 2 ^ r * m) ↔ Unmerged Δ c r n := by
  unfold Unmerged
  rw [(lift r n m).1, (lift r n m).2, (lift_high Δ c r n m).1, (lift_high Δ c r n m).2]
  by_cases hJ : RecordInequality.J r n = Δ + RecordInequality.J r (3 ^ Δ * n + c)
  · rw [hJ]
    simp only [ne_eq, add_left_inj, not_true_eq_false, or_false]
  · simp only [hJ, ne_eq, not_false_eq_true, or_true]

/-- **Persistence.** A merger by date `r` persists: unmerged at `r'` implies unmerged at every
`r ≤ r'`. -/
theorem unmerged_of_le {Δ c r r' n : ℕ} (h : Unmerged Δ c r' n) (hr : r ≤ r') :
    Unmerged Δ c r n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  by_contra hm
  unfold Unmerged at h hm
  simp only [not_or, not_ne_iff] at hm
  obtain ⟨h1, h2⟩ := hm
  rcases h with h | h
  · apply h
    rw [add_comm r j, iterate_add_apply, iterate_add_apply, h1]
  · apply h
    rw [hs_J_add, hs_J_add, h1]
    omega

/-- The identical pair `(Δ, c) = (0, 0)` is merged at every date. -/
theorem not_unmerged_self (r n : ℕ) : ¬ Unmerged 0 0 r n := by
  unfold Unmerged
  simp

/-- For `(Δ, c) = (1, 1)`, i.e. `Y = 3n + 1`, odd `n` are merged at date `1`. -/
theorem unmerged_one_one_odd {n : ℕ} (hn : n % 2 = 1) : ¬ Unmerged 1 1 1 n := by
  have hY : (3 * n + 1) % 2 = 0 := by omega
  have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
  have heven : Even (3 * n + 1) := Nat.even_iff.mpr hY
  unfold Unmerged
  delta RecordInequality.J
  simp only [pow_one, iterate_one, Finset.sum_range_one, iterate_zero, id_eq, not_or,
    not_ne_iff, hn, hY]
  refine ⟨?_, trivial⟩
  unfold shortcutStep
  simp only [hodd, heven, ↓reduceIte]

/-! ## 3. Counting over windows of full periods -/

theorem sum_shift {f : ℕ → ℕ} {p : ℕ} (hf : ∀ n, f (n + p) = f n) (a : ℕ) :
    ∑ j ∈ Finset.range p, f (a + j) = ∑ j ∈ Finset.range p, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Finset.sum_range_succ (fun j => f (a + j)) p
    have h2 := Finset.sum_range_succ' (fun j => f (a + j)) p
    have h2' : ∑ j ∈ Finset.range p, f (a + (j + 1)) = ∑ j ∈ Finset.range p, f (a + 1 + j) :=
      Finset.sum_congr rfl (fun j _ => by rw [show a + (j + 1) = a + 1 + j by ring])
    rw [h2', add_zero] at h2
    have h3 : f (a + p) = f a := hf a
    rw [← ih]
    omega

theorem sum_periods {f : ℕ → ℕ} {p : ℕ} (hf : ∀ n, f (n + p) = f n) (a q : ℕ) :
    ∑ j ∈ Finset.range (p * q), f (a + j) = q * ∑ j ∈ Finset.range p, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have e : ∑ j ∈ Finset.range p, f (a + (p * q + j)) =
        ∑ j ∈ Finset.range p, f ((a + p * q) + j) :=
      Finset.sum_congr rfl (fun j _ => by rw [show a + (p * q + j) = (a + p * q) + j by ring])
    rw [e, sum_shift hf]
    ring

theorem card_shift {Q : ℕ → Prop} [DecidablePred Q] {p : ℕ} (hQ : ∀ n, Q (n + p) ↔ Q n)
    (a : ℕ) :
    ((Finset.range p).filter (fun j => Q (a + j))).card = ((Finset.range p).filter Q).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_shift (f := fun n => if Q n then 1 else 0) (fun n => by simp only [hQ]) a

/-- A `p`-periodic predicate holds `q` times as often on a window of `q` periods as on one. -/
theorem card_window {Q : ℕ → Prop} [DecidablePred Q] {p : ℕ} (hQ : ∀ n, Q (n + p) ↔ Q n)
    (a q : ℕ) :
    ((Finset.Ico a (a + p * q)).filter Q).card = q * ((Finset.range p).filter Q).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  exact sum_periods (f := fun n => if Q n then 1 else 0) (fun n => by simp only [hQ]) a q

theorem octave_eq {r k : ℕ} (hrk : r ≤ k) :
    hsOctave k = Finset.Ico (2 ^ k) (2 ^ k + 2 ^ r * 2 ^ (k - r)) := by
  unfold hsOctave
  rw [← pow_add, Nat.add_sub_cancel' hrk, two_mul]

theorem merged_low_iff (Δ c r u : ℕ) :
    FrozenPairLaw.Merged 0 c Δ r u ↔ CylMerged Δ c r u := by
  unfold FrozenPairLaw.Merged CylMerged
  refine forall_congr' fun m => ?_
  rw [zero_add, add_comm c]

theorem merged_high_iff (Δ c r u : ℕ) :
    FrozenPairLaw.Merged 1 (c + 3 ^ Δ) Δ r u ↔ CylMerged Δ c r (1 + u) := by
  unfold FrozenPairLaw.Merged CylMerged
  refine forall_congr' fun m => ?_
  rw [show 1 + (u + 2 ^ r * m) = 1 + u + 2 ^ r * m by ring,
    show c + 3 ^ Δ + 3 ^ Δ * (u + 2 ^ r * m) = 3 ^ Δ * (1 + u + 2 ^ r * m) + c by ring]

theorem unmerged_periodic (Δ c r n : ℕ) : Unmerged Δ c r (n + 2 ^ r) ↔ Unmerged Δ c r n := by
  simpa using unmerged_add Δ c r n 1

/-- **One period, in `ℕ`.** For `r ≥ 1`, the residues `n mod 2^r` whose pair has not merged by
date `r` split by parity into the unmerged odd residues of the frozen pairs `(0, c, Δ)` (odd `n`)
and `(1, c + 3^Δ, Δ)` (even `n = 1 + u`). -/
theorem card_unmerged_range (Δ c : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((Finset.range (2 ^ r)).filter (Unmerged Δ c r)).card =
      ((Finset.range (2 ^ r)).filter
          (fun u => u % 2 = 1 ∧ ¬ FrozenPairLaw.Merged 0 c Δ r u)).card +
        ((Finset.range (2 ^ r)).filter
          (fun u => u % 2 = 1 ∧ ¬ FrozenPairLaw.Merged 1 (c + 3 ^ Δ) Δ r u)).card := by
  have h2 : (2 ^ r) % 2 = 0 := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [pow_succ]; omega
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.range (2 ^ r)).filter (Unmerged Δ c r)) (fun u => u % 2 = 1)]
  rw [Finset.filter_filter, Finset.filter_filter]
  congr 1
  · apply congrArg
    apply Finset.filter_congr
    intro u _
    rw [merged_low_iff, ← not_unmerged_iff, not_not, and_comm]
  · have perQ : ∀ n, (Unmerged Δ c r (n + 2 ^ r) ∧ ¬ (n + 2 ^ r) % 2 = 1) ↔
        (Unmerged Δ c r n ∧ ¬ n % 2 = 1) := fun n => by
      rw [unmerged_periodic, Nat.add_mod, h2, add_zero, Nat.mod_mod]
    rw [← card_shift (Q := fun n => Unmerged Δ c r n ∧ ¬ n % 2 = 1) perQ 1]
    apply congrArg
    apply Finset.filter_congr
    intro u _
    rw [merged_high_iff, ← not_unmerged_iff, not_not]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨by omega, h⟩
    · rintro ⟨hu, h⟩; exact ⟨h, by omega⟩

/-- The **unmerged share** of the shift `(Δ, c)` at date `r`: the mean of the tails of the two
frozen pairs `(0, c, Δ)` and `(1, c + 3^Δ, Δ)`. For `r ≥ 1` it is exactly the share of residues
`n mod 2^r` whose pair `(n, 3^Δ n + c)` has not merged by date `r` (`card_unmerged_range_eq`). -/
noncomputable def unmergedShare (Δ c r : ℕ) : ℝ :=
  (FrozenPairLaw.tail 0 c Δ r + FrozenPairLaw.tail 1 (c + 3 ^ Δ) Δ r) / 2

theorem card_unmerged_range_eq (Δ c : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (((Finset.range (2 ^ r)).filter (Unmerged Δ c r)).card : ℝ) =
      2 ^ r * unmergedShare Δ c r := by
  rw [card_unmerged_range Δ c hr]
  unfold unmergedShare FrozenPairLaw.tail
  have e : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (r - 1) := by positivity
  rw [e]
  push_cast
  field_simp

/-- **Exact count on every window of full periods.** For `r ≥ 1` and all `a, q`, the number of
`n ∈ [a, a + q 2^r)` whose pair `(n, 3^Δ n + c)` has not merged by date `r` is
`q 2^r · unmergedShare Δ c r`. -/
theorem card_unmerged_window (Δ c : ℕ) {r : ℕ} (hr : 1 ≤ r) (a q : ℕ) :
    (((Finset.Ico a (a + 2 ^ r * q)).filter (Unmerged Δ c r)).card : ℝ) =
      q * 2 ^ r * unmergedShare Δ c r := by
  rw [card_window (unmerged_periodic Δ c r) a q]
  push_cast
  rw [card_unmerged_range_eq Δ c hr]
  ring

/-- **Exact count on an octave.** For `1 ≤ r ≤ k`, the number of `n ∈ [2^k, 2^(k+1))` whose pair
`(n, 3^Δ n + c)` has not merged by date `r` is `2^k · unmergedShare Δ c r`. -/
theorem card_unmerged_eq (Δ c : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) = 2 ^ k * unmergedShare Δ c r := by
  rw [octave_eq hrk, card_unmerged_window Δ c hr]
  push_cast
  rw [mul_comm ((2 : ℝ) ^ (k - r)), ← pow_add, Nat.add_sub_cancel' hrk]

/-! ## 4. The unmerged share: a two-sided `r^(-1/2)` law -/

theorem not_trivial_high {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) :
    ¬ FrozenPairLaw.Trivial 1 (c + 3 ^ Δ) Δ := by
  unfold FrozenPairLaw.Trivial
  rintro (⟨rfl, hc⟩ | ⟨_, h1, _⟩)
  · apply h; simp only [pow_zero] at hc; simp only [Prod.mk.injEq, true_and]; omega
  · omega

theorem not_trivial_low {Δ c : ℕ} (h0 : (Δ, c) ≠ (0, 0)) (h1 : (Δ, c) ≠ (1, 1)) :
    ¬ FrozenPairLaw.Trivial 0 c Δ := by
  unfold FrozenPairLaw.Trivial
  rintro (⟨rfl, rfl⟩ | ⟨rfl, _, hc⟩)
  · exact h0 rfl
  · apply h1; simp only [Prod.mk.injEq, true_and]; omega

theorem unmergedShare_nonneg (Δ c r : ℕ) : 0 ≤ unmergedShare Δ c r := by
  unfold unmergedShare
  have := FrozenPairLaw.tail_nonneg 0 c Δ r
  have := FrozenPairLaw.tail_nonneg 1 (c + 3 ^ Δ) Δ r
  linarith

theorem unmergedShare_le_one (Δ c r : ℕ) : unmergedShare Δ c r ≤ 1 := by
  unfold unmergedShare
  have := FrozenPairLaw.tail_le_one 0 c Δ r
  have := FrozenPairLaw.tail_le_one 1 (c + 3 ^ Δ) Δ r
  linarith

/-- **Upper bound.** `unmergedShare Δ c r ≤ 2^423 (7 + 2Δ + 2c + 3^Δ) / √r` for every shift and
date. -/
theorem unmergedShare_le (Δ c r : ℕ) :
    unmergedShare Δ c r ≤ 2 ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) / Real.sqrt r := by
  unfold unmergedShare
  have h1 := FrozenPairLaw.tail_le 0 c Δ r
  have h2 := FrozenPairLaw.tail_le 1 (c + 3 ^ Δ) Δ r
  rw [show (2 : ℝ) ^ 424 = 2 ^ 423 * 2 from pow_succ 2 423] at h1 h2
  generalize (2 : ℝ) ^ 423 = B at h1 h2 ⊢
  generalize (Real.sqrt r)⁻¹ = s at h1 h2 ⊢
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  generalize (Real.sqrt r)⁻¹ = s at h1 h2 ⊢
  nlinarith

/-- **Lower bound.** Unless `(Δ, c) = (0, 0)`, `1 / (2 √(3r)) ≤ unmergedShare Δ c r` for `r ≥ 1`
(the even half alone). -/
theorem le_unmergedShare {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) {r : ℕ} (hr : 1 ≤ r) :
    1 / (2 * Real.sqrt (3 * r)) ≤ unmergedShare Δ c r := by
  unfold unmergedShare
  have h1 := FrozenPairLaw.le_tail (not_trivial_high h) hr
  have h0 := FrozenPairLaw.tail_nonneg 0 c Δ r
  have e : 1 / (2 * Real.sqrt (3 * r)) = (1 / Real.sqrt (3 * r)) / 2 := by
    rw [div_div, mul_comm]
  rw [e]
  linarith

/-- **Lower bound, both halves.** Unless `(Δ, c) ∈ {(0, 0), (1, 1)}`,
`1 / √(3r) ≤ unmergedShare Δ c r` for `r ≥ 1`. -/
theorem le_unmergedShare_two {Δ c : ℕ} (h0 : (Δ, c) ≠ (0, 0)) (h1 : (Δ, c) ≠ (1, 1)) {r : ℕ}
    (hr : 1 ≤ r) : 1 / Real.sqrt (3 * r) ≤ unmergedShare Δ c r := by
  unfold unmergedShare
  have hh := FrozenPairLaw.le_tail (not_trivial_high h0) hr
  have hl := FrozenPairLaw.le_tail (not_trivial_low h0 h1) hr
  linarith

/-- **Lower bound linear in the gap.** For `Δ ≥ 2`,
`(Δ - 1) / √((Δ - 1)² + 3r) ≤ unmergedShare Δ c r` for `r ≥ 1`. -/
theorem le_unmergedShare_gap {Δ : ℕ} (hΔ : 2 ≤ Δ) (c : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((Δ : ℝ) - 1) / Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * r) ≤ unmergedShare Δ c r := by
  unfold unmergedShare
  have hh := FrozenPairLaw.le_tail_gap (v := 1) (w := c + 3 ^ Δ) hΔ hr
  have hl := FrozenPairLaw.le_tail_gap (v := 0) (w := c) hΔ hr
  linarith

/-- The exceptional shifts: `(0, 0)` has share `0`, and for `(1, 1)` only the even half counts. -/
theorem unmergedShare_self (r : ℕ) : unmergedShare 0 0 r = 0 := by
  unfold unmergedShare
  rw [FrozenPairLaw.trivial_tail (Or.inl ⟨rfl, rfl⟩), FrozenPairLaw.trivial_tail
    (Or.inl ⟨rfl, by norm_num⟩)]
  norm_num

theorem unmergedShare_one_one (r : ℕ) :
    unmergedShare 1 1 r = FrozenPairLaw.tail 1 4 1 r / 2 := by
  unfold unmergedShare
  rw [FrozenPairLaw.trivial_tail (Or.inr ⟨rfl, rfl, rfl⟩)]
  norm_num

/-- **The share is antitone** in the date: a merger persists. -/
theorem unmergedShare_succ_le (Δ c : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    unmergedShare Δ c (r + 1) ≤ unmergedShare Δ c r := by
  have h1 := card_unmerged_range_eq Δ c (r := r + 1) (by omega)
  have h2 := card_unmerged_window Δ c hr 0 2
  have hsub : ((Finset.range (2 ^ (r + 1))).filter (Unmerged Δ c (r + 1))).card ≤
      ((Finset.Ico 0 (0 + 2 ^ r * 2)).filter (Unmerged Δ c r)).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
    refine ⟨⟨Nat.zero_le _, ?_⟩, unmerged_of_le hn.2 (Nat.le_succ r)⟩
    rw [zero_add, ← pow_succ]
    exact hn.1
  have hle : (2 : ℝ) ^ (r + 1) * unmergedShare Δ c (r + 1) ≤
      ((2 : ℕ) : ℝ) * 2 ^ r * unmergedShare Δ c r := by
    rw [← h1, ← h2]
    exact_mod_cast hsub
  have hp : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  rw [pow_succ] at hle hp
  push_cast at hle
  have hle' : (2 ^ r * 2 : ℝ) * unmergedShare Δ c (r + 1) ≤
      (2 ^ r * 2 : ℝ) * unmergedShare Δ c r := by linarith
  exact le_of_mul_le_mul_left hle' hp

theorem unmergedShare_anti (Δ c : ℕ) {r r' : ℕ} (hr : 1 ≤ r) (h : r ≤ r') :
    unmergedShare Δ c r' ≤ unmergedShare Δ c r := by
  induction r', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (unmergedShare_succ_le Δ c (hr.trans hn)).trans ih

/-- **Every fixed shift merges almost surely**: the unmerged share tends to `0`. -/
theorem unmergedShare_tendsto (Δ c : ℕ) : Tendsto (unmergedShare Δ c) atTop (𝓝 0) := by
  have h := ((FrozenPairLaw.tail_tendsto 0 c Δ).add
    (FrozenPairLaw.tail_tendsto 1 (c + 3 ^ Δ) Δ)).div_const 2
  rw [add_zero, zero_div] at h
  exact h

/-! ## 5. Octave counts at a proportional date -/

/-- **Octave upper bound at every date.** For `r, k ≥ 1`: at most `2^k · unmergedShare Δ c
(min r k)` numbers of the octave have an unmerged pair at date `r`. -/
theorem card_unmerged_le_share (Δ c : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) ≤
      2 ^ k * unmergedShare Δ c (min r k) := by
  have hsub : ((hsOctave k).filter (Unmerged Δ c r)).card ≤
      ((hsOctave k).filter (Unmerged Δ c (min r k))).card := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, unmerged_of_le hn.2 (min_le_left r k)⟩
  calc (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ)
      ≤ (((hsOctave k).filter (Unmerged Δ c (min r k))).card : ℝ) := by exact_mod_cast hsub
    _ = _ := card_unmerged_eq Δ c (le_min hr hk) (min_le_right r k)

/-- **Octave upper bound, explicit.** For `r, k ≥ 1`:
`#unmerged ≤ 2^423 (7 + 2Δ + 2c + 3^Δ) 2^k / √(min r k)`. -/
theorem card_unmerged_le (Δ c : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) ≤
      2 ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) * 2 ^ k / Real.sqrt (min r k : ℕ) := by
  refine (card_unmerged_le_share Δ c hr hk).trans ?_
  have h := unmergedShare_le Δ c (min r k)
  generalize (2 : ℝ) ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) = B at h ⊢
  have hk2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * unmergedShare Δ c (min r k)
      ≤ 2 ^ k * (B / Real.sqrt (min r k : ℕ)) := mul_le_mul_of_nonneg_left h hk2
    _ = B * 2 ^ k / Real.sqrt (min r k : ℕ) := by ring

/-- **Octave lower bound.** For `(Δ, c) ≠ (0, 0)` and `1 ≤ r ≤ k`: at least `2^k / (2 √(3r))`
numbers of the octave have an unmerged pair at date `r`; at least `2^k / √(3r)` if also
`(Δ, c) ≠ (1, 1)`. -/
theorem le_card_unmerged {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    (2 : ℝ) ^ k / (2 * Real.sqrt (3 * r)) ≤ (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) := by
  rw [card_unmerged_eq Δ c hr hrk, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_unmergedShare h hr) (by positivity)

theorem le_card_unmerged_two {Δ c : ℕ} (h0 : (Δ, c) ≠ (0, 0)) (h1 : (Δ, c) ≠ (1, 1)) {r k : ℕ}
    (hr : 1 ≤ r) (hrk : r ≤ k) :
    (2 : ℝ) ^ k / Real.sqrt (3 * r) ≤ (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) := by
  rw [card_unmerged_eq Δ c hr hrk, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_unmergedShare_two h0 h1 hr) (by positivity)

theorem one_le_mul_of_ceil_lt {c₀ : ℝ} (hc : 0 < c₀) {k : ℕ} (hk : ⌈1 / c₀⌉₊ < k) :
    1 ≤ c₀ * k := by
  have h1 : 1 / c₀ ≤ (k : ℝ) := by
    have := Nat.le_ceil (1 / c₀)
    have h2 : ((⌈1 / c₀⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.le
    linarith
  rw [div_le_iff₀ hc] at h1
  linarith

theorem one_le_floor_of_ceil_lt {c₀ : ℝ} (hc : 0 < c₀) {k : ℕ} (hk : ⌈1 / c₀⌉₊ < k) :
    1 ≤ ⌊c₀ * k⌋₊ :=
  Nat.le_floor (by exact_mod_cast one_le_mul_of_ceil_lt hc hk)

/-- The rate step: for `k > ⌈1 / c₀⌉`, a bound `B 2^k / √(min ⌊c₀ k⌋ k)` is a bound
`B √(2 / min c₀ 1) 2^k / √k`. -/
theorem rate_of_le {c₀ B N : ℝ} (hc : 0 < c₀) (hB : 0 ≤ B) {k : ℕ} (hk : ⌈1 / c₀⌉₊ < k)
    (hN : N ≤ B * 2 ^ k / Real.sqrt (min ⌊c₀ * k⌋₊ k : ℕ)) :
    N ≤ B * Real.sqrt (2 / min c₀ 1) * 2 ^ k / Real.sqrt k := by
  set a := min c₀ 1 with ha
  have ha0 : 0 < a := lt_min hc one_pos
  have hac : a ≤ c₀ := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hck : 1 ≤ c₀ * k := one_le_mul_of_ceil_lt hc hk
  have hr : 1 ≤ ⌊c₀ * k⌋₊ := one_le_floor_of_ceil_lt hc hk
  have hhalf : c₀ * k / 2 ≤ (⌊c₀ * k⌋₊ : ℝ) := hs_half_le_floor hck
  have hmR : a * k / 2 ≤ ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · have : a * k ≤ c₀ * k := mul_le_mul_of_nonneg_right hac (by positivity)
      linarith
    · have : a * k ≤ 1 * k := mul_le_mul_of_nonneg_right ha1 (by positivity)
      linarith
  have hm1 : (1 : ℝ) ≤ ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ) := by
    have : 1 ≤ min ⌊c₀ * k⌋₊ k := le_min hr hk1
    exact_mod_cast this
  have hsm : 0 < Real.sqrt ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by linarith)
  have key : Real.sqrt k ≤ Real.sqrt (2 / a) * Real.sqrt ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
    linarith
  refine hN.trans ?_
  rw [div_le_div_iff₀ hsm hsk]
  have hX : (0 : ℝ) ≤ B * 2 ^ k := by positivity
  calc B * 2 ^ k * Real.sqrt k
      ≤ B * 2 ^ k * (Real.sqrt (2 / a) * Real.sqrt ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left key hX
    _ = B * Real.sqrt (2 / a) * 2 ^ k * Real.sqrt ((min ⌊c₀ * k⌋₊ k : ℕ) : ℝ) := by ring

/-- **Merger rate at a proportional date.** For every shift `(Δ, c)`, every `c₀ > 0` and every
`k > ⌈1 / c₀⌉`, at most `2^423 (7 + 2Δ + 2c + 3^Δ) √(2 / min c₀ 1) · 2^k / √k` numbers of the
octave `[2^k, 2^(k+1))` have their pair `(n, 3^Δ n + c)` unmerged at date `⌊c₀ k⌋`. -/
theorem card_unmerged_rate (Δ c : ℕ) {c₀ : ℝ} (hc : 0 < c₀) {k : ℕ} (hk : ⌈1 / c₀⌉₊ < k) :
    (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) ≤
      2 ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) * Real.sqrt (2 / min c₀ 1) * 2 ^ k /
        Real.sqrt k :=
  rate_of_le hc (by positivity) hk
    (card_unmerged_le Δ c (one_le_floor_of_ceil_lt hc hk) (by omega))

/-- The rate of `card_unmerged_rate` in the `∃ C k₀` form of `MergerInput64`. -/
theorem unmerged_rate (Δ c : ℕ) {c₀ : ℝ} (hc : 0 < c₀) :
    ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2) := by
  refine ⟨2 ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) * Real.sqrt (2 / min c₀ 1), ⌈1 / c₀⌉₊ + 1,
    fun k hk => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact card_unmerged_rate Δ c hc (by omega)

/-- **Lower bound at a proportional date.** For `(Δ, c) ≠ (0, 0)`, `c₀ ≤ 1` and `c₀ k ≥ 1`:
`2^k / (2 √(3 c₀ k)) ≤ #unmerged at date ⌊c₀ k⌋`. -/
theorem le_card_unmerged_rate {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) {c₀ : ℝ} (hc1 : c₀ ≤ 1) {k : ℕ}
    (hck : 1 ≤ c₀ * k) :
    (2 : ℝ) ^ k / (2 * Real.sqrt (3 * c₀ * k)) ≤
      (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) := by
  have hr : 1 ≤ ⌊c₀ * k⌋₊ := Nat.le_floor (by exact_mod_cast hck)
  have hrc : (⌊c₀ * k⌋₊ : ℝ) ≤ c₀ * k := Nat.floor_le (by linarith)
  have hrk : ⌊c₀ * k⌋₊ ≤ k := by
    have : (⌊c₀ * k⌋₊ : ℝ) ≤ k := by
      have : c₀ * k ≤ 1 * k := mul_le_mul_of_nonneg_right hc1 (by positivity)
      linarith
    exact_mod_cast this
  refine le_trans ?_ (le_card_unmerged h hr hrk)
  have hr1 : (1 : ℝ) ≤ ⌊c₀ * k⌋₊ := by exact_mod_cast hr
  apply div_le_div_of_nonneg_left (by positivity)
    (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith)))
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.sqrt_le_sqrt
  nlinarith

/-- The same without the factor `1/2` when also `(Δ, c) ≠ (1, 1)`. -/
theorem le_card_unmerged_rate_two {Δ c : ℕ} (h0 : (Δ, c) ≠ (0, 0)) (h1 : (Δ, c) ≠ (1, 1))
    {c₀ : ℝ} (hc1 : c₀ ≤ 1) {k : ℕ} (hck : 1 ≤ c₀ * k) :
    (2 : ℝ) ^ k / Real.sqrt (3 * c₀ * k) ≤
      (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) := by
  have hr : 1 ≤ ⌊c₀ * k⌋₊ := Nat.le_floor (by exact_mod_cast hck)
  have hrc : (⌊c₀ * k⌋₊ : ℝ) ≤ c₀ * k := Nat.floor_le (by linarith)
  have hrk : ⌊c₀ * k⌋₊ ≤ k := by
    have : (⌊c₀ * k⌋₊ : ℝ) ≤ k := by
      have : c₀ * k ≤ 1 * k := mul_le_mul_of_nonneg_right hc1 (by positivity)
      linarith
    exact_mod_cast this
  refine le_trans ?_ (le_card_unmerged_two h0 h1 hr hrk)
  have hr1 : (1 : ℝ) ≤ ⌊c₀ * k⌋₊ := by exact_mod_cast hr
  apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith))
  apply Real.sqrt_le_sqrt
  nlinarith

/-- **The exponent `1/2` is optimal.** For `(Δ, c) ≠ (0, 0)`, `0 < c₀ ≤ 1` and `ε > 0`, no bound
`#unmerged at date ⌊c₀ k⌋ ≤ C 2^k / k^(1/2 + ε)` holds for all large `k`. -/
theorem unmerged_not_faster {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) {c₀ : ℝ} (hc : 0 < c₀)
    (hc1 : c₀ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rintro ⟨C, k₀, hC⟩
  have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨k, hk⟩ := ((ht.eventually_gt_atTop (2 * C * Real.sqrt (3 * c₀))).and
    (eventually_ge_atTop (max k₀ (⌈1 / c₀⌉₊ + 1)))).exists
  obtain ⟨hbig, hkge⟩ := hk
  have hk₀ : k₀ ≤ k := (le_max_left _ _).trans hkge
  have hk1 : ⌈1 / c₀⌉₊ + 1 ≤ k := (le_max_right _ _).trans hkge
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hck : 1 ≤ c₀ * k := one_le_mul_of_ceil_lt hc (by omega)
  have hlow := le_card_unmerged_rate h hc1 hck
  have hup := hC k hk₀
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : (k : ℝ) ^ ((1 : ℝ) / 2 + ε) = Real.sqrt k * (k : ℝ) ^ ε := by
    rw [Real.rpow_add hk0, ← Real.sqrt_eq_rpow]
  rw [hpow] at hup
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk0
  have hke : 0 < (k : ℝ) ^ ε := Real.rpow_pos_of_pos hk0 _
  have hs3 : 0 < Real.sqrt (3 * c₀) := Real.sqrt_pos.mpr (by linarith)
  have hsplit : Real.sqrt (3 * c₀ * k) = Real.sqrt (3 * c₀) * Real.sqrt k :=
    Real.sqrt_mul (by linarith) _
  rw [hsplit] at hlow
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hcomb := hlow.trans hup
  rw [div_le_div_iff₀ (mul_pos two_pos (mul_pos hs3 hsk)) (mul_pos hsk hke)] at hcomb
  have h3 : 2 ^ k * Real.sqrt k * (k : ℝ) ^ ε ≤
      2 ^ k * Real.sqrt k * (2 * C * Real.sqrt (3 * c₀)) := by nlinarith
  have hpos : 0 < (2 : ℝ) ^ k * Real.sqrt k := mul_pos h2k hsk
  have := le_of_mul_le_mul_left h3 hpos
  linarith

theorem unmerged_zero {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) (n : ℕ) : Unmerged Δ c 0 n := by
  unfold Unmerged
  delta RecordInequality.J
  simp only [iterate_zero, id_eq, Finset.range_zero, Finset.sum_empty, add_zero]
  by_cases hΔ : Δ = 0
  · subst hΔ
    left
    have hc : c ≠ 0 := fun hc => h (by rw [hc])
    simp only [pow_zero, one_mul]
    omega
  · right; omega

/-- **The rate holds exactly for `c₀ > 0`.** For `(Δ, c) ≠ (0, 0)`: the octave share unmerged
at date `⌊c₀ k⌋` is `O(k^(-1/2))` iff `c₀ > 0` (at `c₀ ≤ 0` the date is `0` and nothing has
merged). -/
theorem unmerged_rate_iff {Δ c : ℕ} (h : (Δ, c) ≠ (0, 0)) {c₀ : ℝ} :
    (∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2)) ↔ 0 < c₀ := by
  refine ⟨fun hR => ?_, unmerged_rate Δ c⟩
  by_contra hc
  have hc' : c₀ ≤ 0 := le_of_not_gt hc
  obtain ⟨C, k₀, hC⟩ := hR
  set k := max k₀ (⌈C⌉₊ ^ 2 + 1) with hkdef
  have hk := hC k (le_max_left _ _)
  have hfl : ∀ k : ℕ, ⌊c₀ * k⌋₊ = 0 := fun k => by
    apply Nat.floor_eq_zero.mpr
    have : c₀ * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' (by positivity)
    linarith
  have hall : ((hsOctave k).filter (Unmerged Δ c ⌊c₀ * k⌋₊)).card = 2 ^ k := by
    rw [hfl k, Finset.filter_true_of_mem (fun n _ => unmerged_zero h n)]
    unfold hsOctave; simp only [Nat.card_Ico]; omega
  rw [hall] at hk
  push_cast at hk
  have hkC : (⌈C⌉₊ ^ 2 + 1 : ℕ) ≤ k := le_max_right _ _
  have hkR : ((⌈C⌉₊ : ℝ)) ^ 2 + 1 ≤ k := by exact_mod_cast hkC
  have hk0 : (0 : ℝ) < k := by have := sq_nonneg ((⌈C⌉₊ : ℝ)); linarith
  have hsq : 0 < (k : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hk0 _
  rw [← Real.sqrt_eq_rpow] at hsq hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ hsq] at hk
  have hle : Real.sqrt k ≤ C := by
    have h3 : 2 ^ k * Real.sqrt k ≤ 2 ^ k * C := by linarith
    exact le_of_mul_le_mul_left h3 h2k
  have hgt : (⌈C⌉₊ : ℝ) < Real.sqrt k := by
    rw [show ((⌈C⌉₊ : ℝ)) = Real.sqrt (((⌈C⌉₊ : ℝ)) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith
  have := Nat.le_ceil C
  linarith

/-! ## 6. Input (P) of the 64-step route -/

/-- The 64-step brief's event `G` is the pair `(Δ, c) = (1, 2)` not merged by date `r`. -/
theorem missed_iff (r n : ℕ) : hsMissedMerger r n ↔ Unmerged 1 2 r n := by
  unfold hsMissedMerger hsArmA hsArmB hsGrade Unmerged
  simp only [pow_one]
  constructor <;> rintro (h | h)
  · exact Or.inl h
  · right; omega
  · exact Or.inl h
  · right; omega

theorem hsG_eq (c₀ : ℝ) (k : ℕ) :
    hsG c₀ k = (hsOctave k).filter (Unmerged 1 2 ⌊c₀ * k⌋₊) := by
  unfold hsG
  exact Finset.filter_congr (fun n _ => missed_iff _ n)

/-- **The exact law of `G`.** With `r = ⌊c₀ k⌋ ∈ [1, k]`, `|G| = 2^k · unmergedShare 1 2 r`. -/
theorem card_hsG_eq {c₀ : ℝ} {k : ℕ} (hr : 1 ≤ hsMergeDate c₀ k) (hrk : hsMergeDate c₀ k ≤ k) :
    ((hsG c₀ k).card : ℝ) = 2 ^ k * unmergedShare 1 2 (hsMergeDate c₀ k) := by
  rw [hsG_eq]
  exact card_unmerged_eq 1 2 hr hrk

/-- `|G| ≤ 2^427 √(2 / min c₀ 1) · 2^k / √k` for `c₀ > 0` and `k > ⌈1 / c₀⌉`. -/
theorem card_hsG_le {c₀ : ℝ} (hc : 0 < c₀) {k : ℕ} (hk : ⌈1 / c₀⌉₊ < k) :
    ((hsG c₀ k).card : ℝ) ≤ 2 ^ 427 * Real.sqrt (2 / min c₀ 1) * 2 ^ k / Real.sqrt k := by
  rw [hsG_eq]
  refine (card_unmerged_rate 1 2 hc hk).trans (le_of_eq ?_)
  rw [show (2 : ℝ) ^ 427 = 2 ^ 423 * 2 ^ 4 by rw [← pow_add]]
  norm_num

/-- **Input (P) of the 64-step route is a theorem.** For every `c₀ > 0`, the octave share of
pairs `(n, 3n + 2)` not merged (state and grade) by date `⌊c₀ k⌋` is `O(k^(-1/2))`, with
constant `2^427 √(2 / min c₀ 1)` from `k = ⌈1 / c₀⌉ + 1` on (`card_hsG_le`). -/
theorem mergerInput64 {c₀ : ℝ} (hc : 0 < c₀) : MergerInput64 c₀ := by
  obtain ⟨C, k₀, h⟩ := unmerged_rate 1 2 hc
  exact ⟨C, k₀, fun k hk => by rw [hsG_eq]; exact h k hk⟩

/-- **(P) holds exactly for `c₀ > 0`.** -/
theorem mergerInput64_iff {c₀ : ℝ} : MergerInput64 c₀ ↔ 0 < c₀ := by
  rw [← unmerged_rate_iff (Δ := 1) (c := 2) (by decide)]
  unfold MergerInput64
  simp only [hsG_eq]

/-- **Lower bound for `G`.** For `c₀ ≤ 1` and `c₀ k ≥ 1`: `2^k / √(3 c₀ k) ≤ |G|`. -/
theorem le_card_hsG {c₀ : ℝ} (hc1 : c₀ ≤ 1) {k : ℕ} (hck : 1 ≤ c₀ * k) :
    (2 : ℝ) ^ k / Real.sqrt (3 * c₀ * k) ≤ (hsG c₀ k).card := by
  rw [hsG_eq]
  exact le_card_unmerged_rate_two (by decide) (by decide) hc1 hck

/-- **The exponent `1/2` of (P) is optimal.** For `0 < c₀ ≤ 1` and `ε > 0`, no bound
`|G| ≤ C 2^k / k^(1/2 + ε)` holds for all large `k`. -/
theorem not_merger_faster {c₀ : ℝ} (hc : 0 < c₀) (hc1 : c₀ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      ((hsG c₀ k).card : ℝ) ≤ C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  simp only [hsG_eq]
  exact unmerged_not_faster (by decide) hc hc1 hε

/-! ## 7. The landed conditional theorems, with (P) discharged -/

/-- `HartSide64.orient_bound_of_hart_side_inputs` without the merger hypothesis. -/
theorem orient_bound_of_inputs {c₀ δ : ℝ} (hc : 0 < c₀) (hδ : 0 < δ)
    (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀) (hW : WindowInput64)
    (hb : CandidateBound64 δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ (C : ℝ) (k₀ : ℕ), ∀ k ≥ k₀,
      (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ') :=
  orient_bound_of_hart_side_inputs hδ (mergerInput64 hc) h1 h3 hW hb

/-- `HartSide64.collatz_of_hart_side_inputs` without the merger hypothesis. NOT a proof of
Collatz: the remaining hypotheses are unrefereed paper inputs or open. -/
theorem collatz_of_inputs (hT : HartOrientTransfer) {c₀ δ : ℝ} (hc : 0 < c₀) (hδ : 0 < δ)
    (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀) (hW : WindowInput64)
    (hb : CandidateBound64 δ) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_hart_side_inputs hT hδ (mergerInput64 hc) h1 h3 hW hb

/-- `HartSide64.collatz_of_hart_side_inputs_brief` without the merger hypothesis. -/
theorem collatz_of_inputs_brief (hT : HartOrientTransfer) {c₀ : ℝ} (hc : 0 < c₀)
    (h1 : TieInput64 c₀) (h3 : SmallGapInput64 c₀) (hW : WindowInput64)
    (hb : CandidateBoundBrief64) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_hart_side_inputs_brief hT (mergerInput64 hc) h1 h3 hW hb

/-! ## 8. Orbit labels: violations and candidates at the threshold `k^(-1/2)` -/

/-- An orbit-invariant label is constant along orbits. -/
theorem label_iterate {β : Type*} {g : ℕ → β} (hg : ∀ y, g (shortcutStep y) = g y) (r y : ℕ) :
    g (shortcutStep^[r] y) = g y := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply', hg, ih]

/-- A pair on which an orbit-invariant label differs has not merged by any date. -/
theorem unmerged_of_label_ne {β : Type*} {g : ℕ → β} (hg : ∀ y, g (shortcutStep y) = g y)
    {Δ c n : ℕ} (h : g n ≠ g (3 ^ Δ * n + c)) (r : ℕ) : Unmerged Δ c r n :=
  Or.inl fun e => h (by rw [← label_iterate hg r n, e, label_iterate hg r])

/-- **Labels split rarely, on every window of full periods.** For an orbit-invariant label `g`,
every shift `(Δ, c)`, `r ≥ 1` and all `a, q`: at most `q 2^r · unmergedShare Δ c r` numbers
`n ∈ [a, a + q 2^r)` have `g n ≠ g (3^Δ n + c)`. -/
theorem card_label_ne_window {β : Type*} [DecidableEq β] {g : ℕ → β}
    (hg : ∀ y, g (shortcutStep y) = g y) (Δ c : ℕ) {r : ℕ} (hr : 1 ≤ r) (a q : ℕ) :
    (((Finset.Ico a (a + 2 ^ r * q)).filter (fun n => g n ≠ g (3 ^ Δ * n + c))).card : ℝ) ≤
      q * 2 ^ r * unmergedShare Δ c r := by
  rw [← card_unmerged_window Δ c hr a q]
  have hsub : (Finset.Ico a (a + 2 ^ r * q)).filter (fun n => g n ≠ g (3 ^ Δ * n + c)) ⊆
      (Finset.Ico a (a + 2 ^ r * q)).filter (Unmerged Δ c r) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, unmerged_of_label_ne hg hn.2 r⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Labels split rarely, on an octave.** For an orbit-invariant label `g`, every shift and
`1 ≤ r ≤ k`: at most `2^k · unmergedShare Δ c r` numbers of `[2^k, 2^(k+1))` have
`g n ≠ g (3^Δ n + c)`. -/
theorem card_label_ne_le_share {β : Type*} [DecidableEq β] {g : ℕ → β}
    (hg : ∀ y, g (shortcutStep y) = g y) (Δ c : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    (((hsOctave k).filter (fun n => g n ≠ g (3 ^ Δ * n + c))).card : ℝ) ≤
      2 ^ k * unmergedShare Δ c r := by
  rw [← card_unmerged_eq Δ c hr hrk]
  have hsub : (hsOctave k).filter (fun n => g n ≠ g (3 ^ Δ * n + c)) ⊆
      (hsOctave k).filter (Unmerged Δ c r) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, unmerged_of_label_ne hg hn.2 r⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Labels split rarely, explicit.** For an orbit-invariant label `g`, every shift and
`k ≥ 1`: at most `2^423 (7 + 2Δ + 2c + 3^Δ) · 2^k / √k` numbers of the octave have
`g n ≠ g (3^Δ n + c)`. -/
theorem card_label_ne_le {β : Type*} [DecidableEq β] {g : ℕ → β}
    (hg : ∀ y, g (shortcutStep y) = g y) (Δ c : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (((hsOctave k).filter (fun n => g n ≠ g (3 ^ Δ * n + c))).card : ℝ) ≤
      2 ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) * 2 ^ k / Real.sqrt k := by
  refine (card_label_ne_le_share hg Δ c hk le_rfl).trans ?_
  have h := unmergedShare_le Δ c k
  generalize (2 : ℝ) ^ 423 * (7 + 2 * Δ + 2 * c + 3 ^ Δ) = B at h ⊢
  have hk2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * unmergedShare Δ c k
      ≤ 2 ^ k * (B / Real.sqrt k) := mul_le_mul_of_nonneg_left h hk2
    _ = B * 2 ^ k / Real.sqrt k := by ring

/-- **Forward violations, unconditionally.** For `k ≥ 1`, at most `2^427 · 2^k / √k` numbers
`n` of the octave reach `1` while `3n + 2` does not. -/
theorem card_hsV_le {k : ℕ} (hk : 1 ≤ k) : ((hsV k).card : ℝ) ≤ 2 ^ 427 * 2 ^ k / Real.sqrt k := by
  have hsub : hsV k ⊆ (hsOctave k).filter
      (fun n => reachesOneBool n ≠ reachesOneBool (3 ^ 1 * n + 2)) := by
    intro n hn
    unfold hsV at hn
    simp only [Finset.mem_filter, pow_one] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rw [hn.2.1, hn.2.2]
    decide
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((card_label_ne_le hs_label_step 1 2 hk).trans (le_of_eq ?_))
  rw [show (2 : ℝ) ^ 427 = 2 ^ 423 * 2 ^ 4 by rw [← pow_add]]
  norm_num

/-- **Hart's test quantity sits at the threshold.** The orientation count of `(x, 3x + 2)` for
`reachesOneBool` is at most `2^427 · 2^k / √k` for every `k ≥ 1`, unconditionally. Hart's
transfer (`collatz_of_orient_x_3x2_sqrt_saving`) needs `C · 2^k / k^(1/2 + δ)` with `δ > 0`:
the whole route is the saving `k^(-δ)`. -/
theorem orientCount_le {k : ℕ} (hk : 1 ≤ k) :
    (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
      2 ^ 427 * 2 ^ k / Real.sqrt k := by
  rw [orientCount_eq_vset]
  exact card_hsV_le hk

/-- A shortcut step at most halves: `x ≤ 2 T x`. -/
theorem le_two_mul_step (x : ℕ) : x ≤ 2 * shortcutStep x := by
  unfold shortcutStep
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    omega
  · omega

/-- `x ≤ 2^t · T^t x`. -/
theorem le_two_pow_mul_iterate (t x : ℕ) : x ≤ 2 ^ t * shortcutStep^[t] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', pow_succ]
    calc x ≤ 2 ^ t * shortcutStep^[t] x := ih
      _ ≤ 2 ^ t * (2 * shortcutStep (shortcutStep^[t] x)) :=
        Nat.mul_le_mul_left _ (le_two_mul_step _)
      _ = 2 ^ t * 2 * shortcutStep (shortcutStep^[t] x) := by ring

/-- A start `x ≥ 2^k` needs more than `k - U` steps to fall below `2^U`. -/
theorem lt_of_firstBelow {U x t k : ℕ} (h : hsFirstBelow (2 ^ U) x t) (hx : 2 ^ k ≤ x) :
    k < t + U := by
  have h2 : 2 ^ k < 2 ^ (t + U) :=
    calc 2 ^ k ≤ x := hx
      _ ≤ 2 ^ t * shortcutStep^[t] x := le_two_pow_mul_iterate t x
      _ < 2 ^ t * 2 ^ U := Nat.mul_lt_mul_of_pos_left h.1 (by positivity)
      _ = 2 ^ (t + U) := (pow_add 2 t U).symm
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- **Candidates have not merged by date `k - U`.** With `U = ⌊k^(1/4)⌋`, every candidate of the
octave lies in `G` at every date `r` with `r + U ≤ k`. -/
theorem hsC_subset {k r : ℕ} (hr : r + hsU k ≤ k) :
    hsC k ⊆ (hsOctave k).filter (hsMissedMerger r) := by
  intro n hn
  unfold hsC at hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, candidate_missedMerger hn.2 fun tA tB hA hB => ?_⟩
  have hn1 : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn.1).1
  have ha := lt_of_firstBelow (U := hsU k) hA hn1
  have hb := lt_of_firstBelow (U := hsU k) hB (hn1.trans (by omega))
  exact le_min (by omega) (by omega)

/-- `U^4 ≤ k` for `U = ⌊k^(1/4)⌋`. -/
theorem hsU_pow_four_le (k : ℕ) : hsU k ^ 4 ≤ k := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have h1 : (hsU k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le h0
  have h2 : (hsU k : ℝ) ^ 4 ≤ ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
  have h3 : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  rw [h3] at h2
  exact_mod_cast h2

theorem two_mul_hsU_le {k : ℕ} (hk : 2 ≤ k) : 2 * hsU k ≤ k := by
  have h := hsU_pow_four_le k
  rcases Nat.lt_or_ge (hsU k) 2 with hu | hu
  · omega
  · calc 2 * hsU k ≤ 2 ^ 3 * hsU k := by omega
      _ ≤ hsU k ^ 3 * hsU k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 3)
      _ = hsU k ^ 4 := by ring
      _ ≤ k := h

/-- **The candidate count, exactly bounded by the share.** For `k ≥ 2`:
`|𝒞_k| ≤ 2^k · unmergedShare 1 2 (k - U)`. -/
theorem card_hsC_le_share {k : ℕ} (hk : 2 ≤ k) :
    ((hsC k).card : ℝ) ≤ 2 ^ k * unmergedShare 1 2 (k - hsU k) := by
  have hu := two_mul_hsU_le hk
  have hsub := hsC_subset (k := k) (r := k - hsU k) (by omega)
  rw [← card_unmerged_eq 1 2 (by omega : 1 ≤ k - hsU k) (Nat.sub_le k _)]
  have e : (hsOctave k).filter (hsMissedMerger (k - hsU k)) =
      (hsOctave k).filter (Unmerged 1 2 (k - hsU k)) :=
    Finset.filter_congr (fun n _ => missed_iff _ n)
  rw [e] at hsub
  exact_mod_cast Finset.card_le_card hsub

/-- Rate bookkeeping for a date `r ≥ k / 2`. -/
theorem rate_half {B S : ℝ} {r k : ℕ} (hB : 0 ≤ B) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkr : k ≤ 2 * r)
    (hS : S ≤ B / Real.sqrt r) : (2 : ℝ) ^ k * S ≤ B * Real.sqrt 2 * 2 ^ k / Real.sqrt k := by
  have hr0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hk0 : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hsq : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt r := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hkr)
  have h1 : B / Real.sqrt r ≤ B * Real.sqrt 2 / Real.sqrt k := by
    rw [div_le_div_iff₀ hr0 hk0]
    calc B * Real.sqrt k ≤ B * (Real.sqrt 2 * Real.sqrt r) := mul_le_mul_of_nonneg_left hsq hB
      _ = B * Real.sqrt 2 * Real.sqrt r := by ring
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc (2 : ℝ) ^ k * S ≤ 2 ^ k * (B * Real.sqrt 2 / Real.sqrt k) :=
        mul_le_mul_of_nonneg_left (hS.trans h1) h2
    _ = B * Real.sqrt 2 * 2 ^ k / Real.sqrt k := by ring

/-- **Candidates, unconditionally.** For `k ≥ 2`: `|𝒞_k| ≤ 2^427 √2 · 2^k / √k`. This is the
row `|𝒞_k| = O(2^k / √k)` of the route map (n-60058a36a2), now with no hypothesis. -/
theorem card_hsC_le {k : ℕ} (hk : 2 ≤ k) :
    ((hsC k).card : ℝ) ≤ 2 ^ 427 * Real.sqrt 2 * 2 ^ k / Real.sqrt k := by
  have hu := two_mul_hsU_le hk
  refine (card_hsC_le_share hk).trans ((rate_half (by positivity) (by omega) (by omega)
    (by omega) (unmergedShare_le 1 2 _)).trans (le_of_eq ?_))
  rw [show (2 : ℝ) ^ 427 = 2 ^ 423 * 2 ^ 4 by rw [← pow_add]]
  norm_num

/-- **The open target holds at `δ = 0`.** `|𝒞_k ∩ V| ≤ |𝒞_k| ≤ 2^427 √2 · 2^k / k^(1/2)`.
The route needs `CandidateBound64 δ` for some `δ > 0`. -/
theorem candidateBound64_zero : CandidateBound64 0 := by
  refine ⟨2 ^ 427 * Real.sqrt 2, 2, fun k hk => ?_⟩
  rw [add_zero, ← Real.sqrt_eq_rpow]
  refine le_trans ?_ (card_hsC_le hk)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-! ## 9. The log-offset law: sharp dependence on the shift -/

open PairedWalk

/-! ### 9a. The paired walk at the log-mass scale -/

/-- **Markov property.** `t + n` moves are `t` moves followed by `n` moves. -/
theorem avg_add (t n : ℕ) (f : State → ℝ) (s : State) :
    avg (t + n) f s = avg t (fun u => avg n f u) s := by
  induction t generalizing s with
  | zero => simp only [zero_add, PairedWalk.avg]
  | succ t ih => rw [Nat.add_right_comm, PairedWalk.avg, PairedWalk.avg, ih, ih]

/-- The walk average is linear: constants come out. -/
theorem avg_mul (a : ℝ) (f : State → ℝ) (t : ℕ) (s : State) :
    avg t (fun u => a * f u) s = a * avg t f s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [PairedWalk.avg, PairedWalk.avg, ih, ih]; ring

/-- **Jensen.** `(E f)² ≤ E f²` along the walk. -/
theorem avg_sq_le (f : State → ℝ) (t : ℕ) (s : State) :
    avg t f s ^ 2 ≤ avg t (fun u => f u ^ 2) s := by
  induction t generalizing s with
  | zero => exact le_refl _
  | succ t ih =>
    rw [PairedWalk.avg, PairedWalk.avg]
    nlinarith [ih (lo s), ih (hi s), sq_nonneg (avg t f (lo s) - avg t f (hi s))]

/-- One move raises the mean square grade by at most `1`. -/
theorem grade_sq_step (s : State) :
    (((lo s).1 : ℝ) ^ 2 + ((hi s).1 : ℝ) ^ 2) / 2 ≤ (s.1 : ℝ) ^ 2 + 1 := by
  rcases s with ⟨k, c⟩
  simp only [lo, hi]
  split_ifs with h1 h2
  · simp only; linarith
  · simp only; subst h2; norm_num
  · simp only
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h2)]
    push_cast
    nlinarith

/-- **The grade is diffusive.** `E k_t² ≤ k² + t`. -/
theorem avg_grade_sq (t : ℕ) (s : State) :
    avg t (fun u => (u.1 : ℝ) ^ 2) s ≤ (s.1 : ℝ) ^ 2 + t := by
  induction t generalizing s with
  | zero => simp only [PairedWalk.avg, Nat.cast_zero, add_zero, le_refl]
  | succ t ih =>
    rw [PairedWalk.avg]
    have h1 := ih (lo s)
    have h2 := ih (hi s)
    have h3 := grade_sq_step s
    push_cast
    linarith

/-- **The mean grade after `t` moves is at most `k + √t`.** -/
theorem avg_grade_le (t : ℕ) (s : State) :
    avg t (fun u => (u.1 : ℝ)) s ≤ s.1 + Real.sqrt t := by
  have h := (le_abs_self _).trans
    (Real.abs_le_sqrt ((avg_sq_le (fun u => (u.1 : ℝ)) t s).trans (avg_grade_sq t s)))
  refine h.trans ?_
  have hk : (0 : ℝ) ≤ s.1 := Nat.cast_nonneg _
  have ht := Real.sq_sqrt (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  have ht0 := Real.sqrt_nonneg (t : ℝ)
  calc Real.sqrt ((s.1 : ℝ) ^ 2 + t) ≤ Real.sqrt (((s.1 : ℝ) + Real.sqrt t) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = s.1 + Real.sqrt t := Real.sqrt_sq (by positivity)

/-- The certified size of a state is at most `1 + k + √(|c|/3^k)`. -/
theorem size_le_grade (u : State) : WalletSharpTail.size u ≤ 1 + u.1 + rad u := by
  unfold WalletSharpTail.size WalletCubicRadius.dr
  have hden : (1 : ℝ) ≤ WalletCubicRadius.den u.1 := by
    unfold WalletCubicRadius.den
    exact one_le_pow₀ (by linarith [(Nat.cast_nonneg u.1 : (0 : ℝ) ≤ u.1)])
  have := div_le_self (rad_nn u) hden
  linarith

/-- The average of `1 + k + rad` splits into three averages. -/
theorem avg_split (t : ℕ) (s : State) :
    avg t (fun u => 1 + (u.1 : ℝ) + rad u) s =
      1 + avg t (fun u => (u.1 : ℝ)) s + avg t rad s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [PairedWalk.avg, PairedWalk.avg, PairedWalk.avg, ih, ih]; ring

/-- **Mean size after `t` moves.** `E size(s_t) ≤ 31 + k + √t + (29/30)^t √(|c|/3^k)`. -/
theorem avg_size_le (t : ℕ) (s : State) :
    avg t WalletSharpTail.size s ≤ 31 + s.1 + Real.sqrt t + (29 / 30) ^ t * rad s := by
  have h1 := mono size_le_grade t s
  rw [avg_split] at h1
  have h2 := avg_grade_le t s
  have h3 := radius_many t s
  linarith

/-- **Descent of the mass.** After `t ≥ 15 log(2 + |c|/3^k)` moves the mean radius has lost its
starting value: `(29/30)^t √(|c|/3^k) ≤ 1`. -/
theorem descent (s : State) {t : ℕ} (ht : 15 * Real.log (2 + mass s) ≤ t) :
    (29 / 30 : ℝ) ^ t * rad s ≤ 1 := by
  have hm : 0 ≤ mass s := by unfold PairedWalk.mass; positivity
  set L := Real.log (2 + mass s) with hL
  have hexpL : Real.exp L = 2 + mass s := Real.exp_log (by linarith)
  have h1 : (29 / 30 : ℝ) ≤ Real.exp (-(1 / 30)) := by
    have := Real.add_one_le_exp (-(1 / 30 : ℝ)); linarith
  have h2 : (29 / 30 : ℝ) ^ t ≤ Real.exp (-(t / 30)) := by
    calc (29 / 30 : ℝ) ^ t ≤ Real.exp (-(1 / 30)) ^ t := pow_le_pow_left₀ (by norm_num) h1 t
      _ = Real.exp (-(t / 30)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(t / 30)) ≤ Real.exp (-(L / 2)) := Real.exp_le_exp.mpr (by linarith)
  have e : Real.exp (L / 2) ^ 2 = 2 + mass s := by
    rw [← Real.exp_nat_mul, ← hexpL]; congr 1; push_cast; ring
  have h4 : rad s ≤ Real.exp (L / 2) := by
    calc rad s = Real.sqrt (mass s) := rfl
      _ ≤ Real.sqrt (Real.exp (L / 2) ^ 2) := Real.sqrt_le_sqrt (by rw [e]; linarith)
      _ = Real.exp (L / 2) := Real.sqrt_sq (Real.exp_pos _).le
  calc (29 / 30 : ℝ) ^ t * rad s ≤ Real.exp (-(L / 2)) * Real.exp (L / 2) :=
        mul_le_mul (h2.trans h3) h4 (rad_nn s) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- kelvinleung's certified tail, `WalletSharpTail.sqrt_bound`, as used here. -/
theorem live_le_size {n : ℕ} (hn : 0 < n) (u : State) :
    (n.sqrt : ℝ) * avg n live u ≤ 2 ^ 423 * WalletSharpTail.size u :=
  WalletSharpTail.sqrt_bound n hn u

/-- `1 ≤ √(1 + L)` for `L ≥ 0`. -/
theorem sqrt_one_add {L : ℝ} (hL : 0 ≤ L) : 1 ≤ Real.sqrt (1 + L) := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + L by linarith)
  rwa [Real.sqrt_one] at h

/-- `√x ≤ a √y` from `x ≤ a² y`. -/
theorem sqrt_le_mul_sqrt {x y : ℝ} (a : ℝ) (ha : 0 ≤ a) (h : x ≤ a ^ 2 * y) :
    Real.sqrt x ≤ a * Real.sqrt y := by
  calc Real.sqrt x ≤ Real.sqrt (a ^ 2 * y) := Real.sqrt_le_sqrt h
    _ = a * Real.sqrt y := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha]

/-- `√(t + n) ≤ 3 ⌊√n⌋` once `t ≤ n` and `n ≥ 1`. -/
theorem sqrt_add_le_three {t n : ℕ} (hn : 0 < n) (htn : t ≤ n) :
    Real.sqrt ((t + n : ℕ) : ℝ) ≤ 3 * n.sqrt := by
  have hlt : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have h1 : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr hn
  have hle : t + n ≤ (3 * n.sqrt) ^ 2 := by nlinarith
  calc Real.sqrt ((t + n : ℕ) : ℝ) ≤ Real.sqrt (((3 * n.sqrt : ℕ) : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hle)
    _ = 3 * n.sqrt := by rw [Real.sqrt_sq (by positivity)]; push_cast; ring

/-- Arithmetic step of `walk_le` for long walks. -/
theorem walk_le_arith_long {B a x k S : ℝ} (hB : 0 ≤ B) (hk : 0 ≤ k) (hS : 1 ≤ S)
    (hA : a ≤ 32 + k + 4 * S) (key : x ≤ 3 * (B * a)) : x ≤ B * 2 ^ 7 * (1 + k + S) := by
  have h1 := mul_le_mul_of_nonneg_left hA hB
  have h2 := mul_nonneg hB hk
  have h3 := mul_nonneg hB (by linarith : (0 : ℝ) ≤ S)
  norm_num
  nlinarith

/-- Arithmetic step of `walk_le` for short walks. -/
theorem walk_le_arith_short {B p r k S : ℝ} (hB : 1 ≤ B) (hk : 0 ≤ k) (hS : 1 ≤ S)
    (hp : p ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 6 * S) : p * r ≤ B * 2 ^ 7 * (1 + k + S) := by
  have h1 : p * r ≤ r := by nlinarith
  have h2 : (0 : ℝ) ≤ (B - 1) * (1 + k + S) := mul_nonneg (by linarith) (by linarith)
  norm_num
  nlinarith

/-- **The log-mass law.** From every state `(k, c)` of the paired walk, the walk is still alive
after `N ≥ 1` moves with probability at most `2^430 (1 + k + √(1 + log(2 + |c|/3^k))) / √N`. -/
theorem walk_le (s : State) {N : ℕ} (hN : 1 ≤ N) :
    avg N live s ≤
      2 ^ 430 * (1 + s.1 + Real.sqrt (1 + Real.log (2 + mass s))) / Real.sqrt N := by
  have hm : 0 ≤ mass s := by unfold PairedWalk.mass; positivity
  have hL0 : 0 ≤ Real.log (2 + mass s) := Real.log_nonneg (by linarith)
  have hS := sqrt_one_add hL0
  have hk : (0 : ℝ) ≤ s.1 := Nat.cast_nonneg _
  have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hB1 : (1 : ℝ) ≤ 2 ^ 423 := one_le_pow₀ (by norm_num)
  have hB : (0 : ℝ) ≤ 2 ^ 423 := by positivity
  rw [le_div_iff₀ hNpos, show (2 : ℝ) ^ 430 = 2 ^ 423 * 2 ^ 7 by rw [← pow_add]]
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℕ, 15 * Real.log (2 + mass s) ≤ t ∧
      (t : ℝ) < 15 * Real.log (2 + mass s) + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  rcases lt_or_ge N (2 * t) with hNt | hNt
  · have h2 : Real.sqrt N ≤ 6 * Real.sqrt (1 + Real.log (2 + mass s)) := by
      apply sqrt_le_mul_sqrt 6 (by norm_num)
      have : (N : ℝ) < 2 * t := by exact_mod_cast hNt
      linarith
    exact walk_le_arith_short hB1 hk hS (avg_range N s).2 hNpos.le h2
  · obtain ⟨n, rfl⟩ : ∃ n, N = t + n := ⟨N - t, by omega⟩
    have hn : 0 < n := by omega
    have hns := sqrt_add_le_three hn (by omega : t ≤ n)
    have step : (n.sqrt : ℝ) * avg (t + n) live s ≤ 2 ^ 423 * avg t WalletSharpTail.size s := by
      rw [avg_add, ← avg_mul, ← avg_mul]
      exact mono (fun u => live_le_size hn u) t s
    have hsz := avg_size_le t s
    have hdes := descent s ht1
    have hst : Real.sqrt t ≤ 4 * Real.sqrt (1 + Real.log (2 + mass s)) :=
      sqrt_le_mul_sqrt 4 (by norm_num) (by linarith)
    have hA : avg t WalletSharpTail.size s ≤
        32 + s.1 + 4 * Real.sqrt (1 + Real.log (2 + mass s)) := by linarith
    have h0' := (avg_range (t + n) s).1
    have key : avg (t + n) live s * Real.sqrt ((t + n : ℕ) : ℝ) ≤
        3 * (2 ^ 423 * avg t WalletSharpTail.size s) := by
      calc avg (t + n) live s * Real.sqrt ((t + n : ℕ) : ℝ)
          ≤ avg (t + n) live s * (3 * n.sqrt) := mul_le_mul_of_nonneg_left hns h0'
        _ = 3 * ((n.sqrt : ℝ) * avg (t + n) live s) := by ring
        _ ≤ 3 * (2 ^ 423 * avg t WalletSharpTail.size s) := by
          exact mul_le_mul_of_nonneg_left step (by norm_num)
    exact walk_le_arith_long hB hk hS hA key

/-- **The walk keeps a dyadic offset for its whole length.** From `(0, 2^b q)` with `q ≠ 0` the
walk is alive after `N ≤ b` moves with probability `1`: each move halves the power of two. -/
theorem avg_live_pow_two : ∀ (N b : ℕ) (q : ℤ), q ≠ 0 → N ≤ b →
    avg N live ((0 : ℕ), 2 ^ b * q) = 1
  | 0, b, q, hq, _ => by
    simp only [PairedWalk.avg, PairedWalk.live]
    rw [ite_eq_right]
    intro h
    simp only [Prod.mk.injEq, true_and, mul_eq_zero, pow_eq_zero_iff', ne_eq] at h
    rcases h with h | h
    · exact absurd h.1 (by norm_num)
    · exact hq h
  | N + 1, b, q, hq, hN => by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have e : (2 : ℤ) ^ (b' + 1) * q = 2 * (2 ^ b' * q) := by ring
    have hmod : (2 * (2 ^ b' * q) : ℤ) % 2 = 0 := Int.mul_emod_right _ _
    have hlo : lo ((0 : ℕ), 2 ^ (b' + 1) * q) = ((0 : ℕ), 2 ^ b' * q) := by
      simp only [lo]
      rw [e, ite_eq_left hmod, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hhi : hi ((0 : ℕ), 2 ^ (b' + 1) * q) = ((0 : ℕ), 2 ^ b' * (3 * q)) := by
      simp only [hi]
      rw [e, ite_eq_left hmod, show (3 * (2 * (2 ^ b' * q)) + 1 - 3 ^ 0 : ℤ) =
        2 * (2 ^ b' * (3 * q)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    rw [PairedWalk.avg, hlo, hhi, avg_live_pow_two N b' q hq (by omega),
      avg_live_pow_two N b' (3 * q) (by omega) (by omega)]
    norm_num

/-- **The `√log` mass dependence of `walk_le` is optimal.** If
`avg N live s ≤ C (1 + k + g(mass s)) / √N` for every state and `N ≥ 1`, then
`√j ≤ C (1 + g(2^j))` for every `j ≥ 1`: the state `(0, 2^j)` survives `j` moves surely. -/
theorem walk_optimal {C : ℝ} {g : ℝ → ℝ}
    (h : ∀ (s : State) (N : ℕ), 1 ≤ N → avg N live s ≤ C * (1 + s.1 + g (mass s)) / Real.sqrt N)
    {j : ℕ} (hj : 1 ≤ j) : Real.sqrt j ≤ C * (1 + g (2 ^ j)) := by
  have h1 := h ((0 : ℕ), 2 ^ j * 1) j hj
  rw [avg_live_pow_two j j 1 one_ne_zero le_rfl] at h1
  have hm : mass ((0 : ℕ), (2 : ℤ) ^ j * 1) = 2 ^ j := by
    unfold PairedWalk.mass
    simp only [mul_one, Int.natAbs_pow, pow_zero, div_one]
    norm_num
  rw [hm] at h1
  have hs : (0 : ℝ) < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
  rw [le_div_iff₀ hs, one_mul] at h1
  simpa using h1

/-! ### 9b. Frozen pairs and fixed shifts -/

/-- `2 T x = 3^e x + e`, with `e ∈ {0, 1}` the parity bit of `x`. -/
theorem two_mul_step (x : ℕ) :
    2 * shortcutStep x = 3 ^ shortcutOddCount 1 x * x + shortcutOddCount 1 x := by
  simp only [shortcutOddCount, shortcutStep]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    simp only [pow_zero, one_mul, add_zero]
    omega
  · simp only [zero_add, pow_one]
    rw [Nat.not_even_iff_odd] at h
    obtain ⟨m, rfl⟩ := h
    omega

/-- The integer core of the offset bound: with `2x = B (w + Q) + b`, `2y = A (v + 1) + a`,
`P A = B Q`, `a, b ≤ 1`, `A ≤ 3` and `P ≥ 1`, the offset satisfies
`|x - P y| Q ≤ P (2 |w - Q v| + Q)`. -/
theorem offset_core {x y v w a b A B P Q : ℕ} (hx : 2 * x = B * (w + Q) + b)
    (hy : 2 * y = A * (v + 1) + a) (hPA : P * A = B * Q) (ha : a ≤ 1) (hb : b ≤ 1)
    (hA : A ≤ 3) (hP : 1 ≤ P) :
    ((x : ℤ) - P * y).natAbs * Q ≤ P * (2 * ((w : ℤ) - Q * v).natAbs + Q) := by
  have hx' : (2 * x : ℤ) = B * (w + Q) + b := by exact_mod_cast hx
  have hy' : (2 * y : ℤ) = A * (v + 1) + a := by exact_mod_cast hy
  have hPA' : (P * A : ℤ) = B * Q := by exact_mod_cast hPA
  have e : 2 * ((x : ℤ) - P * y) = B * ((w : ℤ) - Q * v) + (b - P * a) := by
    linear_combination hx' - (P : ℤ) * hy' - ((v : ℤ) + 1) * hPA'
  have ha' : (a : ℤ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℤ) ≤ 1 := by exact_mod_cast hb
  have hA' : (A : ℤ) ≤ 3 := by exact_mod_cast hA
  have hP' : (1 : ℤ) ≤ P := by exact_mod_cast hP
  have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg _
  have hQ0 : (0 : ℤ) ≤ Q := Nat.cast_nonneg _
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
  have hbPa : |(b : ℤ) - P * a| ≤ P := by
    rw [abs_le]; constructor <;> nlinarith
  have h2 : 2 * |(x : ℤ) - P * y| ≤ B * |(w : ℤ) - Q * v| + P := by
    have := abs_add_le ((B : ℤ) * ((w : ℤ) - Q * v)) ((b : ℤ) - P * a)
    rw [← e, abs_mul, abs_mul, abs_of_nonneg hB0, abs_two] at this
    linarith
  have hZ := abs_nonneg ((w : ℤ) - Q * v)
  have hX := abs_nonneg ((x : ℤ) - P * y)
  have key : |(x : ℤ) - P * y| * Q ≤ P * (2 * |(w : ℤ) - Q * v| + Q) := by
    have h3 : 2 * |(x : ℤ) - P * y| * Q ≤ (B * |(w : ℤ) - Q * v| + P) * Q :=
      mul_le_mul_of_nonneg_right h2 hQ0
    have h4 : (B * |(w : ℤ) - Q * v| + P) * Q = P * A * |(w : ℤ) - Q * v| + P * Q := by
      rw [hPA']; ring
    have h5 : (P : ℤ) * A * |(w : ℤ) - Q * v| ≤ P * 3 * |(w : ℤ) - Q * v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (by linarith)) hZ
    have h6 : (0 : ℤ) ≤ P * |(w : ℤ) - Q * v| := mul_nonneg (by linarith) hZ
    have h7 : (0 : ℤ) ≤ P * Q := mul_nonneg (by linarith) hQ0
    nlinarith
  have c1 := Int.natCast_natAbs ((x : ℤ) - P * y)
  have c2 := Int.natCast_natAbs ((w : ℤ) - Q * v)
  rw [← c1, ← c2] at key
  exact_mod_cast key

/-- The offset bound in `ℝ`: `|x - P y| ≤ P (1 + 2 |w - Q v| / Q)`. -/
theorem offset_real {x y v w a b A B P Q : ℕ} (hx : 2 * x = B * (w + Q) + b)
    (hy : 2 * y = A * (v + 1) + a) (hPA : P * A = B * Q) (ha : a ≤ 1) (hb : b ≤ 1)
    (hA : A ≤ 3) (hP : 1 ≤ P) (hQ : 0 < Q) :
    ((((x : ℤ) - P * y).natAbs : ℕ) : ℝ) ≤
      P * (1 + 2 * ((((w : ℤ) - Q * v).natAbs : ℕ) : ℝ) / Q) := by
  have h := offset_core hx hy hPA ha hb hA hP
  have h' : ((((x : ℤ) - P * y).natAbs : ℕ) : ℝ) * Q ≤
      P * (2 * ((((w : ℤ) - Q * v).natAbs : ℕ) : ℝ) + Q) := by exact_mod_cast h
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [show (P : ℝ) * (1 + 2 * ((((w : ℤ) - Q * v).natAbs : ℕ) : ℝ) / Q) =
    P * (2 * ((((w : ℤ) - Q * v).natAbs : ℕ) : ℝ) + Q) / Q by field_simp; ring]
  rw [le_div_iff₀ hQ']
  exact h'

/-- **The walk state of a frozen pair.** The frozen pair `(v, w, Δ)` is the pair
`(x, 3^Δ x + (w - 3^Δ v))` on odd starts. After one step its two arms are related by a walk state
of grade at most `Δ + 1` and mass at most `1 + 2 |w - 3^Δ v| / 3^Δ` (in one order or the other). -/
theorem frozen_state (v w Δ : ℕ) : ∃ s : State,
    (Holds s (FrozenPairLaw.lowArm v) (FrozenPairLaw.highArm w Δ) ∨
      Holds s (FrozenPairLaw.highArm w Δ) (FrozenPairLaw.lowArm v)) ∧
    s.1 ≤ Δ + 1 ∧ mass s ≤ 1 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ := by
  have ha1 := FrozenPairLaw.oc_le (v + 1)
  have hb1 := FrozenPairLaw.oc_le (w + 3 ^ Δ)
  have hx := two_mul_step (w + 3 ^ Δ)
  have hy := two_mul_step (v + 1)
  rw [← FrozenPairLaw.highArm_base] at hx
  rw [← FrozenPairLaw.lowArm_base] at hy
  have hA3 : 3 ^ shortcutOddCount 1 (v + 1) ≤ 3 := by
    calc 3 ^ shortcutOddCount 1 (v + 1) ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) ha1
      _ = 3 := by norm_num
  rcases le_or_gt (shortcutOddCount 1 (v + 1)) (shortcutOddCount 1 (w + 3 ^ Δ) + Δ) with h | h
  · set k := shortcutOddCount 1 (w + 3 ^ Δ) + Δ - shortcutOddCount 1 (v + 1) with hk
    have scale : (FrozenPairLaw.highArm w Δ).slope = 3 ^ k * (FrozenPairLaw.lowArm v).slope := by
      rw [FrozenPairLaw.highArm_slope, FrozenPairLaw.lowArm_slope, ← pow_add]; congr 1; omega
    refine ⟨_, Or.inl (FrozenPairLaw.holds_of_scale scale), by simp only; omega, ?_⟩
    have hPA : 3 ^ k * 3 ^ shortcutOddCount 1 (v + 1) =
        3 ^ shortcutOddCount 1 (w + 3 ^ Δ) * 3 ^ Δ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have core := offset_real hx hy hPA ha1 hb1 hA3 (Nat.one_le_pow _ _ (by norm_num))
      (by positivity : 0 < 3 ^ Δ)
    push_cast at core
    unfold PairedWalk.mass
    simp only
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hΔ : Δ = 0 := by omega
    subst hΔ
    have he1 : shortcutOddCount 1 (v + 1) = 1 := by omega
    have he2 : shortcutOddCount 1 (w + 3 ^ 0) = 0 := by omega
    have scale : (FrozenPairLaw.lowArm v).slope = 3 ^ 1 * (FrozenPairLaw.highArm w 0).slope := by
      rw [FrozenPairLaw.highArm_slope, FrozenPairLaw.lowArm_slope, he1, he2]; norm_num
    refine ⟨_, Or.inr (FrozenPairLaw.holds_of_scale scale), by simp only; omega, ?_⟩
    rw [he1] at hy
    rw [he2] at hx
    have hy' : 2 * (FrozenPairLaw.lowArm v).base = 3 * (v + 1) + 1 := by rw [hy]; norm_num
    have hx' : 2 * (FrozenPairLaw.highArm w 0).base = 1 * (w + 1) + 0 := by rw [hx]; norm_num
    have core := offset_real hy' hx' (by norm_num : 3 * 1 = 3 * 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num : 0 < 1)
    push_cast at core
    have hsym : (((v : ℤ) - 1 * w).natAbs : ℝ) = (((w : ℤ) - 3 ^ 0 * v).natAbs : ℝ) := by
      rw [pow_zero, one_mul, one_mul, ← Int.natAbs_neg, neg_sub]
    unfold PairedWalk.mass
    simp only
    rw [div_le_iff₀ (by positivity)]
    push_cast at hsym ⊢
    rw [← hsym]
    norm_num at core ⊢
    linarith

/-- The tail of a frozen pair at clock `d + 1` is the survival of its walk state after `d`
moves. -/
theorem tail_succ_eq {v w Δ : ℕ} {s : State}
    (h : Holds s (FrozenPairLaw.lowArm v) (FrozenPairLaw.highArm w Δ) ∨
      Holds s (FrozenPairLaw.highArm w Δ) (FrozenPairLaw.lowArm v)) (d : ℕ) :
    FrozenPairLaw.tail v w Δ (d + 1) = avg d live s := by
  rw [FrozenPairLaw.tail_eq]
  unfold PairedWalk.fraction
  rcases h with h | h
  · rw [PairedWalk.exact_count h, mul_div_cancel_left₀ _ (by positivity)]; ring
  · rw [PairedWalk.swap_count, PairedWalk.exact_count h, mul_div_cancel_left₀ _ (by positivity)]
    ring

/-- Raising the numerator of a bound `B X / d`. -/
theorem le_of_num_le {B X Y a d : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (h : a ≤ B * X / d)
    (hXY : X ≤ Y) : a ≤ B * Y / d :=
  h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXY hB) hd)

/-- **Frozen pairs at clock `d + 1`.** For `d ≥ 1`, with `N = |w - 3^Δ v|`,
`tail v w Δ (d + 1) ≤ 2^430 (2 + Δ + √(1 + log(3 + 2N/3^Δ))) / √d`. -/
theorem tail_succ_le_log (v w Δ : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    FrozenPairLaw.tail v w Δ (d + 1) ≤ 2 ^ 430 * (2 + Δ + Real.sqrt (1 + Real.log
      (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ))) / Real.sqrt d := by
  obtain ⟨s, hs, hk, hm⟩ := frozen_state v w Δ
  rw [tail_succ_eq hs]
  have hm0 : 0 ≤ mass s := by unfold PairedWalk.mass; positivity
  have hlog : Real.log (2 + mass s) ≤
      Real.log (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq := Real.sqrt_le_sqrt (show 1 + Real.log (2 + mass s) ≤ 1 + Real.log
      (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ) by linarith)
  have hk' : (s.1 : ℝ) ≤ Δ + 1 := by exact_mod_cast hk
  exact le_of_num_le (by positivity) (Real.sqrt_nonneg _) (walk_le s hd) (by linarith)

/-- **The log-offset law for frozen pairs.** For every frozen pair and clock `D`, with
`N = |w - 3^Δ v|`: `tail v w Δ D ≤ 2^431 (2 + Δ + √(1 + log(3 + 2N/3^Δ))) / √D`. -/
theorem tail_le_log (v w Δ D : ℕ) :
    FrozenPairLaw.tail v w Δ D ≤ 2 ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log
      (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ))) / Real.sqrt D := by
  set X := 2 + (Δ : ℝ) + Real.sqrt (1 + Real.log
      (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ)) with hX
  have hX1 : 2 ≤ X := by
    rw [hX]
    have := Real.sqrt_nonneg (1 + Real.log (3 + 2 * (((w : ℤ) - 3 ^ Δ * v).natAbs : ℝ) / 3 ^ Δ))
    have := (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)
    linarith
  have hB : (1 : ℝ) ≤ 2 ^ 430 := one_le_pow₀ (by norm_num)
  rcases Nat.lt_or_ge D 2 with hD | hD
  · interval_cases D
    · rw [FrozenPairLaw.tail_zero_index]
      simp only [Nat.cast_zero, Real.sqrt_zero, div_zero, le_refl]
    · simp only [Nat.cast_one, Real.sqrt_one, div_one]
      have h1 := FrozenPairLaw.tail_le_one v w Δ 1
      rw [show (2 : ℝ) ^ 431 = 2 ^ 430 * 2 by rw [pow_succ]]
      generalize (2 : ℝ) ^ 430 = B at hB ⊢
      nlinarith
  · obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    have hd : 1 ≤ d := by omega
    have h := tail_succ_le_log v w Δ hd
    rw [← hX] at h
    have hsd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have hsD : Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt d := by
      apply sqrt_le_mul_sqrt 2 (by norm_num)
      push_cast
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hsD0 : (0 : ℝ) < Real.sqrt ((d + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsD0]
    rw [le_div_iff₀ hsd] at h
    have ht0 := FrozenPairLaw.tail_nonneg v w Δ (d + 1)
    rw [show (2 : ℝ) ^ 431 = 2 ^ 430 * 2 by rw [pow_succ]]
    generalize (2 : ℝ) ^ 430 = B at hB h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsD ht0]

/-- **The log-offset law for every fixed shift.** For all `Δ, c, r`:
`unmergedShare Δ c r ≤ 2^431 (2 + Δ + √(1 + log(3 + 2c/3^Δ))) / √r`. Linear in the gap `Δ`
(sharp: `le_unmergedShare_gap`) and `√log` in the offset (sharp: `log_shift_optimal`). -/
theorem unmergedShare_le_log (Δ c r : ℕ) :
    unmergedShare Δ c r ≤
      2 ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) / Real.sqrt r := by
  unfold unmergedShare
  have h1 := tail_le_log 0 c Δ r
  have h2 := tail_le_log 1 (c + 3 ^ Δ) Δ r
  have e1 : (((c : ℤ) - 3 ^ Δ * ((0 : ℕ) : ℤ)).natAbs : ℝ) = c := by
    simp only [Nat.cast_zero, mul_zero, sub_zero, Int.natAbs_natCast]
  have e2 : ((((c + 3 ^ Δ : ℕ) : ℤ) - 3 ^ Δ * ((1 : ℕ) : ℤ)).natAbs : ℝ) = c := by
    rw [show (((c + 3 ^ Δ : ℕ) : ℤ) - 3 ^ Δ * ((1 : ℕ) : ℤ)) = (c : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
  rw [e1] at h1
  rw [e2] at h2
  generalize (2 : ℝ) ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) /
    Real.sqrt r = B at h1 h2 ⊢
  linarith

/-- **The shift law (S).** For every shift `e` and date `m`:
`unmergedShare 0 e m ≤ 2^434 √((1 + log(2 + e)) / (m + 1))`. This is the input (S) of the tie
estimate (n-2af769455a): the density of `z mod 2^m` whose signature `(T^m z, J_m z)` differs from
that of `z + e`. -/
theorem unmergedShare_shift_le (e m : ℕ) :
    unmergedShare 0 e m ≤ 2 ^ 434 * Real.sqrt ((1 + Real.log (2 + e)) / (m + 1)) := by
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hL0 : 0 ≤ Real.log (2 + e) := Real.log_nonneg (by linarith)
  have hS := sqrt_one_add hL0
  have hB : (1 : ℝ) ≤ 2 ^ 431 := one_le_pow₀ (by norm_num)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.sqrt_div (by linarith), show (2 : ℝ) ^ 434 = 2 ^ 431 * 8 by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := unmergedShare_le_one 0 e 0
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    generalize (2 : ℝ) ^ 431 = B at hB ⊢
    nlinarith
  · have h := unmergedShare_le_log 0 e m
    simp only [pow_zero, div_one, Nat.cast_zero, add_zero] at h
    -- `√(1 + log(3 + 2e)) ≤ 2 √(1 + log(2 + e))`
    have hlog : Real.log (3 + 2 * e) ≤ 1 + Real.log (2 + e) := by
      have h3 : Real.log (3 + 2 * e) ≤ Real.log (2 * (2 + e)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hs2 : Real.sqrt (1 + Real.log (3 + 2 * e)) ≤ 2 * Real.sqrt (1 + Real.log (2 + e)) :=
      sqrt_le_mul_sqrt 2 (by norm_num) (by linarith)
    have hnum : 2 + Real.sqrt (1 + Real.log (3 + 2 * e)) ≤
        4 * Real.sqrt (1 + Real.log (2 + e)) := by linarith
    have hsm : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
    have hsm1 : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt m := by
      apply sqrt_le_mul_sqrt 2 (by norm_num)
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hsm1' : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
    rw [le_div_iff₀ hsm] at h
    rw [mul_div_assoc', le_div_iff₀ hsm1']
    have h0 := unmergedShare_nonneg 0 e m
    generalize (2 : ℝ) ^ 431 = B at hB h ⊢
    have hS0 : (0 : ℝ) ≤ Real.sqrt (1 + Real.log (2 + e)) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsm1 h0, mul_le_mul_of_nonneg_left hnum
      (by linarith : (0 : ℝ) ≤ B)]

/-- With no gap, a pair is unmerged exactly when the signatures `(T^m n, J m n)` of `n` and
`n + e` differ. -/
theorem unmerged_zero_iff (e m n : ℕ) :
    Unmerged 0 e m n ↔ (shortcutStep^[m] n ≠ shortcutStep^[m] (n + e) ∨
      RecordInequality.J m n ≠ RecordInequality.J m (n + e)) := by
  simp only [Unmerged, pow_zero, one_mul, zero_add]

/-- **(S) on windows of full periods.** For every shift `e`, date `m ≥ 1`, start `a` and number
of periods `q`, at most `2^434 √((1 + log(2 + e)) / (m + 1)) · q 2^m` numbers `n ∈ [a, a + q 2^m)`
have a signature `(T^m n, J m n)` different from that of `n + e`. (A displacement `-e` is the
same count: `(n, n - e)` is the pair `(n', n' + e)` with `n' = n - e`.) -/
theorem card_signature_ne_le (e : ℕ) {m : ℕ} (hm : 1 ≤ m) (a q : ℕ) :
    (((Finset.Ico a (a + 2 ^ m * q)).filter (fun n =>
        shortcutStep^[m] n ≠ shortcutStep^[m] (n + e) ∨
          RecordInequality.J m n ≠ RecordInequality.J m (n + e))).card : ℝ) ≤
      2 ^ 434 * Real.sqrt ((1 + Real.log (2 + e)) / (m + 1)) * (q * 2 ^ m) := by
  have h := card_unmerged_window 0 e hm a q
  rw [Finset.filter_congr (fun n _ => unmerged_zero_iff e m n)] at h
  rw [h]
  have hS := unmergedShare_shift_le e m
  have hq : (0 : ℝ) ≤ q * 2 ^ m := by positivity
  calc (q : ℝ) * 2 ^ m * unmergedShare 0 e m = unmergedShare 0 e m * (q * 2 ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hS hq

/-! ### 9c. Sharpness, and the two-sided gap law -/

/-- A shift `2^j` keeps the pair `(n, n + 2^j)` apart for `j` steps: the two arms run through the
same parities and stay `3^(J m n) 2^(j - m)` apart at every date `m ≤ j`. -/
theorem unmerged_pow_two {j m : ℕ} (hmj : m ≤ j) (n : ℕ) : Unmerged 0 (2 ^ j) m n := by
  left
  have e : 3 ^ 0 * n + 2 ^ j = n + 2 ^ m * 2 ^ (j - m) := by
    rw [pow_zero, one_mul, ← pow_add, Nat.add_sub_cancel' hmj]
  rw [e, (lift m n (2 ^ (j - m))).1]
  have : 0 < 3 ^ RecordInequality.J m n * 2 ^ (j - m) := by positivity
  omega

/-- **The shift `2^j` is unmerged on every residue up to date `j`:**
`unmergedShare 0 (2^j) m = 1` for `1 ≤ m ≤ j`. -/
theorem unmergedShare_pow_two {j m : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) :
    unmergedShare 0 (2 ^ j) m = 1 := by
  have h := card_unmerged_range_eq 0 (2 ^ j) hm
  rw [Finset.filter_true_of_mem (fun n _ => unmerged_pow_two hmj n), Finset.card_range] at h
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  push_cast at h
  field_simp at h
  linarith

/-- **The `√log` dependence on the offset is optimal.** If a bound
`unmergedShare 0 e m ≤ C g(e) / √m` holds for every shift `e` and date `m ≥ 1`, then
`√j ≤ C g(2^j)` for every `j ≥ 1`. So `g(e)` grows at least like `√(log₂ e) / C`, the order of
`unmergedShare_shift_le`. -/
theorem log_shift_optimal {C : ℝ} {g : ℕ → ℝ}
    (h : ∀ e m : ℕ, 1 ≤ m → unmergedShare 0 e m ≤ C * g e / Real.sqrt m) {j : ℕ} (hj : 1 ≤ j) :
    Real.sqrt j ≤ C * g (2 ^ j) := by
  have h1 := h (2 ^ j) j hj
  rw [unmergedShare_pow_two hj le_rfl] at h1
  have hs : (0 : ℝ) < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
  rw [le_div_iff₀ hs, one_mul] at h1
  exact h1

/-- **The gap dependence is linear, and that is optimal.** If a bound
`unmergedShare Δ 0 r ≤ C g(Δ) / √r` holds for every gap `Δ` and date `r ≥ 1`, then
`(Δ - 1) / 2 ≤ C g(Δ)` for every `Δ ≥ 2`. -/
theorem gap_optimal {C : ℝ} {g : ℕ → ℝ}
    (h : ∀ Δ r : ℕ, 1 ≤ r → unmergedShare Δ 0 r ≤ C * g Δ / Real.sqrt r) {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ((Δ : ℝ) - 1) / 2 ≤ C * g Δ := by
  have hr : 1 ≤ (Δ - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h1 := (le_unmergedShare_gap hΔ 0 hr).trans (h Δ ((Δ - 1) ^ 2) hr)
  have hD : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hD1 : (1 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  push_cast [Nat.cast_pow, hD] at h1
  rw [show ((Δ : ℝ) - 1) ^ 2 + 3 * ((Δ : ℝ) - 1) ^ 2 = (2 * ((Δ : ℝ) - 1)) ^ 2 by ring,
    Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith)] at h1
  have e : ((Δ : ℝ) - 1) / (2 * ((Δ : ℝ) - 1)) = 1 / 2 := by field_simp
  rw [e, le_div_iff₀ (by linarith)] at h1
  linarith

/-- **Two-sided gap law.** For `Δ ≥ 2`, `c ≤ 3^Δ` and `r ≥ 1`, the share is of order
`Δ / max(Δ, √r)`: `Δ / (4 max(Δ, √r)) ≤ unmergedShare Δ c r ≤ 2^433 Δ / max(Δ, √r)`. -/
theorem unmergedShare_gap_law {Δ c r : ℕ} (hΔ : 2 ≤ Δ) (hc : c ≤ 3 ^ Δ) (hr : 1 ≤ r) :
    (Δ : ℝ) / (4 * max (Δ : ℝ) (Real.sqrt r)) ≤ unmergedShare Δ c r ∧
      unmergedShare Δ c r ≤ 2 ^ 433 * Δ / max (Δ : ℝ) (Real.sqrt r) := by
  have hΔ' : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hsr : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hM : (Δ : ℝ) ≤ max (Δ : ℝ) (Real.sqrt r) := le_max_left _ _
  have hM' : Real.sqrt r ≤ max (Δ : ℝ) (Real.sqrt r) := le_max_right _ _
  have hMpos : (0 : ℝ) < max (Δ : ℝ) (Real.sqrt r) := by linarith
  constructor
  · have h := le_unmergedShare_gap hΔ c hr
    have hrr : (r : ℝ) ≤ max (Δ : ℝ) (Real.sqrt r) ^ 2 := by
      have := Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
      nlinarith
    have hden : Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * r) ≤ 2 * max (Δ : ℝ) (Real.sqrt r) := by
      rw [show (2 : ℝ) * max (Δ : ℝ) (Real.sqrt r) =
        Real.sqrt ((2 * max (Δ : ℝ) (Real.sqrt r)) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hden0 : 0 < Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * r) := Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < r := by exact_mod_cast hr
      positivity)
    calc (Δ : ℝ) / (4 * max (Δ : ℝ) (Real.sqrt r))
        ≤ ((Δ : ℝ) - 1) / (2 * max (Δ : ℝ) (Real.sqrt r)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      _ ≤ ((Δ : ℝ) - 1) / Real.sqrt (((Δ : ℝ) - 1) ^ 2 + 3 * r) :=
          div_le_div_of_nonneg_left (by linarith) hden0 hden
      _ ≤ unmergedShare Δ c r := h
  · have h := unmergedShare_le_log Δ c r
    have h1 := unmergedShare_le_one Δ c r
    have hlog : Real.log (3 + 2 * c / 3 ^ Δ) ≤ 4 := by
      have h3 : (2 : ℝ) * c / 3 ^ Δ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (c : ℝ) ≤ 3 ^ Δ := by exact_mod_cast hc
        linarith
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 + 2 * c / 3 ^ Δ by positivity)
      linarith
    have hs : Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ)) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hB : (1 : ℝ) ≤ 2 ^ 431 := one_le_pow₀ (by norm_num)
    rw [show (2 : ℝ) ^ 433 = 2 ^ 431 * 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]]
    rw [le_div_iff₀ hMpos]
    rw [le_div_iff₀ hsr] at h
    have h0 := unmergedShare_nonneg Δ c r
    generalize (2 : ℝ) ^ 431 = B at hB h ⊢
    rcases le_total (Δ : ℝ) (Real.sqrt r) with hle | hle
    · rw [max_eq_right hle]
      have hS0 : (0 : ℝ) ≤ Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ)) := Real.sqrt_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ B)]
    · rw [max_eq_left hle]
      nlinarith

/-- **Labels split rarely, with the log-offset constant.** For an orbit-invariant label `g`,
every shift and `k ≥ 1`: at most `2^431 (2 + Δ + √(1 + log(3 + 2c/3^Δ))) · 2^k / √k` numbers of
the octave have `g n ≠ g (3^Δ n + c)`. -/
theorem card_label_ne_le_log {β : Type*} [DecidableEq β] {g : ℕ → β}
    (hg : ∀ y, g (shortcutStep y) = g y) (Δ c : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (((hsOctave k).filter (fun n => g n ≠ g (3 ^ Δ * n + c))).card : ℝ) ≤
      2 ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) * 2 ^ k /
        Real.sqrt k := by
  refine (card_label_ne_le_share hg Δ c hk le_rfl).trans ?_
  have h := unmergedShare_le_log Δ c k
  generalize (2 : ℝ) ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) = B at h ⊢
  have hk2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * unmergedShare Δ c k
      ≤ 2 ^ k * (B / Real.sqrt k) := mul_le_mul_of_nonneg_left h hk2
    _ = B * 2 ^ k / Real.sqrt k := by ring

/-- **Octave count, with the log-offset constant.** For `r, k ≥ 1`: at most
`2^431 (2 + Δ + √(1 + log(3 + 2c/3^Δ))) · 2^k / √(min r k)` numbers of the octave have an
unmerged pair at date `r`. -/
theorem card_unmerged_le_log (Δ c : ℕ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (((hsOctave k).filter (Unmerged Δ c r)).card : ℝ) ≤
      2 ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) * 2 ^ k /
        Real.sqrt (min r k : ℕ) := by
  refine (card_unmerged_le_share Δ c hr hk).trans ?_
  have h := unmergedShare_le_log Δ c (min r k)
  generalize (2 : ℝ) ^ 431 * (2 + Δ + Real.sqrt (1 + Real.log (3 + 2 * c / 3 ^ Δ))) = B at h ⊢
  have hk2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * unmergedShare Δ c (min r k)
      ≤ 2 ^ k * (B / Real.sqrt (min r k : ℕ)) := mul_le_mul_of_nonneg_left h hk2
    _ = B * 2 ^ k / Real.sqrt (min r k : ℕ) := by ring

/-! ### 9d. The ladder `(n, 3^a n)`, `a ≤ H` -/

/-- **Links compose.** If `(n, 3^(a+1) n)` has not merged by date `r`, then `(n, 3^a n)` or the
link `(3^a n, 3^(a+1) n)` has not merged by date `r`. -/
theorem unmerged_ladder_succ {a r n : ℕ} (h : Unmerged (a + 1) 0 r n) :
    Unmerged a 0 r n ∨ Unmerged 1 0 r (3 ^ a * n) := by
  have e : 3 ^ 1 * (3 ^ a * n) = 3 ^ (a + 1) * n := by ring
  simp only [Unmerged, add_zero, e] at h ⊢
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  rcases h with h | h
  · exact h (hc.1.1.trans hc.2.1)
  · exact h (by rw [hc.1.2, hc.2.2]; omega)

/-- **The ladder.** If `(n, 3^a n)` has not merged by date `r` for some `a ≤ H`, then one of the
`H` links `(3^i n, 3^(i+1) n)`, `i < H`, has not merged by date `r`. -/
theorem unmerged_ladder {H r n : ℕ} (h : ∃ a ≤ H, Unmerged a 0 r n) :
    ∃ i < H, Unmerged 1 0 r (3 ^ i * n) := by
  obtain ⟨a, haH, ha⟩ := h
  induction a with
  | zero => simp [Unmerged] at ha
  | succ a ih =>
    rcases unmerged_ladder_succ ha with h' | h'
    · exact ih (by omega) h'
    · exact ⟨a, by omega, h'⟩

/-- Multiplying by `3^i` does not increase the count of a `2^r`-periodic set over one period. -/
theorem card_filter_mul_le {Q : ℕ → Prop} [DecidablePred Q] {r : ℕ}
    (hQ : ∀ n, Q (n + 2 ^ r) ↔ Q n) (i : ℕ) :
    ((Finset.range (2 ^ r)).filter (fun n => Q (3 ^ i * n))).card ≤
      ((Finset.range (2 ^ r)).filter Q).card := by
  have hper : ∀ t n, Q (n + 2 ^ r * t) ↔ Q n := by
    intro t
    induction t with
    | zero => intro n; simp
    | succ t ih => intro n; rw [mul_add, mul_one, ← add_assoc, hQ, ih]
  apply Finset.card_le_card_of_injOn (fun n => 3 ^ i * n % 2 ^ r)
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have := hper (3 ^ i * n / 2 ^ r) (3 ^ i * n % 2 ^ r)
    rw [Nat.mod_add_div] at this
    exact this.mp hn.2
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    have h1 : 3 ^ i * a ≡ 3 ^ i * b [MOD 2 ^ r] := hab
    have hcop : (2 ^ r).gcd (3 ^ i) = 1 := Nat.Coprime.pow _ _ (by norm_num)
    exact (Nat.ModEq.cancel_left_of_coprime hcop h1).eq_of_lt_of_lt ha.1 hb.1

/-- **The ladder count.** For `r ≥ 1` and every `H`, at most `H · 2^r · unmergedShare 1 0 r`
residues `n < 2^r` have some `a ≤ H` with `(n, 3^a n)` unmerged at date `r`. -/
theorem card_ladder_le_share (H : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (((Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n)).card : ℝ) ≤
      H * (2 ^ r * unmergedShare 1 0 r) := by
  rw [← card_unmerged_range_eq 1 0 hr]
  have hsub : (Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n) ⊆
      (Finset.range H).biUnion (fun i => (Finset.range (2 ^ r)).filter
        (fun n => Unmerged 1 0 r (3 ^ i * n))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨i, hi, hi'⟩ := unmerged_ladder hn.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_filter.mpr ⟨hn.1, hi'⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ i ∈ Finset.range H, ((Finset.range (2 ^ r)).filter
      (fun n => Unmerged 1 0 r (3 ^ i * n))).card ≤
      ∑ i ∈ Finset.range H, ((Finset.range (2 ^ r)).filter (Unmerged 1 0 r)).card :=
    Finset.sum_le_sum (fun i _ => card_filter_mul_le (unmerged_periodic 1 0 r) i)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  exact_mod_cast h1.trans h2

/-- **The ladder law.** For `H ≥ 2` and `r ≥ 1`, the share of residues `n mod 2^r` for which some
pair `(n, 3^a n)`, `a ≤ H`, has not merged by date `r` lies between
`(H - 1) / √((H - 1)² + 3r)` and `2^427 H / √r`. For `H ≤ √r` both bounds are of order `H / √r`:
the cost of merging a whole ladder of `H` grades is that of `H` links, and no less. -/
theorem ladder_law {H r : ℕ} (hH : 2 ≤ H) (hr : 1 ≤ r) :
    ((H : ℝ) - 1) / Real.sqrt (((H : ℝ) - 1) ^ 2 + 3 * r) ≤
        (((Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n)).card : ℝ) /
          2 ^ r ∧
      (((Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n)).card : ℝ) /
          2 ^ r ≤ 2 ^ 427 * H / Real.sqrt r := by
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  constructor
  · have hsub : (Finset.range (2 ^ r)).filter (Unmerged H 0 r) ⊆
        (Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, H, le_rfl, hn.2⟩
    have h1 : (((Finset.range (2 ^ r)).filter (Unmerged H 0 r)).card : ℝ) ≤
        ((Finset.range (2 ^ r)).filter (fun n => ∃ a ≤ H, Unmerged a 0 r n)).card := by
      exact_mod_cast Finset.card_le_card hsub
    rw [card_unmerged_range_eq H 0 hr] at h1
    rw [le_div_iff₀ hpos]
    have h2 := le_unmergedShare_gap hH 0 hr
    nlinarith
  · have h1 := card_ladder_le_share H hr
    have h2 := unmergedShare_le 1 0 r
    have hsr : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    rw [div_le_iff₀ hpos]
    refine h1.trans ?_
    rw [show (2 : ℝ) ^ 427 = 2 ^ 423 * 16 by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]]
    have h3 : unmergedShare 1 0 r ≤ 2 ^ 423 * 16 / Real.sqrt r := by
      refine h2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsr.le)
      norm_num
    generalize (2 : ℝ) ^ 423 * 16 = B at h3 ⊢
    calc (H : ℝ) * (2 ^ r * unmergedShare 1 0 r)
        ≤ H * (2 ^ r * (B / Real.sqrt r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hpos.le) hH0
      _ = B * H / Real.sqrt r * 2 ^ r := by ring

/-! ## 10. The centered-interval law: claim 1 of the local lemma of n-2af769455a -/

/-! ### 10a. A maximal inequality for any labelling of `ℕ` -/

section Maximal

variable {α : Type*} [DecidableEq α]

/-- `z` is a **bad center** of the labelling `σ` at scale `M` and level `ε`: some centered
interval `[z - u, z + u]` of radius `1 ≤ u ≤ M` has more than `ε (2u + 1)` points whose label
differs from the label of `z`. -/
def BadCenter (σ : ℕ → α) (M : ℕ) (ε : ℝ) (z : ℕ) : Prop :=
  ∃ u, 1 ≤ u ∧ u ≤ M ∧
    ε * (2 * u + 1) < (((Finset.Icc (z - u) (z + u)).filter (fun y => σ y ≠ σ z)).card : ℝ)

/-- **Discrete Vitali count.** Let every center `z ∈ C` carry a radius `ρ z ≤ z` whose centered
interval `[z - ρ z, z + ρ z]` holds more than `ε (2 ρ z + 1)` points of `K`. Then
`ε · #C ≤ 2 · #K`. (Select a longest interval; the centers whose intervals meet it lie within
twice its radius of its center; recurse on the rest with its points removed from `K`.) -/
theorem vitali_count {ε : ℝ} (hε : 0 < ε) (ρ : ℕ → ℕ) (C K : Finset ℕ)
    (hC : ∀ z ∈ C, ρ z ≤ z ∧
      ε * (2 * ρ z + 1) < ((K ∩ Finset.Icc (z - ρ z) (z + ρ z)).card : ℝ)) :
    ε * C.card ≤ 2 * K.card := by
  suffices H : ∀ n, ∀ C K : Finset ℕ, C.card = n → (∀ z ∈ C, ρ z ≤ z ∧
      ε * (2 * ρ z + 1) < ((K ∩ Finset.Icc (z - ρ z) (z + ρ z)).card : ℝ)) →
      ε * C.card ≤ 2 * K.card from H _ C K rfl hC
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C K hn hC
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨z₀, hz₀, hmax⟩ := C.exists_max_image ρ hne
  have hρ₀ := (hC z₀ hz₀).1
  set I₀ := Finset.Icc (z₀ - ρ z₀) (z₀ + ρ z₀) with hI₀
  set C' := C.filter (fun z => ρ z + ρ z₀ < z - z₀ ∨ ρ z + ρ z₀ < z₀ - z) with hC'
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hz₀' : z₀ ∉ C' := by
    rw [hC', Finset.mem_filter]; omega
  have hlt : C'.card < n := by
    rw [← hn]
    exact Finset.card_lt_card ⟨hsub, fun h => hz₀' (h hz₀)⟩
  have hC'' : ∀ z ∈ C', ρ z ≤ z ∧
      ε * (2 * ρ z + 1) < (((K \ I₀) ∩ Finset.Icc (z - ρ z) (z + ρ z)).card : ℝ) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hC z (hsub hz)
    refine ⟨h1, ?_⟩
    have hz' := hz
    rw [hC', Finset.mem_filter] at hz'
    have e : (K \ I₀) ∩ Finset.Icc (z - ρ z) (z + ρ z) =
        K ∩ Finset.Icc (z - ρ z) (z + ρ z) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_Icc, hI₀]
      constructor
      · rintro ⟨⟨hy, _⟩, h⟩; exact ⟨hy, h⟩
      · rintro ⟨hy, h⟩; exact ⟨⟨hy, by omega⟩, h⟩
    rw [e]; exact h2
  have h1 := ih C'.card hlt C' (K \ I₀) rfl hC''
  -- the other centers lie within `2 ρ z₀` of `z₀`
  have hrest : (C.filter (fun z => ¬ (ρ z + ρ z₀ < z - z₀ ∨ ρ z + ρ z₀ < z₀ - z))).card ≤
      4 * ρ z₀ + 1 := by
    calc _ ≤ (Finset.Icc (z₀ - 2 * ρ z₀) (z₀ + 2 * ρ z₀)).card := by
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz
          have := hmax z hz.1
          rw [Finset.mem_Icc]; omega
      _ ≤ 4 * ρ z₀ + 1 := by rw [Nat.card_Icc]; omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := C)
    (fun z => ρ z + ρ z₀ < z - z₀ ∨ ρ z + ρ z₀ < z₀ - z)
  have hK : (K \ I₀).card + (K ∩ I₀).card = K.card := Finset.card_sdiff_add_card_inter K I₀
  have h0 := (hC z₀ hz₀).2
  rw [← hC'] at hsplit
  have hsplitR : (C'.card : ℝ) + (C.filter (fun z => ¬ (ρ z + ρ z₀ < z - z₀ ∨
      ρ z + ρ z₀ < z₀ - z))).card = C.card := by exact_mod_cast hsplit
  have hKR : ((K \ I₀).card : ℝ) + (K ∩ I₀).card = K.card := by exact_mod_cast hK
  have hrestR : ((C.filter (fun z => ¬ (ρ z + ρ z₀ < z - z₀ ∨
      ρ z + ρ z₀ < z₀ - z))).card : ℝ) ≤ 4 * ρ z₀ + 1 := by exact_mod_cast hrest
  have h3 : ε * ((C.filter (fun z => ¬ (ρ z + ρ z₀ < z - z₀ ∨
      ρ z + ρ z₀ < z₀ - z))).card : ℝ) ≤ ε * (4 * ρ z₀ + 1) :=
    mul_le_mul_of_nonneg_left hrestR hε.le
  have h4 : ε * (4 * (ρ z₀ : ℝ) + 1) ≤ 2 * (ε * (2 * ρ z₀ + 1)) := by nlinarith
  rw [← hsplitR, ← hKR]
  nlinarith

/-- **One tile.** For a tile `[a, a + M)` with `1 ≤ M ≤ a` and its enlargement
`W = [a - M, a + 2M)`, `3M · #(bad centers in the tile) ≤ (1 + 2/ε) · #(ordered pairs of points
of W with different labels)`. (Mark the points of `W` off a least-disagreeing label; the marked
count is at most the pair count over `3M`. A bad center is marked, or its bad interval lies in `W`
and holds more than an `ε`-share of marked points: `vitali_count`.) -/
theorem card_badCenter_tile (σ : ℕ → α) {M a : ℕ} (hM : 1 ≤ M) (ha : M ≤ a) {ε : ℝ}
    (hε : 0 < ε) :
    3 * M * (((Finset.Ico a (a + M)).filter (BadCenter σ M ε)).card : ℝ) ≤
      (1 + 2 / ε) * ((((Finset.Ico (a - M) (a + 2 * M)) ×ˢ (Finset.Ico (a - M) (a + 2 * M))).filter
        (fun p => σ p.1 ≠ σ p.2)).card : ℝ) := by
  set W := Finset.Ico (a - M) (a + 2 * M) with hW
  have hWc : W.card = 3 * M := by rw [hW, Nat.card_Ico]; omega
  have hWne : W.Nonempty := ⟨a, by rw [hW, Finset.mem_Ico]; omega⟩
  have hsum : ((W ×ˢ W).filter (fun p => σ p.1 ≠ σ p.2)).card =
      ∑ y' ∈ W, (W.filter (fun y => σ y ≠ σ y')).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.card_filter]
  obtain ⟨y₀, -, hmin⟩ :=
    W.exists_min_image (fun y' => (W.filter (fun y => σ y ≠ σ y')).card) hWne
  set K := W.filter (fun y => σ y ≠ σ y₀) with hK
  have h3M : 3 * M * K.card ≤ ((W ×ˢ W).filter (fun p => σ p.1 ≠ σ p.2)).card := by
    rw [hsum, ← hWc]
    have := Finset.card_nsmul_le_sum W (fun y' => (W.filter (fun y => σ y ≠ σ y')).card) K.card
      (fun y' hy' => hmin y' hy')
    simpa [smul_eq_mul] using this
  set T := Finset.Ico a (a + M) with hT
  have hTW : T ⊆ W := by
    intro z hz; rw [hT, Finset.mem_Ico] at hz; rw [hW, Finset.mem_Ico]; omega
  set C := T.filter (fun z => σ z = σ y₀ ∧ BadCenter σ M ε z) with hC
  have hbad : T.filter (BadCenter σ M ε) ⊆ T.filter (fun z => σ z ≠ σ y₀) ∪ C := by
    intro z hz
    rw [Finset.mem_filter] at hz
    rw [Finset.mem_union, Finset.mem_filter, hC, Finset.mem_filter]
    by_cases h : σ z = σ y₀
    · exact Or.inr ⟨hz.1, h, hz.2⟩
    · exact Or.inl ⟨hz.1, h⟩
  have hA : (T.filter (fun z => σ z ≠ σ y₀)).card ≤ K.card := by
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hTW hz.1, hz.2⟩
  have hex : ∀ z ∈ C, ∃ u, 1 ≤ u ∧ u ≤ M ∧
      ε * (2 * u + 1) < (((Finset.Icc (z - u) (z + u)).filter (fun y => σ y ≠ σ z)).card : ℝ) :=
    fun z hz => ((Finset.mem_filter.mp hz).2.2 : BadCenter σ M ε z)
  choose! ρ hρ using hex
  have hB : ε * C.card ≤ 2 * K.card := by
    apply vitali_count hε ρ C K
    intro z hz
    obtain ⟨_, huM, hu⟩ := hρ z hz
    rw [hC, Finset.mem_filter] at hz
    obtain ⟨hzT, hzs, -⟩ := hz
    rw [hT, Finset.mem_Ico] at hzT
    refine ⟨by omega, ?_⟩
    have e : K ∩ Finset.Icc (z - ρ z) (z + ρ z) =
        (Finset.Icc (z - ρ z) (z + ρ z)).filter (fun y => σ y ≠ σ z) := by
      ext y
      rw [Finset.mem_inter, hK, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, hzs, hW,
        Finset.mem_Ico]
      constructor
      · rintro ⟨⟨_, h⟩, hy⟩; exact ⟨hy, h⟩
      · rintro ⟨hy, h⟩; exact ⟨⟨by omega, h⟩, hy⟩
    rw [e]; exact hu
  have hcard := (Finset.card_le_card hbad).trans (Finset.card_union_le _ _)
  have hcR : ((T.filter (BadCenter σ M ε)).card : ℝ) ≤ K.card + C.card := by
    have : (T.filter (BadCenter σ M ε)).card ≤ K.card + C.card := by omega
    exact_mod_cast this
  have hCR : (C.card : ℝ) ≤ 2 / ε * K.card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
  have h3MR : (3 * M * K.card : ℝ) ≤ ((W ×ˢ W).filter (fun p => σ p.1 ≠ σ p.2)).card := by
    exact_mod_cast h3M
  have hM0 : (0 : ℝ) ≤ 3 * M := by positivity
  have hε2 : (0 : ℝ) ≤ 2 / ε := by positivity
  calc (3 * M : ℝ) * ((T.filter (BadCenter σ M ε)).card : ℝ)
      ≤ 3 * M * ((1 + 2 / ε) * K.card) := by
        apply mul_le_mul_of_nonneg_left _ hM0; nlinarith
    _ = (1 + 2 / ε) * (3 * M * K.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3MR (by positivity)

/-- Ordered pairs with different labels in a window of length `L` are at most twice the
number of pairs `(y, y + e)`, `1 ≤ e < L`, with `y` in the window and different labels. -/
theorem card_pairs_ne_le (σ : ℕ → α) (b L : ℕ) :
    (((Finset.Ico b (b + L)) ×ˢ (Finset.Ico b (b + L))).filter (fun p => σ p.1 ≠ σ p.2)).card ≤
      2 * ∑ e ∈ Finset.Ico 1 L,
        ((Finset.Ico b (b + L)).filter (fun y => σ y ≠ σ (y + e))).card := by
  set W := Finset.Ico b (b + L) with hW
  set S := (W ×ˢ W).filter (fun p => σ p.1 ≠ σ p.2) with hS
  set T := (W ×ˢ Finset.Ico 1 L).filter (fun p => σ p.1 ≠ σ (p.1 + p.2)) with hT
  have hTc : T.card = ∑ e ∈ Finset.Ico 1 L, (W.filter (fun y => σ y ≠ σ (y + e))).card := by
    rw [hT, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_filter]
  have h1 : (S.filter (fun p => p.1 < p.2)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2 - p.1))
    · intro p hp
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_product, hW,
        Finset.mem_Ico, Finset.mem_Ico] at hp
      rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, hW, Finset.mem_Ico,
        Finset.mem_Ico]
      refine ⟨⟨hp.1.1.1, by omega, by omega⟩, ?_⟩
      rw [Nat.add_sub_cancel' hp.2.le]
      exact hp.1.2
    · intro p hp p' hp' h
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      obtain ⟨-, hp2⟩ := hp
      obtain ⟨-, hp2'⟩ := hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext h1 (by omega)
  have h2 : (S.filter (fun p => ¬ p.1 < p.2)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.2, p.1 - p.2))
    · intro p hp
      dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_product, hW,
        Finset.mem_Ico, Finset.mem_Ico] at hp
      have hne : p.1 ≠ p.2 := fun h => hp.1.2 (by rw [h])
      rw [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_product, hW, Finset.mem_Ico,
        Finset.mem_Ico]
      refine ⟨⟨hp.1.1.2, by omega, by omega⟩, ?_⟩
      rw [Nat.add_sub_cancel' (by omega : p.2 ≤ p.1)]
      exact fun h => hp.1.2 h.symm
    · intro p hp p' hp' h
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      obtain ⟨-, hp2⟩ := hp
      obtain ⟨-, hp2'⟩ := hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext (by omega) h1
  have := Finset.card_filter_add_card_filter_not (s := S) (fun p => p.1 < p.2)
  rw [← hTc]
  omega

/-- Counts on consecutive tiles of length `M` add up to the count on their union. -/
theorem sum_card_tiles (P : ℕ → Prop) [DecidablePred P] (b M : ℕ) : ∀ L : ℕ,
    ∑ i ∈ Finset.range L, ((Finset.Ico (b + i * M) (b + i * M + M)).filter P).card =
      ((Finset.Ico b (b + L * M)).filter P).card
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_range_succ, sum_card_tiles P b M L]
    have e : b + (L + 1) * M = b + L * M + M := by ring
    rw [e, ← Finset.Ico_union_Ico_eq_Ico (a := b) (b := b + L * M) (c := b + L * M + M)
      (by omega) (by omega), Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]

/-- An enlarged tile `[b - M, b + 2M)` is three consecutive tiles. -/
theorem card_three_tiles (P : ℕ → Prop) [DecidablePred P] {b M : ℕ} (hb : M ≤ b) :
    ((Finset.Ico (b - M) (b + 2 * M)).filter P).card =
      ((Finset.Ico (b - M) (b - M + M)).filter P).card +
        ((Finset.Ico b (b + M)).filter P).card + ((Finset.Ico (b + M) (b + M + M)).filter P).card
    := by
  have e1 : b - M + M = b := by omega
  rw [e1]
  have hU : Finset.Ico (b - M) (b + 2 * M) =
      Finset.Ico (b - M) b ∪ (Finset.Ico b (b + M) ∪ Finset.Ico (b + M) (b + M + M)) := by
    rw [Finset.Ico_union_Ico_eq_Ico (a := b) (b := b + M) (c := b + M + M) (by omega) (by omega),
      Finset.Ico_union_Ico_eq_Ico (a := b - M) (b := b) (c := b + M + M) (by omega) (by omega)]
    congr 1; ring
  have hd1 : Disjoint ((Finset.Ico b (b + M)).filter P)
      ((Finset.Ico (b + M) (b + M + M)).filter P) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  have hd2 : Disjoint ((Finset.Ico (b - M) b).filter P)
      ((Finset.Ico b (b + M)).filter P ∪ (Finset.Ico (b + M) (b + M + M)).filter P) := by
    rw [← Finset.filter_union]
    apply Finset.disjoint_filter_filter
    rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    exact Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hU, Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  omega

/-- **The maximal inequality on a window of tiles.** For `1 ≤ M ≤ a`, `0 < ε` and `L` tiles,
`3M · #(bad centers in [a, a + L M))` is at most `2 (1 + 2/ε)` times the sum over `1 ≤ e < 3M`
of the numbers of `y` with `σ y ≠ σ (y + e)` in the three windows `[a - M, a - M + L M)`,
`[a, a + L M)` and `[a + M, a + M + L M)`. -/
theorem card_badCenter_window (σ : ℕ → α) {M a : ℕ} (hM : 1 ≤ M) (ha : M ≤ a) {ε : ℝ}
    (hε : 0 < ε) (L : ℕ) :
    3 * M * (((Finset.Ico a (a + L * M)).filter (BadCenter σ M ε)).card : ℝ) ≤
      2 * (1 + 2 / ε) * ∑ e ∈ Finset.Ico 1 (3 * M),
        ((((Finset.Ico (a - M) (a - M + L * M)).filter (fun y => σ y ≠ σ (y + e))).card +
          ((Finset.Ico a (a + L * M)).filter (fun y => σ y ≠ σ (y + e))).card +
          ((Finset.Ico (a + M) (a + M + L * M)).filter (fun y => σ y ≠ σ (y + e))).card : ℕ) :
            ℝ) := by
  rw [← sum_card_tiles (BadCenter σ M ε) a M L]
  have htile : ∀ i ∈ Finset.range L,
      3 * M * (((Finset.Ico (a + i * M) (a + i * M + M)).filter (BadCenter σ M ε)).card : ℝ) ≤
        2 * (1 + 2 / ε) * ∑ e ∈ Finset.Ico 1 (3 * M),
          ((((Finset.Ico (a - M + i * M) (a - M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + i * M) (a + i * M + M)).filter (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + M + i * M) (a + M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card : ℕ) : ℝ) := by
    intro i _
    have hb : M ≤ a + i * M := by omega
    have h1 := card_badCenter_tile σ hM hb hε
    have h2 := card_pairs_ne_le σ (a + i * M - M) (3 * M)
    have e3 : a + i * M - M + 3 * M = a + i * M + 2 * M := by omega
    rw [e3] at h2
    have h3 : ∀ e, ((Finset.Ico (a + i * M - M) (a + i * M + 2 * M)).filter
        (fun y => σ y ≠ σ (y + e))).card =
        ((Finset.Ico (a - M + i * M) (a - M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + i * M) (a + i * M + M)).filter (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + M + i * M) (a + M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card := by
      intro e
      rw [card_three_tiles _ hb]
      have e4 : a + i * M - M = a - M + i * M := by omega
      have e5 : a + i * M + M = a + M + i * M := by ring
      rw [e4, e5]
    simp only [h3] at h2
    have h2R : ((((Finset.Ico (a + i * M - M) (a + i * M + 2 * M)) ×ˢ
        (Finset.Ico (a + i * M - M) (a + i * M + 2 * M))).filter
          (fun p => σ p.1 ≠ σ p.2)).card : ℝ) ≤
        2 * ∑ e ∈ Finset.Ico 1 (3 * M),
          ((((Finset.Ico (a - M + i * M) (a - M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + i * M) (a + i * M + M)).filter (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + M + i * M) (a + M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    calc _ ≤ _ := h1
      _ ≤ (1 + 2 / ε) * (2 * ∑ e ∈ Finset.Ico 1 (3 * M),
          ((((Finset.Ico (a - M + i * M) (a - M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + i * M) (a + i * M + M)).filter (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + M + i * M) (a + M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2R (by positivity)
      _ = _ := by ring
  calc 3 * (M : ℝ) * (((∑ i ∈ Finset.range L,
        ((Finset.Ico (a + i * M) (a + i * M + M)).filter (BadCenter σ M ε)).card : ℕ)) : ℝ)
      = ∑ i ∈ Finset.range L, 3 * (M : ℝ) *
          (((Finset.Ico (a + i * M) (a + i * M + M)).filter (BadCenter σ M ε)).card : ℝ) := by
        push_cast; rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range L, 2 * (1 + 2 / ε) * ∑ e ∈ Finset.Ico 1 (3 * M),
          ((((Finset.Ico (a - M + i * M) (a - M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + i * M) (a + i * M + M)).filter (fun y => σ y ≠ σ (y + e))).card +
            ((Finset.Ico (a + M + i * M) (a + M + i * M + M)).filter
              (fun y => σ y ≠ σ (y + e))).card : ℕ) : ℝ) := Finset.sum_le_sum htile
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← sum_card_tiles _ (a - M) M L, ← sum_card_tiles _ a M L,
          ← sum_card_tiles _ (a + M) M L]
        push_cast
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Above `a`, a predicate that is `p`-periodic holds `q` times as often on `q` periods as on
one. -/
theorem card_periods_above {P : ℕ → Prop} [DecidablePred P] {p a : ℕ}
    (hP : ∀ n, a ≤ n → (P (n + p) ↔ P n))
    (q : ℕ) :
    ((Finset.Ico a (a + p * q)).filter P).card = q * ((Finset.Ico a (a + p)).filter P).card := by
  have hk : ∀ k n, a ≤ n → (P (n + p * k) ↔ P n) := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      rw [Nat.mul_succ, ← add_assoc, hP _ (by omega), ih n hn]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc,
      ← Finset.Ico_union_Ico_eq_Ico (b := a + p * q) (by omega) (by omega),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.succ_mul]
    congr 1
    have hmap : (Finset.Ico a (a + p)).map (addRightEmbedding (p * q)) =
        Finset.Ico (a + p * q) (a + p * q + p) := by
      rw [Finset.map_add_right_Ico]; congr 1; ring
    rw [← hmap, Finset.filter_map, Finset.card_map]
    have hc : (Finset.Ico a (a + p)).filter (P ∘ ⇑(addRightEmbedding (p * q))) =
        (Finset.Ico a (a + p)).filter P := by
      apply Finset.filter_congr
      intro n hn
      rw [Finset.mem_Ico] at hn
      simp only [Function.comp, addRightEmbedding_apply]
      exact hk q n hn.1
    rw [hc]

/-- A labelling whose agreement pattern is invariant under `+ p` has `p`-periodic bad centers
above `M`. -/
theorem badCenter_add {σ : ℕ → α} {p : ℕ} (hσ : ∀ y z, σ (y + p) = σ (z + p) ↔ σ y = σ z)
    {M : ℕ} {ε : ℝ} {z : ℕ} (hz : M ≤ z) : BadCenter σ M ε (z + p) ↔ BadCenter σ M ε z := by
  unfold BadCenter
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun huM => ?_
  have hmap : (Finset.Icc (z - u) (z + u)).map (addRightEmbedding p) =
      Finset.Icc (z + p - u) (z + p + u) := by
    rw [Finset.map_add_right_Icc]; congr 1 <;> omega
  have hc : (Finset.Icc (z - u) (z + u)).filter
      ((fun y => σ y ≠ σ (z + p)) ∘ ⇑(addRightEmbedding p)) =
      (Finset.Icc (z - u) (z + u)).filter (fun y => σ y ≠ σ z) := by
    apply Finset.filter_congr
    intro y _
    simp only [Function.comp, addRightEmbedding_apply, ne_eq, hσ]
  rw [← hmap, Finset.filter_map, Finset.card_map, hc]

end Maximal

/-! ### 10b. The signature `(T^m y, J m y)` -/

/-- The **signature** of `y` at date `m`: the value `T^m y` and the number `J m y` of tripling
steps before it. -/
def signature (m y : ℕ) : ℕ × ℕ := (shortcutStep^[m] y, RecordInequality.J m y)

theorem signature_ne_iff (m y e : ℕ) :
    signature m y ≠ signature m (y + e) ↔ Unmerged 0 e m y := by
  rw [unmerged_zero_iff]
  simp only [signature, ne_eq, Prod.mk.injEq, not_and_or]

/-- Agreement of signatures is invariant under `+ 2^m`. -/
theorem signature_add_pow (m y z : ℕ) :
    signature m (y + 2 ^ m) = signature m (z + 2 ^ m) ↔ signature m y = signature m z := by
  have hy := lift m y 1
  have hz := lift m z 1
  simp only [mul_one] at hy hz
  simp only [signature, Prod.mk.injEq, hy.1, hy.2, hz.1, hz.2]
  constructor
  · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- Two numbers with the same signature at date `m` and the same residue mod `2^m` are equal. -/
theorem eq_of_signature_eq {m y y' : ℕ} (h : signature m y = signature m y')
    (hmod : y % 2 ^ m = y' % 2 ^ m) : y = y' := by
  wlog hle : y ≤ y' generalizing y y'
  · exact (this h.symm hmod.symm (by omega)).symm
  obtain ⟨t, rfl⟩ : ∃ t, y' = y + 2 ^ m * t := by
    refine ⟨(y' - y) / 2 ^ m, ?_⟩
    have hd : 2 ^ m ∣ y' - y := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    rw [Nat.mul_div_cancel' hd]; omega
  have hl := (lift m y t).1
  simp only [signature, Prod.mk.injEq] at h
  rw [hl] at h
  have : 3 ^ RecordInequality.J m y * t = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (by positivity)
  · rw [h0, mul_zero, add_zero]

/-! ### 10c. The centered-interval law for the signature -/

/-- Bad centers of the signature are `2^m`-periodic above `M`. -/
theorem badCenter_signature_add (m M : ℕ) (ε : ℝ) {n : ℕ} (hn : M ≤ n) :
    BadCenter (signature m) M ε (n + 2 ^ m) ↔ BadCenter (signature m) M ε n :=
  badCenter_add (signature_add_pow m) hn

/-- **(S) in signature form**, for a window of `q M` periods: at most
`2^435 √((1 + log(2 + M)) / (m + 1)) · q M 2^m` numbers `y ∈ [b, b + 2^m q M)` have a
signature different from that of `y + e`, for every shift `1 ≤ e < 3M`. -/
theorem card_signature_shift_le {m M : ℕ} (hm : 1 ≤ m) {e : ℕ} (he : e < 3 * M) (b q : ℕ) :
    (((Finset.Ico b (b + 2 ^ m * q * M)).filter
        (fun y => signature m y ≠ signature m (y + e))).card : ℝ) ≤
      2 ^ 435 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * M * 2 ^ m) := by
  have eL : b + 2 ^ m * q * M = b + 2 ^ m * (q * M) := by ring
  have hc : (Finset.Ico b (b + 2 ^ m * (q * M))).filter
      (fun y => signature m y ≠ signature m (y + e)) =
      (Finset.Ico b (b + 2 ^ m * (q * M))).filter (fun n =>
        shortcutStep^[m] n ≠ shortcutStep^[m] (n + e) ∨
          RecordInequality.J m n ≠ RecordInequality.J m (n + e)) :=
    Finset.filter_congr (fun y _ => (signature_ne_iff m y e).trans (unmerged_zero_iff e m y))
  rw [eL, hc]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have he' : (e : ℝ) ≤ 3 * M := by exact_mod_cast he.le
  have hL0 : 0 ≤ Real.log (2 + (M : ℝ)) := Real.log_nonneg (by linarith)
  -- `1 + log(2 + e) ≤ 4 (1 + log(2 + M))`
  have hlog : Real.log (2 + (e : ℝ)) ≤ 2 + Real.log (2 + M) := by
    have h3 : Real.log (2 + (e : ℝ)) ≤ Real.log (3 * (2 + M)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h3
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((1 + Real.log (2 + (e : ℝ))) / (m + 1)) ≤
      2 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) := by
    apply sqrt_le_mul_sqrt 2 (by norm_num)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hm1]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4]
    linarith
  have h := card_signature_ne_le e hm b (q * M)
  rw [Nat.cast_mul] at h
  rw [show (2 : ℝ) ^ 435 = 2 ^ 434 * 2 from pow_succ 2 434]
  have hc0 : (0 : ℝ) ≤ 2 ^ 434 := by positivity
  generalize (2 : ℝ) ^ 434 = c at h hc0 ⊢
  have hq : (0 : ℝ) ≤ (q : ℝ) * M * 2 ^ m := by positivity
  calc _ ≤ c * Real.sqrt ((1 + Real.log (2 + (e : ℝ))) / (m + 1)) * (q * M * 2 ^ m) := h
    _ ≤ c * (2 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1))) * (q * M * 2 ^ m) := by
        apply mul_le_mul_of_nonneg_right _ hq
        exact mul_le_mul_of_nonneg_left hsq hc0
    _ = _ := by ring

/-- **The centered-interval law, upper bound** (claim 1 of the local lemma of n-2af769455a).
Let `m ≥ 1`, `1 ≤ M ≤ a`, `0 < ε` and `q` a number of periods. At most
`(1 + 2/ε) 2^438 √((1 + log(2 + M)) / (m + 1)) · q 2^m` numbers `z ∈ [a, a + q 2^m)` have a
centered interval `[z - u, z + u]`, `1 ≤ u ≤ M`, in which more than `ε (2u + 1)` points carry a
signature `(T^m y, J m y)` different from that of `z`. -/
theorem card_badCenter_le {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) {a : ℕ} (ha : M ≤ a) {ε : ℝ}
    (hε : 0 < ε) (q : ℕ) :
    (((Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε)).card : ℝ) ≤
      (1 + 2 / ε) * 2 ^ 438 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * 2 ^ m) := by
  have hper : ∀ n, a ≤ n →
      (BadCenter (signature m) M ε (n + 2 ^ m) ↔ BadCenter (signature m) M ε n) :=
    fun n hn => badCenter_signature_add m M ε (le_trans ha hn)
  set N := ((Finset.Ico a (a + 2 ^ m)).filter (BadCenter (signature m) M ε)).card with hN
  have hq : ((Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε)).card = q * N :=
    card_periods_above hper q
  have hqM : ((Finset.Ico a (a + 2 ^ m * q * M)).filter (BadCenter (signature m) M ε)).card =
      q * M * N := by
    rw [show a + 2 ^ m * q * M = a + 2 ^ m * (q * M) by ring, card_periods_above hper (q * M)]
  have hW := card_badCenter_window (signature m) hM ha hε (2 ^ m * q)
  rw [hqM] at hW
  have hshift : ∀ e ∈ Finset.Ico 1 (3 * M), ∀ b : ℕ,
      (((Finset.Ico b (b + 2 ^ m * q * M)).filter
        (fun y => signature m y ≠ signature m (y + e))).card : ℝ) ≤
      2 ^ 435 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * M * 2 ^ m) :=
    fun e he b => card_signature_shift_le hm (Finset.mem_Ico.mp he).2 b q
  rw [show (2 : ℝ) ^ 438 = 8 * 2 ^ 435 by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]]
  have hc0 : (0 : ℝ) ≤ 2 ^ 435 := by positivity
  generalize (2 : ℝ) ^ 435 = c at hshift hc0 ⊢
  generalize Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) = S at hshift ⊢
  have hsum : ∑ e ∈ Finset.Ico 1 (3 * M),
      ((((Finset.Ico (a - M) (a - M + 2 ^ m * q * M)).filter
          (fun y => signature m y ≠ signature m (y + e))).card +
        ((Finset.Ico a (a + 2 ^ m * q * M)).filter
          (fun y => signature m y ≠ signature m (y + e))).card +
        ((Finset.Ico (a + M) (a + M + 2 ^ m * q * M)).filter
          (fun y => signature m y ≠ signature m (y + e))).card : ℕ) : ℝ) ≤
      ∑ e ∈ Finset.Ico 1 (3 * M), 3 * (c * S * (q * M * 2 ^ m)) := by
    apply Finset.sum_le_sum
    intro e he
    rw [Nat.cast_add, Nat.cast_add]
    linarith [hshift e he (a - M), hshift e he a, hshift e he (a + M)]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hX : (0 : ℝ) ≤ 1 + 2 / ε := by positivity
  have hcM : ((3 * M - 1 : ℕ) : ℝ) ≤ 3 * M := by
    have : 3 * M - 1 ≤ 3 * M := Nat.sub_le _ _
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [hq]
  rw [Nat.cast_mul, Nat.cast_mul] at hW
  rw [Nat.cast_mul]
  -- `hW`: `3M · qMN ≤ 2 (1 + 2/ε) · Σ`, and `Σ ≤ (3M - 1) · 3 c S q M 2^m`
  by_cases hS0 : 0 ≤ c * S * (q * M * 2 ^ m)
  · have hW2 : 3 * (M : ℝ) * (q * M * N) ≤ 2 * (1 + 2 / ε) * (3 * M * (3 * (c * S *
        (q * M * 2 ^ m)))) := by
      refine hW.trans (mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_right hcM (by positivity)
    have h3M : (0 : ℝ) < 3 * M := by positivity
    have hkey : (M : ℝ) * ((q : ℝ) * N) ≤ (M : ℝ) * ((1 + 2 / ε) * (8 * c) * S * (q * 2 ^ m)) := by
      have h18 : 3 * (M : ℝ) * ((M : ℝ) * ((q : ℝ) * N)) ≤
          3 * (M : ℝ) * (6 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m))) := by
        calc 3 * (M : ℝ) * ((M : ℝ) * ((q : ℝ) * N)) = 3 * (M : ℝ) * (q * M * N) := by ring
          _ ≤ 2 * (1 + 2 / ε) * (3 * M * (3 * (c * S * (q * M * 2 ^ m)))) := hW2
          _ = 3 * (M : ℝ) * (6 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m))) := by ring
      have h6 : (M : ℝ) * ((q : ℝ) * N) ≤ 6 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m)) :=
        le_of_mul_le_mul_left h18 h3M
      have h8 : 6 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m)) ≤
          8 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hX) hS0
      calc (M : ℝ) * ((q : ℝ) * N) ≤ 8 * (1 + 2 / ε) * (c * S * (q * M * 2 ^ m)) := h6.trans h8
        _ = (M : ℝ) * ((1 + 2 / ε) * (8 * c) * S * (q * 2 ^ m)) := by ring
    exact le_of_mul_le_mul_left hkey hMpos
  · -- a negative bound would make the (nonnegative) counts impossible
    exfalso
    have h0 : (0 : ℝ) ≤ (((Finset.Ico a (a + 2 ^ m * q * M)).filter
        (fun y => signature m y ≠ signature m (y + 1))).card : ℝ) := Nat.cast_nonneg _
    have := hshift 1 (by rw [Finset.mem_Ico]; omega) a
    linarith

/-- **The floor.** For `ε < 1/3` every center whose signature differs from that of `z + 1` is bad
(the interval of radius `1`), so at least a share `1/(2√(3m))` of the centers is bad, for every
`M ≥ 1` (`le_unmergedShare`). The exponent `1/2` of the upper bound is optimal. -/
theorem le_card_badCenter {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) {a : ℕ} {ε : ℝ}
    (hε : ε < 1 / 3) (q : ℕ) :
    q * 2 ^ m / (2 * Real.sqrt (3 * m)) ≤
      (((Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε)).card : ℝ) := by
  have hsub : (Finset.Ico a (a + 2 ^ m * q)).filter (Unmerged 0 1 m) ⊆
      (Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε) := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, 1, le_rfl, hM, ?_⟩
    have hmem : z + 1 ∈ (Finset.Icc (z - 1) (z + 1)).filter
        (fun y => signature m y ≠ signature m z) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        Ne.symm ((signature_ne_iff m z 1).mpr hz.2)⟩
    have hpos : (1 : ℝ) ≤ (((Finset.Icc (z - 1) (z + 1)).filter
        (fun y => signature m y ≠ signature m z)).card : ℝ) := by
      have := Finset.card_pos.mpr ⟨_, hmem⟩
      exact_mod_cast this
    have h3 : ε * (2 * ((1 : ℕ) : ℝ) + 1) < 1 := by push_cast; linarith
    exact lt_of_lt_of_le h3 hpos
  have h1 : ((((Finset.Ico a (a + 2 ^ m * q)).filter (Unmerged 0 1 m)).card : ℕ) : ℝ) ≤
      (((Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rw [card_unmerged_window 0 1 hm a q] at h1
  have h3 := le_unmergedShare (Δ := 0) (c := 1) (by simp) hm
  have hq : (0 : ℝ) ≤ q * 2 ^ m := by positivity
  calc (q : ℝ) * 2 ^ m / (2 * Real.sqrt (3 * m)) = q * 2 ^ m * (1 / (2 * Real.sqrt (3 * m))) := by
        ring
    _ ≤ q * 2 ^ m * unmergedShare 0 1 m := mul_le_mul_of_nonneg_left h3 hq
    _ ≤ _ := h1

/-- **Saturation.** When `2^m ≤ M ≤ z` and `ε ≤ 1/2`, `z` is a bad center: at most `2^m` points
of `[z - M, z + M]` share its signature, one per residue mod `2^m` (`eq_of_signature_eq`). -/
theorem badCenter_of_pow_le {m M z : ℕ} (hmM : 2 ^ m ≤ M) (hMz : M ≤ z) {ε : ℝ}
    (hε : ε ≤ 1 / 2) : BadCenter (signature m) M ε z := by
  have h1M : 1 ≤ M := le_trans Nat.one_le_two_pow hmM
  refine ⟨M, h1M, le_rfl, ?_⟩
  set I := Finset.Icc (z - M) (z + M) with hI
  have hIc : I.card = 2 * M + 1 := by rw [hI, Nat.card_Icc]; omega
  have hag : (I.filter (fun y => ¬ signature m y ≠ signature m z)).card ≤ 2 ^ m := by
    calc _ ≤ (Finset.range (2 ^ m)).card := by
          apply Finset.card_le_card_of_injOn (fun y => y % 2 ^ m)
          · intro y _
            rw [Finset.mem_coe, Finset.mem_range]
            exact Nat.mod_lt _ (by positivity)
          · intro y hy y' hy' h
            rw [Finset.mem_coe, Finset.mem_filter, not_not] at hy hy'
            exact eq_of_signature_eq (hy.2.trans hy'.2.symm) h
      _ = 2 ^ m := Finset.card_range _
  have hsplit := Finset.card_filter_add_card_filter_not (s := I)
    (fun y => signature m y ≠ signature m z)
  rw [hIc] at hsplit
  have hbig : M + 1 ≤ (I.filter (fun y => signature m y ≠ signature m z)).card := by omega
  have hbigR : (M : ℝ) + 1 ≤ (I.filter (fun y => signature m y ≠ signature m z)).card := by
    exact_mod_cast hbig
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ε * (2 * (M : ℝ) + 1) ≤ 1 / 2 * (2 * M + 1) :=
        mul_le_mul_of_nonneg_right hε (by positivity)
    _ < M + 1 := by linarith
    _ ≤ _ := hbigR

/-- **The `√log M` dependence is optimal.** If, at some level `ε ≤ 1/2`, the share of bad
centers were at most `C g(M) / √(m + 1)` for all `m ≥ 1`, `1 ≤ M ≤ a` and `q`, then
`√(m + 1) ≤ C g(2^m)` for every `m ≥ 1`; so no `g(M) = o(√log M)` can replace
`√(1 + log(2 + M))` in `card_badCenter_le`. -/
theorem badCenter_log_optimal {C ε : ℝ} (hε : ε ≤ 1 / 2) {g : ℕ → ℝ}
    (h : ∀ m M a q : ℕ, 1 ≤ m → 1 ≤ M → M ≤ a →
      (((Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M ε)).card : ℝ) ≤
        C * g M / Real.sqrt (m + 1) * (q * 2 ^ m)) {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (m + 1) ≤ C * g (2 ^ m) := by
  have h1 := h m (2 ^ m) (2 ^ m) 1 hm Nat.one_le_two_pow le_rfl
  have hall : (Finset.Ico (2 ^ m) (2 ^ m + 2 ^ m * 1)).filter
      (BadCenter (signature m) (2 ^ m) ε) = Finset.Ico (2 ^ m) (2 ^ m + 2 ^ m * 1) := by
    apply Finset.filter_true_of_mem
    intro z hz
    rw [Finset.mem_Ico] at hz
    exact badCenter_of_pow_le le_rfl hz.1 hε
  rw [hall, Nat.card_Ico, show 2 ^ m + 2 ^ m * 1 - 2 ^ m = 2 ^ m by omega] at h1
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hs : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  push_cast at h1
  rw [one_mul] at h1
  have h2 : (1 : ℝ) * 2 ^ m ≤ C * g (2 ^ m) / Real.sqrt (m + 1) * 2 ^ m := by linarith
  have h3 := le_of_mul_le_mul_right h2 hp
  rw [le_div_iff₀ hs] at h3
  linarith

/-- **The centered-interval law** (claim 1 of the local lemma of n-2af769455a), two-sided, at the
level `ε = 1/10`: a center is good when at least 90% of every centered interval of radius
`1 ≤ u ≤ M` around it carries its signature `(T^m y, J m y)`. For `m ≥ 1`, `1 ≤ M ≤ a` and
`q ≥ 1`, the share `β` of bad centers in `[a, a + q 2^m)` satisfies
`1/(2√(3m)) ≤ β ≤ 2^443 √((1 + log(2 + M))/(m + 1))`, and `β = 1` once `2^m ≤ M`. -/
theorem centered_interval_law {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) {a q : ℕ} (ha : M ≤ a)
    (hq : 1 ≤ q) :
    1 / (2 * Real.sqrt (3 * m)) ≤ (((Finset.Ico a (a + 2 ^ m * q)).filter
        (BadCenter (signature m) M (1 / 10))).card : ℝ) / (q * 2 ^ m) ∧
      (((Finset.Ico a (a + 2 ^ m * q)).filter
        (BadCenter (signature m) M (1 / 10))).card : ℝ) / (q * 2 ^ m) ≤
        2 ^ 443 * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) ∧
      (2 ^ m ≤ M → (((Finset.Ico a (a + 2 ^ m * q)).filter
        (BadCenter (signature m) M (1 / 10))).card : ℝ) / (q * 2 ^ m) = 1) := by
  have hqp : (0 : ℝ) < q * 2 ^ m := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := le_card_badCenter (a := a) hm hM (ε := 1 / 10) (by norm_num) q
    rw [le_div_iff₀ hqp]
    calc 1 / (2 * Real.sqrt (3 * m)) * (q * 2 ^ m) = q * 2 ^ m / (2 * Real.sqrt (3 * m)) := by
          ring
      _ ≤ _ := h
  · have h := card_badCenter_le hm hM ha (ε := 1 / 10) (by norm_num) q
    have e21 : (1 : ℝ) + 2 / (1 / 10) = 21 := by norm_num
    rw [e21] at h
    rw [div_le_iff₀ hqp]
    rw [show (2 : ℝ) ^ 443 = 32 * 2 ^ 438 by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add]]
    have hc0 : (0 : ℝ) ≤ 2 ^ 438 := by positivity
    generalize (2 : ℝ) ^ 438 = c at h hc0 ⊢
    have hS0 : 0 ≤ Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) := Real.sqrt_nonneg _
    have hprod : 0 ≤ c * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * 2 ^ m) := by
      positivity
    calc _ ≤ 21 * c * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * 2 ^ m) := h
      _ ≤ 32 * c * Real.sqrt ((1 + Real.log (2 + M)) / (m + 1)) * (q * 2 ^ m) := by
        nlinarith
      _ = _ := by ring
  · intro hmM
    have hall : (Finset.Ico a (a + 2 ^ m * q)).filter (BadCenter (signature m) M (1 / 10)) =
        Finset.Ico a (a + 2 ^ m * q) := by
      apply Finset.filter_true_of_mem
      intro z hz
      rw [Finset.mem_Ico] at hz
      exact badCenter_of_pow_le hmM (le_trans ha hz.1) (by norm_num)
    rw [hall, Nat.card_Ico, show a + 2 ^ m * q - a = 2 ^ m * q by omega, div_eq_one_iff_eq hqp.ne']
    push_cast; ring

end FixedShiftMerger
end CollatzConjecture
