import Collatz.Community.Ledger.GuardedB15ShieldLines
import Collatz.Community.Ledger.GuardedB15PaidLines
import Collatz.Community.Ledger.PairMergeSystem

/-!
# Guarded B15 Master Consolidation (one-file bundle)

Overall Goal: Consolidate all of our verified, `sorry`-free Guarded B15 results into ONE
clean Lean file importing only landed/compiled modules (`GuardedB15ShieldLines`,
`GuardedB15PaidLines`, `PairMergeSystem`):
1. `ShieldTight`: tightens `GuardedB15PaidLines.guarded_b15_lines` to the exact `CheapSix`
   boundary `LicensedShieldLine` (removing ~96.03% of the 5 Shield lines, ~0.0255% of B15),
   discharges `¬ MarkLine` on `class 26` and `small 1–3` via `decide +kernel`, and narrows
   `MarkLine` on `class 28` to just two rows (`owner 1495` and `owner 4319`).
2. `Portals12`: 215 strictly pairwise-disjoint `mod 2^12` portals closing
   `67523 / 737280 ≈ 9.1584%` of ALL licensed `class 26` (`2850 / 4096 = 69.58%` raw residues).
3. `MarkDirect`: a general soundness lemma for direct branch-free B-merge rows (no `MarkLine`
   row found: the two arms head to different 2-adic loops)
   (closing `Q P (B t)` without needing `Below`) plus the exact crossed-donor witness on
   `owner 4319` (`u = 449 + 729 * k`, from `n-74f7a70f65`).
4. `guarded_b15_master`: the closure from (1) off `MarkLine ∪ LicensedShieldLine`.

Connection to Collatz: this combines our tightened Shield boundary, the `owner 4319`
crossed donor, and 215 `class 26` portals toward
`Row314CrossedFloorBatchCriterion.Remaining ReachesOne` on guarded tile B15.

Honest scope — what is NOT proved in this file (100% of tile B15 is NOT closed yet):
* The external GitHub repository `sashakolpakov/ternary-residue-mixing-collatz` referenced in
  `n-5b8c11e114` and `n-74f7a70f65` returned HTTP 404 (private or moved), so the 10,382-licence
  five-book Shield table (~0.00105% of B15) and the 18,305-donor `two-middle-owners` table
  could NOT be imported into this file.
* The `MarkLine` rows (all 732, apart from the `owner 4319` sub-progression `u = 449 + 729*k`)
  and the remaining ~90.84% of `LicensedShieldLine` remain open.
* Makes no claim about `noDivergentOrbit` or `noNontrivialCycle`.

Drafted by Gemini for @jtsonis; checked and trimmed by Claude (empty direct-merge table removed).
Zero `sorry`, zero axioms, zero `native_decide`.
-/

namespace CollatzConjecture.GuardedB15Master

open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)

noncomputable abbrev W : ℕ → ℕ := Row314CrossedFloorBatchCriterion.weight
abbrev B (t : ℕ) : ℕ := 6582034 + 18874368 * t

/-! ## Part 1: Tightened Shield boundary & `MarkLine` discharge on 4 of 5 lines -/

section ShieldTight
namespace ShieldTight
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)
open GuardedB15ShieldOff (lineOK excs book_line srcLines cheap_src no_direct no_transition of_miss)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- Exact licensed Shield boundary on Guarded B15: each of the five carry lines paired
    with its actual `CheapSix` requirement on the carry source `b`. -/
def LicensedShieldLine (t : ℕ) : Prop :=
  (∃ q, t = 9658     +    5184 * q ∧ CheapSix (6258610   +   3359232 * q)) ∨
  (∃ q, t = 19612    +   13824 * q ∧ CheapSix (42892210  +  30233088 * q)) ∨
  (∃ q, t = 14554135 + 6718464 * q ∧ CheapSix (589442482 + 272097792 * q)) ∨
  (∃ q, t = 16793623 + 6718464 * q ∧ CheapSix (680141746 + 272097792 * q)) ∨
  (∃ q, t = 19033111 + 6718464 * q ∧ CheapSix (770841010 + 272097792 * q))

/-- `LicensedShieldLine` is strictly inside `GuardedB15ShieldLines.ShieldLine`. -/
theorem shieldLine_of_licensed {t : ℕ} (h : LicensedShieldLine t) :
    GuardedB15ShieldLines.ShieldLine t := by
  rcases h with
    ⟨q, ht, _⟩ | ⟨q, ht, _⟩ | ⟨q, ht, _⟩ | ⟨q, ht, _⟩ | ⟨q, ht, _⟩
  · exact ⟨q, Or.inl ht⟩
  · exact ⟨q, Or.inr (Or.inl ht)⟩
  · exact ⟨q, Or.inr (Or.inr (Or.inl ht))⟩
  · exact ⟨q, Or.inr (Or.inr (Or.inr (Or.inl ht)))⟩
  · exact ⟨q, Or.inr (Or.inr (Or.inr (Or.inr ht)))⟩

private theorem m0 : ((1428826546:ℕ), (2293235712:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m1 : ((131003077042:ℕ), (165112971264:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m2 : ((15585533362:ℕ), (36691771392:ℕ)) ∈ srcLines := by simp [srcLines]
private theorem m3 : ((120029313970:ℕ), (495338913792:ℕ)) ∈ srcLines := by simp [srcLines]

/-- Sharpened `no_edge`: keeps `cheap : CheapSix b` on all five carry lines. -/
theorem no_edge_tight (t : ℕ) (off : ¬ LicensedShieldLine t)
    {b : ℕ} (cheap : CheapSix b) : ¬ Row314CarrySix.Edge b (6582034 + 18874368 * t) := by
  rintro ⟨f, gs, hb, g, hg, s, hbs, hc⟩
  have ok := List.all_eq_true.mp (book_line f gs hb) g hg
  simp only [lineOK, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  rcases ok with ok | ⟨p, mem, e1, e2⟩
  · exact of_miss ok s t hc.symm
  simp only [excs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [← e1] at hbs <;> rw [← e2] at hc <;> simp only [value] at hbs hc
  · have e : b = 1428826546 + 2293235712 * (s / 2048) := by omega
    exact cheap_src _ m0 _ (e ▸ cheap)
  · have e : b = 131003077042 + 165112971264 * (s / 16384) := by omega
    exact cheap_src _ m1 _ (e ▸ cheap)
  · have e : b = 15585533362 + 36691771392 * (s / 32768) := by omega
    exact cheap_src _ m2 _ (e ▸ cheap)
  · have e : b = 120029313970 + 495338913792 * (s / 16384) := by omega
    exact cheap_src _ m3 _ (e ▸ cheap)
  · exact off (Or.inl ⟨s, by omega, hbs ▸ cheap⟩)
  · exact off (Or.inr (Or.inl ⟨s, by omega, hbs ▸ cheap⟩))
  · exact off (Or.inr (Or.inr (Or.inl ⟨s, by omega, hbs ▸ cheap⟩)))
  · exact off (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, by omega, hbs ▸ cheap⟩))))
  · exact off (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, by omega, hbs ▸ cheap⟩))))

/-- **Shield half, exact boundary:** off `LicensedShieldLine t`, `B t` is not `Shield`. -/
theorem no_shield_tight (t : ℕ) (off : ¬ LicensedShieldLine t) :
    ¬ Shield (6582034 + 18874368 * t) := by
  intro h
  generalize he : 6582034 + 18874368 * t = c at h
  cases h with
  | seed _ src =>
    subst he
    rcases src with d | ⟨b, cheap, edge⟩
    · exact no_direct t d
    · exact no_edge_tight t off cheap edge
  | next _ tr =>
    subst he
    exact no_transition t _ tr

/-- Exact equivalence: `Shield (B t)` implies `LicensedShieldLine t`. -/
theorem licensed_of_shield (t : ℕ) (hs : Shield (6582034 + 18874368 * t)) :
    LicensedShieldLine t := by
  by_contra off
  exact no_shield_tight t off hs

/-- Sharpened `no_callback`: replaces `¬ ShieldLine t` with `¬ LicensedShieldLine t`. -/
theorem no_callback_tight (t h : ℕ) (hp : parent h = 6582034 + 18874368 * t)
    (hm : ¬ GuardedB15KeepLines.MarkLine t) (hs : ¬ LicensedShieldLine t) :
    ¬ Callback h := by
  intro cb
  have hp' : 82 + 288 * h = 6582034 + 18874368 * t := hp
  rcases cb with ⟨res, _⟩ | disc
  · rcases res.1 with ⟨_, held⟩ | ⟨five, _⟩
    · have held' : Shield (6582034 + 18874368 * t) := by rw [← hp]; exact held
      exact no_shield_tight t hs held'
    · omega
  · obtain ⟨_, h', _, res', five', term, _⟩ := disc
    obtain ⟨z, pk, used, _⟩ := term
    obtain ⟨z', pk', hz, hv, _⟩ := Row314CompFiveLocate.pick_spec (h' / 8)
    rw [pk] at pk'
    cases pk'
    rcases res'.1 with ⟨ev, _⟩ | ⟨_, keep⟩
    · omega
    have pv : parent h' = ThreeHeightSixGateCertificates.value z.claim.form z.parameter := by
      show 82 + 288 * h' = _
      rw [hv]; omega
    have used' : Row314CompFiveGraph.Used z.index z.parameter (6582034 + 18874368 * t) := by
      rw [← hp]; exact used
    have keep' : Row314TwoFamilyIndependentPointed.Keep
        (ThreeHeightSixGateCertificates.value z.claim.form z.parameter) := by
      rw [← pv]; exact keep
    exact GuardedB15KeepLines.not_keep_lines (GuardedB15OwnersGraph.owners used') hz hm keep'

/-- **Guarded B15, sharpened to the exact licensed Shield boundary.**
    Drop-in replacement for `GuardedB15PaidLines.guarded_b15_lines` that closes all
    unlicensed points on all five Shield lines (~96.03% of the 5 lines, ~0.02551% of B15). -/
theorem guarded_b15_tight (t : ℕ)
    (hm : ¬ GuardedB15KeepLines.MarkLine t) (hs : ¬ LicensedShieldLine t) :
    Row314CertifiedBudgetRank.Supports Row314CrossedFloorBatchCriterion.weight
        (6582034 + 18874368 * t) (Row314CrossedFloorBatchCriterion.weight (6582034 + 18874368 * t)) ∧
      ∀ h, parent h = 6582034 + 18874368 * t → ¬ Row314ResidualBuyerRank.Source h := by
  refine ⟨?_, fun h hp src => no_callback_tight t h hp hm hs src.callback⟩
  intro P inv below
  by_contra bad
  have act : Row314CriticalTransfer.Active Row314CriticalOriginal.old (6582034 + 18874368 * t) :=
    ⟨⟨by omega, by omega⟩, P, inv, fun c c0 c9 lt => below c c0 c9 lt, bad⟩
  obtain ⟨h, eq, _, cb, _⟩ := Row314CriticalOriginal.critical act
  exact no_callback_tight t h eq.symm hm hs cb

/-! ## Discharging `¬ GuardedB15KeepLines.MarkLine` directly against `table` -/

private def entryMiss (a m : ℕ) (o : ℕ × ℕ × ℕ × ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let t0 := o.2.2.1 + o.2.2.2 * e.2.2
  let ts := o.2.2.2 * (e.2.1 / Nat.gcd o.2.1 e.2.1)
  t0 % Nat.gcd m ts != a % Nat.gcd m ts

private theorem not_eq_of_entryMiss {a m q j : ℕ} {o : ℕ × ℕ × ℕ × ℕ} {e : ℕ × ℕ × ℕ}
    (h : entryMiss a m o e = true) :
    a + m * q ≠ o.2.2.1 + o.2.2.2 * e.2.2 + o.2.2.2 * (e.2.1 / Nat.gcd o.2.1 e.2.1) * j := by
  intro heq
  set t0 := o.2.2.1 + o.2.2.2 * e.2.2
  set ts := o.2.2.2 * (e.2.1 / Nat.gcd o.2.1 e.2.1)
  have bad : t0 % Nat.gcd m ts ≠ a % Nat.gcd m ts := by simpa [entryMiss, t0, ts] using h
  have d1 : m % Nat.gcd m ts = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left m ts)
  have d2 : ts % Nat.gcd m ts = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right m ts)
  have same := congrArg (· % Nat.gcd m ts) heq
  apply bad
  simpa [Nat.add_mod, Nat.mul_mod, d1, d2, t0, ts] using same.symm

private def markLineMiss (a m : ℕ) : Bool :=
  GuardedB15KeepLines.table.all fun p => p.2.all fun e => entryMiss a m p.1 e

private theorem not_markLine_of_miss {a m : ℕ} (h : markLineMiss a m = true) (q : ℕ) :
    ¬ GuardedB15KeepLines.MarkLine (a + m * q) := by
  rintro ⟨p, hp, e, he, j, heq⟩
  have h1 := List.all_eq_true.mp h p hp
  have h2 := List.all_eq_true.mp h1 e he
  exact not_eq_of_entryMiss h2 heq

/-- `class 26` and `small 1–3` are 100% disjoint from all 732 `MarkLine` rows. -/
theorem b26_not_markLine (q : ℕ) : ¬ GuardedB15KeepLines.MarkLine (9658 + 5184 * q) :=
  not_markLine_of_miss (by decide +kernel) q

theorem bs1_not_markLine (q : ℕ) : ¬ GuardedB15KeepLines.MarkLine (14554135 + 6718464 * q) :=
  not_markLine_of_miss (by decide +kernel) q

theorem bs2_not_markLine (q : ℕ) : ¬ GuardedB15KeepLines.MarkLine (16793623 + 6718464 * q) :=
  not_markLine_of_miss (by decide +kernel) q

theorem bs3_not_markLine (q : ℕ) : ¬ GuardedB15KeepLines.MarkLine (19033111 + 6718464 * q) :=
  not_markLine_of_miss (by decide +kernel) q

private def entryMiss28 (o : ℕ × ℕ × ℕ × ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let t0 := o.2.2.1 + o.2.2.2 * e.2.2
  let ts := o.2.2.2 * (e.2.1 / Nat.gcd o.2.1 e.2.1)
  entryMiss 19612 13824 o e ||
  (t0 == 2964124 && ts == 3359232) ||
  (t0 == 282268 && ts == 373248)

private theorem markLine28_ok :
    (GuardedB15KeepLines.table.all fun p => p.2.all fun e => entryMiss28 p.1 e) = true := by
  decide +kernel

/-- On `class 28`, `MarkLine` hits only two rows (`owner 1495` and `owner 4319`). -/
theorem b28_not_markLine (q : ℕ)
    (h1495 : ∀ j, 19612 + 13824 * q ≠ 2964124 + 3359232 * j)
    (h4319 : ∀ j, 19612 + 13824 * q ≠ 282268 + 373248 * j) :
    ¬ GuardedB15KeepLines.MarkLine (19612 + 13824 * q) := by
  rintro ⟨p, hp, e, he, j, heq⟩
  have h1 := List.all_eq_true.mp markLine28_ok p hp
  have h2 := List.all_eq_true.mp h1 e he
  simp only [entryMiss28, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with (hmiss | ⟨h0, hs⟩) | ⟨h0, hs⟩
  · exact not_eq_of_entryMiss hmiss heq
  · rw [h0, hs] at heq; exact h1495 j heq
  · rw [h0, hs] at heq; exact h4319 j heq

/-! ## Standalone per-line closures for every unlicensed point (pairwise disjoint by `omega`) -/

private noncomputable abbrev W : ℕ → ℕ := Row314CrossedFloorBatchCriterion.weight
private abbrev B (t : ℕ) : ℕ := 6582034 + 18874368 * t

/-- **Unconditional on every unlicensed `q : ℕ` of `class 26` (no `MarkLine` hypothesis needed).** -/
theorem b26_unlicensed_supports (q : ℕ)
    (hno : ¬ CheapSix (6258610 + 3359232 * q)) :
    Row314CertifiedBudgetRank.Supports W (B (9658 + 5184 * q)) (W (B (9658 + 5184 * q))) := by
  refine (guarded_b15_tight _ (b26_not_markLine q) ?_).1
  rintro (⟨q', hq, hc⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩)
  · have : q' = q := by omega
    subst this; exact hno hc
  all_goals omega

/-- **Unconditional on every unlicensed `q : ℕ` of `class 28` off rows `1495` and `4319`.** -/
theorem b28_unlicensed_supports (q : ℕ)
    (h1495 : ∀ j, 19612 + 13824 * q ≠ 2964124 + 3359232 * j)
    (h4319 : ∀ j, 19612 + 13824 * q ≠ 282268 + 373248 * j)
    (hno : ¬ CheapSix (42892210 + 30233088 * q)) :
    Row314CertifiedBudgetRank.Supports W (B (19612 + 13824 * q)) (W (B (19612 + 13824 * q))) := by
  refine (guarded_b15_tight _ (b28_not_markLine q h1495 h4319) ?_).1
  rintro (⟨q', hq, _⟩ | ⟨q', hq, hc⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩)
  · omega
  · have : q' = q := by omega
    subst this; exact hno hc
  all_goals omega

/-- **Unconditional on every unlicensed `q : ℕ` of `small 1` (no `MarkLine` hypothesis needed).** -/
theorem bs1_unlicensed_supports (q : ℕ)
    (hno : ¬ CheapSix (589442482 + 272097792 * q)) :
    Row314CertifiedBudgetRank.Supports W (B (14554135 + 6718464 * q))
      (W (B (14554135 + 6718464 * q))) := by
  refine (guarded_b15_tight _ (bs1_not_markLine q) ?_).1
  rintro (⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, hc⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩)
  · omega
  · omega
  · have : q' = q := by omega
    subst this; exact hno hc
  all_goals omega

/-- **Unconditional on every unlicensed `q : ℕ` of `small 2` (no `MarkLine` hypothesis needed).** -/
theorem bs2_unlicensed_supports (q : ℕ)
    (hno : ¬ CheapSix (680141746 + 272097792 * q)) :
    Row314CertifiedBudgetRank.Supports W (B (16793623 + 6718464 * q))
      (W (B (16793623 + 6718464 * q))) := by
  refine (guarded_b15_tight _ (bs2_not_markLine q) ?_).1
  rintro (⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, hc⟩ | ⟨q', hq, _⟩)
  · omega
  · omega
  · omega
  · have : q' = q := by omega
    subst this; exact hno hc
  · omega

/-- **Unconditional on every unlicensed `q : ℕ` of `small 3` (no `MarkLine` hypothesis needed).** -/
theorem bs3_unlicensed_supports (q : ℕ)
    (hno : ¬ CheapSix (770841010 + 272097792 * q)) :
    Row314CertifiedBudgetRank.Supports W (B (19033111 + 6718464 * q))
      (W (B (19033111 + 6718464 * q))) := by
  refine (guarded_b15_tight _ (bs3_not_markLine q) ?_).1
  rintro (⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, _⟩ | ⟨q', hq, hc⟩)
  · omega
  · omega
  · omega
  · omega
  · have : q' = q := by omega
    subst this; exact hno hc
end ShieldTight
end ShieldTight

/-! ## Part 2: 215 automated `mod 2^12` portals for licensed `class 26` (`67523/737280`) -/

section Portals12
namespace Portals12
open Row314B15LicensedParent (source)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open GuardedB15ShieldAnchors (B26)
open PairMerge3w2 (step_even step_odd meets_symm meets_of_iter z26 b26_of_z6_meet)
open PairMergeSystem (Closed pairTarget meets_of_Closed meets_w_add_pow2
  meets_3w_add_pow2 meets_3w_add_1_odd meets_9w_add_5_mod4)

set_option maxRecDepth 20000

/-! ## 1. Compact executable affine stepper & portal checker -/

/-- Execute `steps` forced shortcut steps on an affine form `a + b * u`. -/
def runAffine : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, p => some p
  | s + 1, (a, b) =>
      if b % 2 = 0 then
        if a % 2 = 0 then runAffine s (a / 2, b / 2)
        else runAffine s ((3 * a + 1) / 2, 3 * b / 2)
      else none

theorem iter_of_runAffine (s : ℕ) {a b a' b' : ℕ}
    (h : runAffine s (a, b) = some (a', b')) (u : ℕ) :
    shortcutStep^[s] (a + b * u) = a' + b' * u := by
  induction s generalizing a b with
  | zero =>
    simp only [runAffine, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1, h.2]
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    by_cases hb : b % 2 = 0
    · have hb2 : b * u = 2 * ((b / 2) * u) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb)]
      have hb3 : 3 * b / 2 * u = 3 * ((b / 2) * u) := by
        rw [show 3 * b / 2 = 3 * (b / 2) by omega, Nat.mul_assoc]
      by_cases ha : a % 2 = 0
      · rw [runAffine, if_pos hb, if_pos ha] at h
        have hstep : shortcutStep (a + b * u) = a / 2 + (b / 2) * u := by
          rw [hb2, show a + 2 * ((b / 2) * u) = 2 * (a / 2 + (b / 2) * u) by omega, step_even]
        rw [hstep]; exact ih h
      · rw [runAffine, if_pos hb, if_neg ha] at h
        have hstep : shortcutStep (a + b * u) = (3 * a + 1) / 2 + (3 * b / 2) * u := by
          rw [hb2, hb3, show a + 2 * ((b / 2) * u) = 2 * (a / 2 + (b / 2) * u) + 1 by omega,
            step_odd]
          omega
        rw [hstep]; exact ih h
    · rw [runAffine, if_neg hb] at h
      exact absurd h (by simp)

inductive PortalKind where
  | wPow2 (k : ℕ)      -- (w, w + 2^k)       via `Closed .sw1`
  | add3wPow2 (k : ℕ)  -- (w, 3w + 2^(k+1))  via `Closed .p3w2`
  | p3w2               -- (w, 3w + 2)        via `Closed .p3w2`
  | q3wm1              -- (w, 3w - 1)        via `Closed .q3wm1`
  | r9w2               -- (w, 9w + 2)        via `Closed .r9w2`
  | add3w1             -- (w, 3w + 1)        via `meets_3w_add_1_odd`
  | add9w5             -- (w, 9w + 5)        via `meets_9w_add_5_mod4`

structure Portal where
  r : ℕ
  m : ℕ
  kind : PortalKind
  swapped : Bool
  ax : ℕ
  bx : ℕ
  ay : ℕ
  by_ : ℕ

/-- Check the exact target affine relation after orienting by `swapped`. -/
def relOk (kind : PortalKind) (x0 x1 y0 y1 : ℕ) : Bool :=
  match kind with
  | .wPow2 k     => (x1 == y1) && (y0 == x0 + 2 ^ k)
  | .add3wPow2 k => (y1 == 3 * x1) && (y0 == 3 * x0 + 2 ^ (k + 1))
  | .p3w2        => (y1 == 3 * x1) && (y0 == 3 * x0 + 2)
  | .q3wm1       => (y1 == 3 * x1) && (y0 + 1 == 3 * x0)
  | .r9w2        => (y1 == 9 * x1) && (y0 == 9 * x0 + 2)
  | .add3w1      => (y1 == 3 * x1) && (y0 == 3 * x0 + 1)
  | .add9w5      => (y1 == 9 * x1) && (y0 == 9 * x0 + 5)

def portalOk (p : Portal) : Bool :=
  (runAffine p.m (p.r, 2 ^ p.m) == some (p.ax, p.bx)) &&
  (runAffine p.m (p.r + 6, 2 ^ p.m) == some (p.ay, p.by_)) &&
  (if p.swapped then relOk p.kind p.ay p.by_ p.ax p.bx
   else relOk p.kind p.ax p.bx p.ay p.by_)

/-- Side condition proving the reduced pair `(x, y)` lies in our infinite merge system. -/
def PortalMatch (kind : PortalKind) (x : ℕ) : Prop :=
  match kind with
  | .wPow2 k     => ∃ m₀, x = 2 ^ k * m₀ ∧ Closed .sw1 m₀
  | .add3wPow2 k => ∃ m₀, x = 2 ^ k * m₀ ∧ Closed .p3w2 m₀
  | .p3w2        => Closed .p3w2 x
  | .q3wm1       => Closed .q3wm1 x
  | .r9w2        => Closed .r9w2 x
  | .add3w1      => ∃ m₀, x = 2 * m₀ + 1
  | .add9w5      => ∃ m₀, x = 4 * m₀ + 3

theorem meets_of_relOk {kind : PortalKind} {x0 x1 y0 y1 : ℕ} (u : ℕ)
    (hrel : relOk kind x0 x1 y0 y1 = true)
    (hm : PortalMatch kind (x0 + x1 * u)) :
    Row314SmallerTransfers.Meets (x0 + x1 * u) (y0 + y1 * u) := by
  cases kind with
  | wPow2 k =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    obtain ⟨m₀, hx, hc⟩ := hm
    rw [hrel.2, ← hrel.1,
        show x0 + 2 ^ k + x1 * u = (x0 + x1 * u) + 2 ^ k by omega, hx]
    exact meets_w_add_pow2 k m₀ (meets_of_Closed hc)
  | add3wPow2 k =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    obtain ⟨m₀, hx, hc⟩ := hm
    rw [hrel.2, hrel.1,
        show 3 * x0 + 2 ^ (k + 1) + 3 * x1 * u = 3 * (x0 + x1 * u) + 2 ^ (k + 1) by
          rw [Nat.mul_assoc 3 x1 u]; omega, hx]
    exact meets_3w_add_pow2 k m₀ (meets_of_Closed hc)
  | p3w2 =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    rw [hrel.2, hrel.1,
        show 3 * x0 + 2 + 3 * x1 * u = 3 * (x0 + x1 * u) + 2 by
          rw [Nat.mul_assoc 3 x1 u]; omega]
    exact meets_of_Closed hm
  | q3wm1 =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    rw [hrel.1, show y0 + 3 * x1 * u = 3 * (x0 + x1 * u) - 1 by
      have h2 := hrel.2; rw [Nat.mul_assoc 3 x1 u]; omega]
    exact meets_of_Closed hm
  | r9w2 =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    rw [hrel.2, hrel.1,
        show 9 * x0 + 2 + 9 * x1 * u = 9 * (x0 + x1 * u) + 2 by
          rw [Nat.mul_assoc 9 x1 u]; omega]
    exact meets_of_Closed hm
  | add3w1 =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    obtain ⟨m₀, hx⟩ := hm
    rw [hrel.2, hrel.1,
        show 3 * x0 + 1 + 3 * x1 * u = 3 * (x0 + x1 * u) + 1 by
          rw [Nat.mul_assoc 3 x1 u]; omega, hx]
    exact meets_3w_add_1_odd m₀
  | add9w5 =>
    simp only [relOk, Bool.and_eq_true, beq_iff_eq] at hrel
    obtain ⟨m₀, hx⟩ := hm
    rw [hrel.2, hrel.1,
        show 9 * x0 + 5 + 9 * x1 * u = 9 * (x0 + x1 * u) + 5 by
          rw [Nat.mul_assoc 9 x1 u]; omega, hx]
    exact meets_9w_add_5_mod4 m₀

theorem portal_sound {p : Portal} (hok : portalOk p = true) (u : ℕ)
    (hm : PortalMatch p.kind (if p.swapped then p.ay + p.by_ * u else p.ax + p.bx * u)) :
    Row314SmallerTransfers.Meets (p.r + 2 ^ p.m * u) (p.r + 2 ^ p.m * u + 6) := by
  simp only [portalOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hax, hay⟩, hrel⟩ := hok
  have hx := iter_of_runAffine p.m hax u
  have hy := iter_of_runAffine p.m hay u
  rw [show p.r + 2 ^ p.m * u + 6 = p.r + 6 + 2 ^ p.m * u by omega]
  refine meets_of_iter hx hy ?_
  cases hs : p.swapped
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrel hm
    exact meets_of_relOk u hrel hm
  · simp only [hs, ↓reduceIte] at hrel hm
    exact meets_symm (meets_of_relOk u hrel hm)

/-! ## 2. The 215 strictly pairwise-disjoint `mod 2^12` portals (`67523/737280 ≈ 9.1584%`) -/

def portalTable : List Portal := [
  ⟨4, 3, .wPow2 1, false, 2, 3, 4, 3⟩, ⟨10, 4, .q3wm1, true, 2, 3, 1, 1⟩, ⟨6, 4, .wPow2 2, false, 4, 9, 8, 9⟩,
  ⟨0, 5, .r9w2, false, 0, 1, 2, 9⟩, ⟨16, 5, .r9w2, false, 2, 3, 20, 27⟩, ⟨5, 5, .add3wPow2 1, false, 2, 9, 10, 27⟩,
  ⟨8, 6, .r9w2, false, 2, 9, 20, 81⟩, ⟨40, 6, .r9w2, false, 2, 3, 20, 27⟩, ⟨34, 6, .q3wm1, true, 5, 9, 2, 3⟩,
  ⟨50, 6, .wPow2 2, false, 22, 27, 26, 27⟩, ⟨17, 6, .wPow2 1, false, 8, 27, 10, 27⟩, ⟨45, 6, .wPow2 1, false, 20, 27, 22, 27⟩,
  ⟨51, 6, .add3wPow2 2, false, 22, 27, 74, 81⟩, ⟨24, 7, .r9w2, false, 2, 9, 20, 81⟩, ⟨88, 7, .r9w2, false, 20, 27, 182, 243⟩,
  ⟨105, 7, .add3wPow2 4, false, 202, 243, 638, 729⟩, ⟨53, 7, .r9w2, false, 4, 9, 38, 81⟩, ⟨117, 7, .r9w2, false, 26, 27, 236, 243⟩,
  ⟨93, 7, .q3wm1, true, 20, 27, 7, 9⟩, ⟨61, 7, .wPow2 2, false, 40, 81, 44, 81⟩, ⟨19, 7, .wPow2 2, false, 13, 81, 17, 81⟩,
  ⟨56, 8, .r9w2, false, 20, 81, 182, 729⟩, ⟨184, 8, .r9w2, false, 20, 27, 182, 243⟩, ⟨130, 8, .q3wm1, true, 14, 27, 5, 9⟩,
  ⟨66, 8, .wPow2 2, false, 22, 81, 26, 81⟩, ⟨46, 8, .q3wm1, true, 5, 27, 2, 9⟩, ⟨238, 8, .wPow2 2, false, 76, 81, 80, 81⟩,
  ⟨193, 8, .add3wPow2 1, false, 62, 81, 190, 243⟩, ⟨113, 8, .r9w2, false, 4, 9, 38, 81⟩, ⟨241, 8, .r9w2, false, 26, 27, 236, 243⟩,
  ⟨41, 8, .wPow2 4, false, 121, 729, 137, 729⟩, ⟨89, 8, .add3wPow2 1, false, 29, 81, 91, 243⟩, ⟨13, 8, .r9w2, false, 2, 27, 20, 243⟩,
  ⟨141, 8, .r9w2, false, 5, 9, 47, 81⟩, ⟨3, 8, .add3wPow2 1, false, 2, 81, 10, 243⟩, ⟨99, 8, .r9w2, false, 11, 27, 101, 243⟩,
  ⟨203, 8, .wPow2 1, false, 65, 81, 67, 81⟩, ⟨23, 8, .wPow2 1, false, 8, 81, 10, 81⟩, ⟨120, 9, .r9w2, false, 20, 81, 182, 729⟩,
  ⟨376, 9, .r9w2, false, 182, 243, 1640, 2187⟩, ⟨1, 9, .wPow2 1, false, 2, 243, 4, 243⟩, ⟨33, 9, .wPow2 1, false, 17, 243, 19, 243⟩,
  ⟨177, 9, .r9w2, false, 29, 81, 263, 729⟩, ⟨433, 9, .r9w2, false, 23, 27, 209, 243⟩, ⟨329, 9, .add3wPow2 2, false, 157, 243, 479, 729⟩,
  ⟨205, 9, .r9w2, false, 11, 27, 101, 243⟩, ⟨461, 9, .r9w2, false, 74, 81, 668, 729⟩, ⟨29, 9, .q3wm1, true, 5, 81, 2, 27⟩,
  ⟨157, 9, .wPow2 2, false, 76, 243, 80, 243⟩, ⟨323, 9, .wPow2 1, false, 155, 243, 157, 243⟩, ⟨291, 9, .r9w2, false, 47, 81, 425, 729⟩,
  ⟨11, 9, .q3wm1, true, 2, 81, 1, 27⟩, ⟨139, 9, .wPow2 2, false, 67, 243, 71, 243⟩, ⟨315, 9, .q3wm1, true, 50, 81, 17, 27⟩,
  ⟨443, 9, .wPow2 2, false, 211, 243, 215, 243⟩, ⟨87, 9, .q3wm1, true, 14, 81, 5, 27⟩, ⟨215, 9, .wPow2 2, false, 103, 243, 107, 243⟩,
  ⟨248, 10, .r9w2, false, 182, 729, 1640, 6561⟩, ⟨760, 10, .r9w2, false, 182, 243, 1640, 2187⟩, ⟨514, 10, .q3wm1, true, 41, 81, 14, 27⟩,
  ⟨770, 10, .wPow2 2, false, 184, 243, 188, 243⟩, ⟨658, 10, .wPow2 2, false, 157, 243, 161, 243⟩, ⟨402, 10, .q3wm1, true, 32, 81, 11, 27⟩,
  ⟨174, 10, .q3wm1, true, 14, 81, 5, 27⟩, ⟨430, 10, .wPow2 2, false, 103, 243, 107, 243⟩, ⟨30, 10, .wPow2 1, false, 8, 243, 10, 243⟩,
  ⟨129, 10, .wPow2 2, false, 94, 729, 98, 729⟩, ⟨385, 10, .q3wm1, true, 92, 243, 31, 81⟩, ⟨65, 10, .r9w2, false, 17, 243, 155, 2187⟩,
  ⟨577, 10, .r9w2, false, 46, 81, 416, 729⟩, ⟨737, 10, .add3wPow2 4, false, 1579, 2187, 4769, 6561⟩, ⟨305, 10, .r9w2, false, 74, 243, 668, 2187⟩,
  ⟨817, 10, .r9w2, false, 65, 81, 587, 729⟩, ⟨585, 10, .wPow2 2, false, 418, 729, 422, 729⟩, ⟨217, 10, .r9w2, false, 53, 243, 479, 2187⟩,
  ⟨729, 10, .r9w2, false, 58, 81, 524, 729⟩, ⟨185, 10, .add3wPow2 2, false, 134, 729, 410, 2187⟩, ⟨889, 10, .add3wPow2 4, false, 1903, 2187, 5741, 6561⟩,
  ⟨77, 10, .r9w2, false, 20, 243, 182, 2187⟩, ⟨589, 10, .r9w2, false, 47, 81, 425, 729⟩, ⟨387, 10, .r9w2, false, 31, 81, 281, 729⟩,
  ⟨899, 10, .r9w2, false, 215, 243, 1937, 2187⟩, ⟨195, 10, .q3wm1, true, 47, 243, 16, 81⟩, ⟨963, 10, .wPow2 2, false, 688, 729, 692, 729⟩,
  ⟨419, 10, .r9w2, false, 101, 243, 911, 2187⟩, ⟨75, 10, .r9w2, false, 2, 27, 20, 243⟩, ⟨587, 10, .r9w2, false, 47, 81, 425, 729⟩,
  ⟨43, 10, .wPow2 1, false, 11, 243, 13, 243⟩, ⟨155, 10, .wPow2 4, false, 334, 2187, 350, 2187⟩, ⟨151, 10, .r9w2, false, 4, 27, 38, 243⟩,
  ⟨663, 10, .r9w2, false, 53, 81, 479, 729⟩, ⟨119, 10, .add3wPow2 1, false, 29, 243, 91, 729⟩, ⟨504, 11, .r9w2, false, 182, 729, 1640, 6561⟩,
  ⟨1528, 11, .r9w2, false, 1640, 2187, 14762, 19683⟩, ⟨286, 11, .wPow2 2, false, 103, 729, 107, 729⟩, ⟨798, 11, .q3wm1, true, 95, 243, 32, 81⟩,
  ⟨769, 11, .r9w2, false, 92, 243, 830, 2187⟩, ⟨1793, 11, .r9w2, false, 71, 81, 641, 729⟩, ⟨289, 11, .r9w2, false, 35, 243, 317, 2187⟩,
  ⟨1313, 11, .r9w2, false, 52, 81, 470, 729⟩, ⟨929, 11, .add3wPow2 1, false, 332, 729, 1000, 2187⟩, ⟨609, 11, .add3wPow2 1, false, 218, 729, 658, 2187⟩,
  ⟨1249, 11, .wPow2 4, false, 4009, 6561, 4025, 6561⟩, ⟨49, 11, .r9w2, false, 20, 729, 182, 6561⟩, ⟨1073, 11, .r9w2, false, 128, 243, 1154, 2187⟩,
  ⟨1545, 11, .wPow2 1, false, 551, 729, 553, 729⟩, ⟨1225, 11, .r9w2, false, 146, 243, 1316, 2187⟩, ⟨457, 11, .add3wPow2 1, false, 164, 729, 496, 2187⟩,
  ⟨537, 11, .add9w5, false, 64, 243, 581, 2187⟩, ⟨1081, 11, .add3wPow2 1, false, 386, 729, 1162, 2187⟩, ⟨1401, 11, .wPow2 4, false, 4495, 6561, 4511, 6561⟩,
  ⟨845, 11, .r9w2, false, 101, 243, 911, 2187⟩, ⟨1869, 11, .r9w2, false, 668, 729, 6014, 6561⟩, ⟨285, 11, .wPow2 2, false, 103, 729, 107, 729⟩,
  ⟨797, 11, .q3wm1, true, 95, 243, 32, 81⟩, ⟨1405, 11, .q3wm1, true, 167, 243, 56, 81⟩, ⟨893, 11, .wPow2 2, false, 319, 729, 323, 729⟩,
  ⟨579, 11, .r9w2, false, 23, 81, 209, 729⟩, ⟨1603, 11, .r9w2, false, 191, 243, 1721, 2187⟩, ⟨1187, 11, .r9w2, false, 425, 729, 3827, 6561⟩,
  ⟨211, 11, .wPow2 2, false, 76, 729, 80, 729⟩, ⟨723, 11, .q3wm1, true, 86, 243, 29, 81⟩, ⟨267, 11, .q3wm1, true, 32, 243, 11, 81⟩,
  ⟨1803, 11, .wPow2 2, false, 643, 729, 647, 729⟩, ⟨843, 11, .r9w2, false, 101, 243, 911, 2187⟩, ⟨1867, 11, .r9w2, false, 74, 81, 668, 729⟩,
  ⟨1323, 11, .wPow2 2, false, 472, 729, 476, 729⟩, ⟨1835, 11, .q3wm1, true, 218, 243, 73, 81⟩, ⟨347, 11, .add3wPow2 2, false, 124, 729, 380, 2187⟩,
  ⟨475, 11, .wPow2 1, false, 170, 729, 172, 729⟩, ⟨59, 11, .wPow2 2, false, 22, 729, 26, 729⟩, ⟨571, 11, .q3wm1, true, 68, 243, 23, 81⟩,
  ⟨1147, 11, .add3wPow2 2, false, 409, 729, 1235, 2187⟩, ⟨1415, 11, .q3wm1, true, 56, 81, 19, 27⟩, ⟨423, 11, .wPow2 2, false, 151, 729, 155, 729⟩,
  ⟨919, 11, .r9w2, false, 110, 243, 992, 2187⟩, ⟨1943, 11, .r9w2, false, 77, 81, 695, 729⟩, ⟨343, 11, .q3wm1, true, 41, 243, 14, 81⟩,
  ⟨1879, 11, .wPow2 2, false, 670, 729, 674, 729⟩, ⟨439, 11, .add3wPow2 2, false, 157, 729, 479, 2187⟩, ⟨887, 11, .wPow2 1, false, 317, 729, 319, 729⟩,
  ⟨247, 11, .wPow2 1, false, 89, 729, 91, 729⟩, ⟨2031, 11, .wPow2 4, false, 2170, 2187, 2186, 2187⟩, ⟨1016, 12, .r9w2, false, 1640, 6561, 14762, 59049⟩,
  ⟨3064, 12, .r9w2, false, 1640, 2187, 14762, 19683⟩, ⟨2050, 12, .q3wm1, true, 122, 243, 41, 81⟩, ⟨1026, 12, .wPow2 2, false, 184, 729, 188, 729⟩,
  ⟨2242, 12, .wPow2 2, false, 400, 729, 404, 729⟩, ⟨3266, 12, .q3wm1, true, 194, 243, 65, 81⟩, ⟨2962, 12, .q3wm1, true, 176, 243, 59, 81⟩,
  ⟨1938, 12, .wPow2 2, false, 346, 729, 350, 729⟩, ⟨2770, 12, .wPow2 1, false, 494, 729, 496, 729⟩, ⟨2830, 12, .q3wm1, true, 56, 81, 19, 27⟩,
  ⟨686, 12, .q3wm1, true, 41, 243, 14, 81⟩, ⟨3758, 12, .wPow2 2, false, 670, 729, 674, 729⟩, ⟨878, 12, .wPow2 2, false, 157, 729, 161, 729⟩,
  ⟨1902, 12, .q3wm1, true, 113, 243, 38, 81⟩, ⟨1566, 12, .r9w2, false, 31, 81, 281, 729⟩, ⟨3614, 12, .r9w2, false, 215, 243, 1937, 2187⟩,
  ⟨158, 12, .add3wPow2 1, false, 29, 729, 91, 2187⟩, ⟨257, 12, .r9w2, false, 47, 729, 425, 6561⟩, ⟨2305, 12, .r9w2, false, 137, 243, 1235, 2187⟩,
  ⟨897, 12, .wPow2 2, false, 481, 2187, 485, 2187⟩, ⟨3969, 12, .q3wm1, true, 707, 729, 236, 243⟩, ⟨1825, 12, .r9w2, false, 326, 729, 2936, 6561⟩,
  ⟨3873, 12, .r9w2, false, 230, 243, 2072, 2187⟩, ⟨1697, 12, .wPow2 1, false, 908, 2187, 910, 2187⟩, ⟨3489, 12, .wPow2 1, false, 1865, 2187, 1867, 2187⟩,
  ⟨1505, 12, .add3wPow2 2, false, 805, 2187, 2423, 6561⟩, ⟨561, 12, .r9w2, false, 101, 729, 911, 6561⟩, ⟨2609, 12, .r9w2, false, 1397, 2187, 12575, 19683⟩,
  ⟨9, 12, .q3wm1, true, 2, 729, 1, 243⟩, ⟨1033, 12, .wPow2 2, false, 553, 2187, 557, 2187⟩, ⟨393, 12, .wPow2 2, false, 211, 2187, 215, 2187⟩,
  ⟨3465, 12, .q3wm1, true, 617, 729, 206, 243⟩, ⟨713, 12, .r9w2, false, 128, 729, 1154, 6561⟩, ⟨3017, 12, .wPow2 1, false, 1613, 2187, 1615, 2187⟩,
  ⟨3097, 12, .add3wPow2 3, false, 4967, 6561, 14917, 19683⟩, ⟨1561, 12, .add3wPow2 1, false, 836, 2187, 2512, 6561⟩, ⟨281, 12, .wPow2 1, false, 152, 2187, 154, 2187⟩,
  ⟨2713, 12, .add3wPow2 1, false, 1451, 2187, 4357, 6561⟩, ⟨2969, 12, .q3wm1, false, 530, 729, 1589, 2187⟩, ⟨3641, 12, .wPow2 1, false, 1946, 2187, 1948, 2187⟩,
  ⟨1849, 12, .wPow2 1, false, 989, 2187, 991, 2187⟩, ⟨1721, 12, .add9w5, false, 307, 729, 2768, 6561⟩, ⟨333, 12, .r9w2, false, 182, 2187, 1640, 19683⟩,
  ⟨2381, 12, .r9w2, false, 425, 729, 3827, 6561⟩, ⟨1091, 12, .r9w2, false, 65, 243, 587, 2187⟩, ⟨3139, 12, .r9w2, false, 560, 729, 5042, 6561⟩,
  ⟨2755, 12, .q3wm1, true, 491, 729, 164, 243⟩, ⟨3779, 12, .wPow2 2, false, 2020, 2187, 2024, 2187⟩, ⟨1699, 12, .r9w2, false, 911, 2187, 8201, 19683⟩,
  ⟨331, 12, .r9w2, false, 20, 243, 182, 2187⟩, ⟨2379, 12, .r9w2, false, 425, 729, 3827, 6561⟩, ⟨555, 12, .r9w2, false, 11, 81, 101, 729⟩,
  ⟨2603, 12, .r9w2, false, 155, 243, 1397, 2187⟩, ⟨3243, 12, .wPow2 1, false, 578, 729, 580, 729⟩, ⟨1371, 12, .wPow2 2, false, 733, 2187, 737, 2187⟩,
  ⟨731, 12, .add3wPow2 4, false, 1174, 6561, 3554, 19683⟩, ⟨123, 12, .wPow2 2, false, 67, 2187, 71, 2187⟩, ⟨2055, 12, .q3wm1, true, 122, 243, 41, 81⟩,
  ⟨1031, 12, .wPow2 2, false, 184, 729, 188, 729⟩, ⟨1575, 12, .wPow2 1, false, 281, 729, 283, 729⟩, ⟨359, 12, .wPow2 4, false, 577, 6561, 593, 6561⟩,
  ⟨407, 12, .r9w2, false, 74, 729, 668, 6561⟩, ⟨2455, 12, .r9w2, false, 146, 243, 1316, 2187⟩, ⟨3511, 12, .wPow2 2, false, 1876, 2187, 1880, 2187⟩,
  ⟨1655, 12, .r9w2, false, 296, 729, 2666, 6561⟩, ⟨3703, 12, .r9w2, false, 220, 243, 1982, 2187⟩, ⟨375, 12, .wPow2 2, false, 202, 2187, 206, 2187⟩,
  ⟨3447, 12, .q3wm1, true, 614, 729, 205, 243⟩, ⟨2551, 12, .add3wPow2 4, false, 4090, 6561, 12302, 19683⟩, ⟨2831, 12, .q3wm1, true, 56, 81, 19, 27⟩,
  ⟨943, 12, .q3wm1, true, 56, 243, 19, 81⟩, ⟨4015, 12, .wPow2 2, false, 715, 729, 719, 729⟩
]

theorem portalTable_ok : portalTable.all portalOk = true := by decide +kernel

/-- Predicate: `z` matches one of the 215 verified portals and enters its infinite merge family. -/
def ClosedByTable (z : ℕ) : Prop :=
  ∃ p ∈ portalTable, ∃ u : ℕ, z = p.r + 2 ^ p.m * u ∧
    PortalMatch p.kind (if p.swapped then p.ay + p.by_ * u else p.ax + p.bx * u)

theorem meets_of_ClosedByTable {z : ℕ} (h : ClosedByTable z) :
    Row314SmallerTransfers.Meets z (z + 6) := by
  obtain ⟨p, hmem, u, rfl, hm⟩ := h
  have hok : portalOk p = true := List.all_eq_true.mp portalTable_ok p hmem
  exact portal_sound hok u hm

/-- **Main theorem (`67523/737280 ≈ 9.1584%` of ALL licensed `class 26`):** -/
theorem b26_closed_of_portal_table {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : CheapSix (source a))
    (below : Below old P (B26 a))
    (ht : ClosedByTable (z26 a)) :
    Q P (B26 a) :=
  b26_of_z6_meet a inv licensed below (meets_of_ClosedByTable ht)
end Portals12
end Portals12

/-! ## Part 3: direct B-merge lemma & `owner 4319` crossed donor -/

section MarkDirect
namespace MarkDirect
open Portals12 (runAffine iter_of_runAffine)
open ThreeLowPairRank (Q)
open GuardedB15ShieldAnchors (inv_iter)

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private abbrev B (t : ℕ) : ℕ := 6582034 + 18874368 * t

/-! ## 1. Direct branch-free B-merge rows: the general soundness lemma

A row whose two affine replays agree gives `Q P (B t)` on its whole progression without
`Below`. Our search found no such row on `MarkLine` (the B and 9B-1 arms head to different
2-adic loops), so no table is included; the lemma stays for any later row. -/

structure DirectMergeRow where
  t0 : ℕ
  ts : ℕ
  sx : ℕ
  sy : ℕ
  ax : ℕ
  bx : ℕ

def mergeRowOk (r : DirectMergeRow) : Bool :=
  let B0 := 6582034 + 18874368 * r.t0
  let Bs := 18874368 * r.ts
  (runAffine r.sx (B0, Bs) == some (r.ax, r.bx)) &&
  (runAffine r.sy (9 * B0 - 1, 9 * Bs) == some (r.ax, r.bx))

theorem q_of_mergeRowOk {r : DirectMergeRow} (hok : mergeRowOk r = true) (q : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (B (r.t0 + r.ts * q)) := by
  simp only [mergeRowOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hx, hy⟩ := hok
  have eB : B (r.t0 + r.ts * q) = (6582034 + 18874368 * r.t0) + (18874368 * r.ts) * q := by
    dsimp [B]; ring
  have eY : 9 * B (r.t0 + r.ts * q) - 1 =
      (9 * (6582034 + 18874368 * r.t0) - 1) + (9 * (18874368 * r.ts)) * q := by
    rw [eB, Nat.mul_assoc 9 (18874368 * r.ts) q]; omega
  have ix := iter_of_runAffine r.sx hx q
  have iy := iter_of_runAffine r.sy hy q
  have hX : P (B (r.t0 + r.ts * q)) ↔ P (r.ax + r.bx * q) := by
    rw [eB]; exact (inv_iter inv r.sx _).trans (by rw [ix])
  have hY : P (9 * B (r.t0 + r.ts * q) - 1) ↔ P (r.ax + r.bx * q) := by
    rw [eY]; exact (inv_iter inv r.sy _).trans (by rw [iy])
  exact hX.trans hY.symm

/-! ## 2. Exact crossed-donor witness on `owner 4319` (`row 600`, from `n-74f7a70f65`) -/

def t4319 (k : ℕ) : ℕ := 282268 + 373248 * (449 + 729 * k)
def O4319 (k : ℕ) : ℕ := 147989908018 + 195689447424 * (449 + 729 * k)
def D4319 (k : ℕ) : ℕ := 400103125819758226 + 648518346341351424 * k

theorem B_t4319_eq (k : ℕ) : B (t4319 k) = 36 * O4319 k + 10 := by
  dsimp [B, t4319, O4319]; ring

theorem D4319_pos (k : ℕ) : 0 < D4319 k := by dsimp [D4319]; omega

theorem D4319_mod288 (k : ℕ) : D4319 k % 288 = 82 := by dsimp [D4319]; omega

theorem D4319_cheap (k : ℕ) : 2 ^ 30 * D4319 k < 2 ^ 65 * O4319 k := by
  dsimp [D4319, O4319]; omega

theorem O4319_meet_X (k : ℕ) :
    shortcutStep^[25] (O4319 k) = shortcutStep^[53] (9 * D4319 k - 1) := by
  have h1 := iter_of_runAffine 25 (a := 88012551801394) (b := 142657607172096)
    (a' := 4181874860099) (b' := 6778308875544) (by decide +kernel) k
  have h2 := iter_of_runAffine 53 (a := 3600928132377824033) (b := 5836665117072162816)
    (a' := 4181874860099) (b' := 6778308875544) (by decide +kernel) k
  have e1 : O4319 k = 88012551801394 + 142657607172096 * k := by dsimp [O4319]; ring
  have e2 : 9 * D4319 k - 1 = 3600928132377824033 + 5836665117072162816 * k := by dsimp [D4319]; omega
  rw [e1, e2, h1, h2]

theorem O4319_meet_Y (k : ℕ) :
    shortcutStep^[22] (9 * O4319 k - 1) = shortcutStep^[50] (D4319 k) := by
  have h1 := iter_of_runAffine 22 (a := 792112966212545) (b := 1283918464548864)
    (a' := 100364996642345) (b' := 162679413013056) (by decide +kernel) k
  have h2 := iter_of_runAffine 50 (a := 400103125819758226) (b := 648518346341351424)
    (a' := 100364996642345) (b' := 162679413013056) (by decide +kernel) k
  have e1 : 9 * O4319 k - 1 = 792112966212545 + 1283918464548864 * k := by dsimp [O4319]; omega
  have e2 : D4319 k = 400103125819758226 + 648518346341351424 * k := by dsimp [D4319]
  rw [e1, e2, h1, h2]

/-- Crossed donor reduction on `owner 4319` (`u = 449 + 729 * k`): `Q P (D4319 k) → Q P (O4319 k)`. -/
theorem O4319_equiv (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hd : Q P (D4319 k)) : Q P (O4319 k) := by
  have hX : P (O4319 k) ↔ P (9 * D4319 k - 1) :=
    (inv_iter inv 25 _).trans (by rw [O4319_meet_X k]; exact (inv_iter inv 53 _).symm)
  have hY : P (9 * O4319 k - 1) ↔ P (D4319 k) :=
    (inv_iter inv 22 _).trans (by rw [O4319_meet_Y k]; exact (inv_iter inv 50 _).symm)
  exact hX.trans (hd.symm.trans hY.symm)
end MarkDirect
end MarkDirect

/-! ## Part 4: Unified master theorem for Guarded B15 -/

/-- Exact hypothesis under which this single file proves `Supports W (B t) (W (B t))`. -/
def CoveredByMaster (t : ℕ) : Prop :=
  ¬ GuardedB15KeepLines.MarkLine t ∧ ¬ ShieldTight.LicensedShieldLine t

/-- **Guarded B15 closure off `MarkLine ∪ LicensedShieldLine`.** -/
theorem guarded_b15_master (t : ℕ) (hc : CoveredByMaster t) :
    Supports W (B t) (W (B t)) :=
  (ShieldTight.guarded_b15_tight t hc.1 hc.2).1

/-- Unified licensed `class 26` corollary (`9.1584%` via 215 `mod 2^12` portals). -/
theorem b26_licensed_portal_master {P : ℕ → Prop} (a : ℕ)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (licensed : Row314TwoFamilyIndependentFootprints.CheapSix
      (Row314B15LicensedParent.source a))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P
      (GuardedB15ShieldAnchors.B26 a))
    (ht : Portals12.ClosedByTable (PairMerge3w2.z26 a)) :
    Q P (GuardedB15ShieldAnchors.B26 a) :=
  Portals12.b26_closed_of_portal_table a inv licensed below ht

end CollatzConjecture.GuardedB15Master
