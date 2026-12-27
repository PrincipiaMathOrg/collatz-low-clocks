import Collatz.Community.Ledger.Row314Floor127WindowMerge
import Collatz.Community.Ledger.Row314Floor127PairRenewal
import Collatz.Community.Ledger.Row314DriftZeroSiblings

/-!
# Explicit-clock narrowing of `OpenRisk` and rank-free `RenewalCut` on `Row314ShieldFloor`

Builds on `Row314Floor127WindowMerge` (replaying `@kelvinleung`'s `Floor127ClockMerge`),
`Row314Floor127PairRenewal` (`think-36162ed6c0b2`), `Row314ShieldFloorCuts`, and
`Row314DriftZeroSiblings` without re-proving anything from them.

### What is established (0 sorry, standard axioms, explicit clocks)
1. **Explicit-clock `Meets` composition (`chain`, `through`, `meets_symm`, `meets_trans`, `self_pay`)**:
   Every meeting composition carries its exact clock arithmetic.
2. **Constructive shrinking of `OpenRisk` (`GoodPaid`, `ResidualRisk`)**:
   Using the explicit finite-state renewal class `Row314Floor127PairRenewal.Good` (`GoodIndex t`,
   self-meeting at explicit clock `11 + k`), every `OpenRisk` receipt whose 127-helper lies in
   `GoodIndex` is discharged price-free at every rank (`good_reroute`, `good_pay`), shrinking
   `OpenRisk` to `ResidualRisk` (`Foot (buyer t) ∧ ¬Retained t ∧ (∀ n, ¬Window t n) ∧ ¬GoodIndex t`)
   with zero double-counting against `Window` / `Row314Floor127FiveFootGates` and **without**
   an unbounded-clock `¬Meets` restatement (`open_split_good`, `single_carry_good`,
   `single_pay_good`, `paid_split_good`).
3. **Helper relay (`relay`) and exact remaining transfer (`openRisk_meets_iff`, `openRisk_transfer`)**:
   If a remaining 127-helper itself has a cheaper helper `d` meeting it in both arms at `joint L`,
   `Single (V L) h` holds directly; otherwise `Q P (parent h) ↔ Q P (caller t)` and
   `Meets (parent h) (9*parent h - 1) ↔ Meets (caller t) (9*caller t - 1)` with explicit clocks.
4. **Direct `Row314ShieldFloor` & `Suite` cuts (`RenewalCut`)**:
   Attaches all rank-free 127-image `Window` / `GoodIndex` companion-five callers
   (`h = 127 + 288*t`, `h % 8 = 7`), `Good 2 (parent h)` callers, `WindowPaid`, and `GoodPaid`
   directly to `Row314ShieldFloor.open_steps_iff_remaining'` (`open_steps_iff_remaining'_renewal`),
   `Row314ShieldFloorCuts.open_steps_iff_suite` (`open_steps_iff_suite_renewal`), and jointly with
   `Row314DriftZeroSiblings.FusedMinimal` (`open_steps_iff_suite_joint`).
-/

namespace CollatzConjecture.Row314Floor127OpenRisk
open Function
open ThreeLowPairRank (Q)
open Row314TariffBottom (Goal Sparse)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314Floor127PromotionAudit (caller buyer Retained caller_chart)
open Row314Floor127WindowMerge (Window W V Single WindowPaid OpenRisk)
open Row314Floor127PairRenewal (Good)
open Row314CommonRank (Paid parent)
open Row314SmallerTransfers (Meets)

/-! ## Explicit-clock `Meets` composition -/

/-- Explicit-clock transitivity of forward orbit meeting. -/
theorem chain {x y z i j a b : ℕ}
    (h1 : shortcutStep^[i] x = shortcutStep^[j] y)
    (h2 : shortcutStep^[a] y = shortcutStep^[b] z) :
    shortcutStep^[i + (max j a - j)] x = shortcutStep^[b + (max j a - a)] z := by
  have hj : j ≤ max j a := le_max_left j a
  have ha : a ≤ max j a := le_max_right j a
  have e1 : shortcutStep^[i + (max j a - j)] x = shortcutStep^[max j a] y := by
    rw [Nat.add_comm, iterate_add_apply, h1, ← iterate_add_apply, Nat.sub_add_cancel hj]
  have e2 : shortcutStep^[b + (max j a - a)] z = shortcutStep^[max j a] y := by
    rw [Nat.add_comm, iterate_add_apply, ← h2, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact e1.trans e2.symm

/-- Explicit-clock routing through an intermediate pair meeting `D ↔ D'`. -/
theorem through {B D D' E i j a b k l : ℕ}
    (hlo : shortcutStep^[i] B = shortcutStep^[j] D)
    (hmid : shortcutStep^[a] D = shortcutStep^[b] D')
    (hhi : shortcutStep^[k] E = shortcutStep^[l] D') :
    let M := max j a
    let N := max (b + (M - a)) l
    shortcutStep^[i + (M - j) + (N - (b + (M - a)))] B = shortcutStep^[k + (N - l)] E :=
  chain (chain hlo hmid) hhi.symm

theorem meets_symm {x y : ℕ} (h : Meets x y) : Meets y x := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem meets_trans {x y z : ℕ} (h1 : Meets x y) (h2 : Meets y z) : Meets x z := by
  obtain ⟨i, j, e1⟩ := h1
  obtain ⟨a, b, e2⟩ := h2
  exact ⟨_, _, chain e1 e2⟩

/-- Self-meeting arms pay `Q P x` for every shortcut-invariant `P`, price-free. -/
theorem self_pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {x : ℕ}
    (h : Meets x (9 * x - 1)) : Q P x := by
  obtain ⟨i, j, e⟩ := h
  exact Row314Floor127PairRenewal.label_of_meet inv e

/-! ## Explicit-clock self-meetings on `Window` and `PairRenewal.Good` -/

/-- A 127-image index `t` whose two arms enter the `Row314Floor127PairRenewal.Good` renewal system. -/
def GoodIndex (t : ℕ) : Prop :=
  (∃ s, t = 1 + 2 * s ∧ Good 0 (14192 + 19683 * s)) ∨
  (∃ s, t = 2 * s ∧ Good 1 (1450 + 6561 * s))

theorem caller_eq_pairC (t : ℕ) : caller t = Row314Floor127PairRenewal.C t := by
  dsimp only [Row314Floor127PairRenewal.C]
  exact caller_chart t

theorem parent_127_eq (t : ℕ) : parent (127 + 288 * t) = caller t := by
  rw [caller_chart t]
  dsimp only [parent]
  omega

/-- Every four-adic window 127-helper meets itself at explicit clock `20 + 2*n`. -/
theorem window_self {t n : ℕ} (w : Window t n) :
    shortcutStep^[20 + 2 * n] (caller t) = shortcutStep^[20 + 2 * n] (9 * caller t - 1) := by
  rw [Row314Floor127WindowMerge.caller_eq t]
  exact Row314Floor127WindowMerge.merge w

/-- Every `PairRenewal.Good` 127-helper meets itself at explicit clock `11 + k`. -/
theorem good_self {t : ℕ} (g : GoodIndex t) :
    ∃ k, shortcutStep^[11 + k] (caller t) = shortcutStep^[11 + k] (9 * caller t - 1) := by
  rcases g with ⟨s, rfl, hg⟩ | ⟨s, rfl, hg⟩
  · obtain ⟨e1, e2⟩ := Row314Floor127PairRenewal.enter_odd s
    obtain ⟨k, hk⟩ := Row314Floor127PairRenewal.good_meet hg
    refine ⟨k, ?_⟩
    rw [caller_eq_pairC, Nat.add_comm 11 k, iterate_add_apply, iterate_add_apply, e1, e2]
    exact hk
  · obtain ⟨e1, e2⟩ := Row314Floor127PairRenewal.enter_even s
    obtain ⟨k, hk⟩ := Row314Floor127PairRenewal.good_meet hg
    refine ⟨k, ?_⟩
    rw [caller_eq_pairC, Nat.add_comm 11 k, iterate_add_apply, iterate_add_apply, e1, e2]
    exact hk

theorem good_meets {t : ℕ} (g : GoodIndex t) : Meets (caller t) (9 * caller t - 1) := by
  obtain ⟨k, hk⟩ := good_self g
  exact ⟨11 + k, 11 + k, hk⟩

/-- Every form-2 renewal caller `Good 2 b` meets itself at explicit clock `k`. -/
theorem good2_self {b : ℕ} (g : Good 2 b) :
    ∃ k, shortcutStep^[k] b = shortcutStep^[k] (9 * b - 1) := by
  obtain ⟨k, hk⟩ := Row314Floor127PairRenewal.good_meet g
  have hKc : Row314Floor127PairRenewal.K 2 * b - Row314Floor127PairRenewal.c 2 = 9 * b - 1 := rfl
  rw [hKc] at hk
  exact ⟨k, hk⟩

/-- Explicit-clock rerouting through a `PairRenewal.Good` 127-helper. -/
theorem good_reroute {B t i j k l : ℕ} (g : GoodIndex t)
    (lo : shortcutStep^[i] B = shortcutStep^[j] (caller t))
    (hi : shortcutStep^[k] (9 * B - 1) = shortcutStep^[l] (9 * caller t - 1)) :
    ∃ a, let M := max (11 + a) (max j l)
      shortcutStep^[i + (M - j)] B = shortcutStep^[k + (M - l)] (9 * B - 1) := by
  obtain ⟨a, ha⟩ := good_self g
  refine ⟨a, ?_⟩
  let M := max (11 + a) (max j l)
  have h1 : 11 + a ≤ M := le_max_left _ _
  have hj : j ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hl : l ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have e_lo : shortcutStep^[i + (M - j)] B = shortcutStep^[M] (caller t) := by
    rw [Nat.add_comm, iterate_add_apply, lo, ← iterate_add_apply, Nat.sub_add_cancel hj]
  have e_mid : shortcutStep^[M] (caller t) = shortcutStep^[M] (9 * caller t - 1) := by
    rw [← Nat.sub_add_cancel h1, iterate_add_apply, ha, ← iterate_add_apply]
  have e_hi : shortcutStep^[k + (M - l)] (9 * B - 1) = shortcutStep^[M] (9 * caller t - 1) := by
    rw [Nat.add_comm, iterate_add_apply, hi, ← iterate_add_apply, Nat.sub_add_cancel hl]
  exact e_lo.trans (e_mid.trans e_hi.symm)

/-! ## Constructive shrinking of `OpenRisk` (zero restatement) -/

/-- Receipts routed through a `PairRenewal.Good` 127-helper: price-free at every rank. -/
def GoodPaid (h : ℕ) : Prop :=
  ∃ t, GoodIndex t ∧ Meets (parent h) (caller t) ∧ Meets (9 * parent h - 1) (9 * caller t - 1)

/-- What remains of `OpenRisk` after removing all `PairRenewal.Good` 127-helpers (explicit
finite-state renewal class, disjoint from every `Window`). -/
def ResidualRisk (h : ℕ) : Prop :=
  ∃ t, Row314FootRank.Foot (buyer t) ∧ ¬Retained t ∧ (∀ n, ¬Window t n) ∧ ¬GoodIndex t ∧
    Meets (parent h) (caller t) ∧ Meets (9 * parent h - 1) (9 * caller t - 1)

theorem open_split_good {h : ℕ} (r : OpenRisk h) : GoodPaid h ∨ ResidualRisk h := by
  obtain ⟨t, foot, nr, nwin, lo, hi⟩ := r
  by_cases g : GoodIndex t
  · exact Or.inl ⟨t, g, lo, hi⟩
  · exact Or.inr ⟨t, foot, nr, nwin, g, lo, hi⟩

theorem good_pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {h : ℕ}
    (gp : GoodPaid h) : Q P (parent h) := by
  obtain ⟨t, g, ⟨i, j, lo⟩, ⟨k, l, hi⟩⟩ := gp
  obtain ⟨a, ha⟩ := good_reroute g lo hi
  exact self_pay inv ⟨_, _, ha⟩

/-- Upgraded single-helper transfer split from Middle (`W L`) to ShieldFloor (`V L`). -/
theorem single_carry_good {L h : ℕ} (old : Single (W L) h) :
    Single (V L) h ∨ WindowPaid h ∨ GoodPaid h ∨ ResidualRisk h := by
  rcases Row314Floor127WindowMerge.single_carry old with s | w | r
  · exact Or.inl s
  · exact Or.inr (Or.inl w)
  · rcases open_split_good r with g | res
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr res))

/-- Payment at `joint L` of every old single-helper receipt outside `ResidualRisk`. -/
theorem single_pay_good {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {L h : ℕ}
    (old : Single (W L) h) (closed : ¬ResidualRisk h)
    (below : TriplingAgreementBelowWith (V L) P (parent h)) : Q P (parent h) := by
  rcases single_carry_good old with s | w | g | res
  · exact Row314CommonRank.pay inv (Row314Floor127WindowMerge.single_paid s) below
  · exact Row314Floor127WindowMerge.window_pay inv w
  · exact good_pay inv g
  · exact (closed res).elim

/-- Upgraded split of an arbitrary old `Paid (W L) h` receipt with `OpenRisk` narrowed to
`GoodPaid h ∨ ResidualRisk h`. -/
theorem paid_split_good {L h : ℕ} (old : Paid (W L) h) :
    Paid (V L) h ∨ WindowPaid h ∨ GoodPaid h ∨ ResidualRisk h ∨
      Row314SeedContraction.Contracted (W L) h ∨
      (Row314SmallerPaths.Covered h ∧
        ∀ c, ThreeRow224Price.Live c → c % 288 = 82 → c < parent h → W L c < W L (parent h)) := by
  rcases Row314Floor127WindowMerge.paid_split old with p | w | r | c | path
  · exact Or.inl p
  · exact Or.inr (Or.inl w)
  · rcases open_split_good r with g | res
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inr (Or.inr (Or.inr (Or.inl res)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl c))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr path))))

/-! ## Helper relay and exact transfer characterization on remaining witnesses -/

/-- Relay lemma: if a 127-helper `caller t` itself meets a helper `d` in both arms with
`V L d < V L (parent h)`, then the original caller `h` has a direct `Single (V L) h` receipt. -/
theorem relay {L h t d : ℕ}
    (lo : Meets (parent h) (caller t)) (hi : Meets (9 * parent h - 1) (9 * caller t - 1))
    (dp : 0 < d) (dr : d % 9 = 1) (lt : V L d < V L (parent h))
    (dlo : Meets (caller t) d) (dhi : Meets (9 * caller t - 1) (9 * d - 1)) :
    Single (V L) h :=
  ⟨d, dp, dr, lt, meets_trans lo dlo, meets_trans hi dhi⟩

/-- Exact explicit-clock self-meeting equivalence across any paired contact to `caller t`. -/
theorem openRisk_meets_iff {h t : ℕ}
    (lo : Meets (parent h) (caller t)) (hi : Meets (9 * parent h - 1) (9 * caller t - 1)) :
    Meets (parent h) (9 * parent h - 1) ↔ Meets (caller t) (9 * caller t - 1) := by
  constructor
  · intro hm
    exact meets_trans (meets_symm lo) (meets_trans hm hi)
  · intro hm
    exact meets_trans lo (meets_trans hm (meets_symm hi))

/-- Exact label-agreement transfer across any paired contact to `caller t`. -/
theorem openRisk_transfer {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) {h t : ℕ}
    (lo : Meets (parent h) (caller t)) (hi : Meets (9 * parent h - 1) (9 * caller t - 1)) :
    Q P (parent h) ↔ Q P (caller t) := by
  obtain ⟨i, j, elo⟩ := lo
  obtain ⟨k, l, ehi⟩ := hi
  have h1 : P (parent h) ↔ P (caller t) := Row314Floor127PairRenewal.label_of_meet inv elo
  have h2 : P (9 * parent h - 1) ↔ P (9 * caller t - 1) :=
    Row314Floor127PairRenewal.label_of_meet inv ehi
  show (P (parent h) ↔ P (9 * parent h - 1)) ↔ (P (caller t) ↔ P (9 * caller t - 1))
  exact ⟨fun hp => h1.symm.trans (hp.trans h2), fun hc => h1.trans (hc.trans h2.symm)⟩

/-! ## Rank-free attachment of `RenewalCut` to `Row314ShieldFloor` and `Suite` -/

/-- Rank-free cuts from 127-image `Window` and `PairRenewal.Good` (direct companion-five callers
`h = 127 + 288*t`, form-2 callers `Good 2 (parent h)`, and paired-contact callers `WindowPaid`
and `GoodPaid`). -/
def RenewalCut (h : ℕ) : Prop :=
  (∃ t, h = 127 + 288 * t ∧ ((∃ n, Window t n) ∨ GoodIndex t)) ∨
  Good 2 (parent h) ∨
  WindowPaid h ∨
  GoodPaid h

theorem renewalCut_goal {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {Wt : ℕ → ℕ} {h : ℕ} (hit : RenewalCut h) : Goal Wt P h := by
  intro _
  rcases hit with ⟨t, rfl, ⟨n, w⟩ | g⟩ | g2 | wp | gp
  · change Q P (parent (127 + 288 * t))
    rw [parent_127_eq t]
    exact self_pay inv ⟨20 + 2 * n, 20 + 2 * n, window_self w⟩
  · change Q P (parent (127 + 288 * t))
    rw [parent_127_eq t]
    exact self_pay inv (good_meets g)
  · exact Row314Floor127PairRenewal.label_q inv g2
  · exact Row314Floor127WindowMerge.window_pay inv wp
  · exact good_pay inv gp

/-- Rank-agnostic cutting lemma: any `Row314TariffBottom.Sparse` obligation may drop `RenewalCut`. -/
theorem sparse_iff_renewalCut {Wt : ℕ → ℕ} {F K Extra P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a)) :
    Sparse Wt F K Extra P ↔ Sparse Wt F K (fun h => Extra h ∨ RenewalCut h) P := by
  constructor
  · intro sp h t s x p ne
    exact sp h t s x p (fun hE => ne (Or.inl hE))
  · intro sp h t s x p ne
    by_cases hit : RenewalCut h
    · exact renewalCut_goal inv hit
    · exact sp h t s x p (fun hER => hER.elim ne hit)

private theorem reaches_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- Narrowing `Row314ShieldFloor.open_steps_iff_remaining'` by `RenewalCut` (including direct
companion-five `127 + 288*t` callers in `Window` or `PairRenewal.Good`). -/
theorem open_steps_iff_remaining'_renewal {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.weight' Row314MiddleFootprints.Allowed L)
        Shield Row314ShieldFloor.Kept' (fun h => Checked h ∨ RenewalCut h) ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (sparse_iff_renewalCut reaches_inv)

/-- Narrowing `Row314ShieldFloor.collatz_iff_remaining'` by `RenewalCut`. -/
theorem collatz_iff_remaining'_renewal {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔
      Sparse (Row314ShieldFloor.joint L)
        Shield Row314ShieldFloor.Kept' (fun h => Checked h ∨ RenewalCut h) ReachesOne :=
  (Row314ShieldFloor.collatz_iff_remaining' big).trans (sparse_iff_renewalCut reaches_inv)

/-- Narrowing `Row314ShieldFloorCuts.open_steps_iff_suite` by `RenewalCut`. -/
theorem open_steps_iff_suite_renewal {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L)
        Shield Row314ShieldFloor.Kept'
        (fun h => Row314ShieldFloorCuts.Suite L h ∨ RenewalCut h) ReachesOne :=
  (Row314ShieldFloorCuts.open_steps_iff_suite big).trans (sparse_iff_renewalCut reaches_inv)

/-- Unified `Row314ShieldFloor` theorem combining `Suite`, all 11 minimal drift-zero fusion
families (`Row314DriftZeroSiblings.FusedMinimal`, height-1 `h ≡ 10 mod 16`), and `RenewalCut`
(companion-five 127-image `Window` + `PairRenewal.Good` + `Good 2` + `WindowPaid` + `GoodPaid`). -/
theorem open_steps_iff_suite_joint {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (Row314ShieldFloor.joint L)
        Shield Row314ShieldFloor.Kept'
        (fun h => (Row314ShieldFloorCuts.Suite L h ∨ Row314DriftZeroSiblings.FusedMinimal h) ∨
          RenewalCut h) ReachesOne :=
  (Row314DriftZeroSiblings.open_steps_iff_suite_cut big).trans (sparse_iff_renewalCut reaches_inv)

#print axioms chain
#print axioms through
#print axioms good_self
#print axioms good_reroute
#print axioms open_split_good
#print axioms single_carry_good
#print axioms single_pay_good
#print axioms paid_split_good
#print axioms relay
#print axioms openRisk_meets_iff
#print axioms openRisk_transfer
#print axioms open_steps_iff_remaining'_renewal
#print axioms collatz_iff_remaining'_renewal
#print axioms open_steps_iff_suite_renewal
#print axioms open_steps_iff_suite_joint

end CollatzConjecture.Row314Floor127OpenRisk
