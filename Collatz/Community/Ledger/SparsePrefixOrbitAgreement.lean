import Collatz.Community.Ledger.OriginalFinitePathCompleteness
import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.StepFailsAtComponentMin
import Collatz.Community.Ledger.TriplingUnpaidSparseResidual

/-! Ordinary orbit meetings and the original one-family callback on finite prefixes. -/

namespace CollatzConjecture.SparsePrefixOrbitAgreement

open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (joined_step)
open TriplingUnpaidSparseResidual (Meet meet_sound meet_of_convergence)
open OriginalFinitePathCompleteness (Connected Path)

abbrev Callback (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith V P B → Q P B

def Prefix (test : ℕ → Prop) (N : ℕ) : Prop :=
  ∀ B, 0 < B → TriplingMersenneSupport.S B → B < N → test B

/-- Below a numerical cutoff, sparse ranks are the parents themselves.
    All other admissible gates follow by the existing outside-parent theorem. -/
theorem agreement_below_cutoff {N : ℕ} (prior : Prefix Callback N)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {c : ℕ} (pc : 0 < c) (admitted : c % 9 = 1) (cheap : V c < N) : Q P c := by
  have atRank (k : ℕ) : ∀ d, V d = k → k < N → 0 < d → d % 9 = 1 → Q P d := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hd hk pd _
      have below : TriplingAgreementBelowWith V P d := by
        intro e pe ae fee
        have lower : V e < k := hd ▸ fee
        exact ih (V e) lower e rfl (Nat.lt_trans lower hk) pe ae
      by_cases hit : TriplingMersenneSupport.S d
      · have price : V d = d := rank_at_sparse hit
        exact prior d pd hit (by omega) P hp below
      · have miss : sparse Nat.size TriplingMersenneSupport.paperRequests d = false := by
          change ¬ sparse Nat.size TriplingMersenneSupport.paperRequests d = true at hit
          cases e : sparse Nat.size TriplingMersenneSupport.paperRequests d <;> simp_all
        exact outside OneFamilyPaperSourceRule.sourceRule_paperRequests
          OneFamilyPaperRequestBounds.paper_ray_bounds hp pd miss below
  exact atRank (V c) c rfl cheap pc admitted

theorem literal_below_of_prefix {B : ℕ} (sB : TriplingMersenneSupport.S B)
    (prior : Prefix Callback B) {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    TriplingAgreementBelowWith V P B := by
  intro c pc ac fee
  apply agreement_below_cutoff prior hp pc ac
  have rankB : V B = B := rank_at_sparse sB
  rwa [rankB] at fee

theorem prefix_iff_meet (N : ℕ) : Prefix Callback N ↔ Prefix Meet N := by
  constructor
  · intro pre B pB sB hB
    have rB : V B = B := rank_at_sparse sB
    have comparison := agreement_below_cutoff pre (joined_step B) pB (S_mod_nine sB)
      (show V B < N by rwa [rB])
    exact comparison.mp ⟨0, 0, rfl⟩
  · intro meetings B pB sB hB P hp _
    exact meet_sound hp (meetings B pB sB hB)

/-- At the next sparse parent any original-wallet proof can be replaced by
    independent ordinary forward clocks, once the strictly earlier prefix holds. -/
theorem callback_iff_meet_of_prefix {B : ℕ}
    (sB : TriplingMersenneSupport.S B) (prior : Prefix Callback B) :
    Callback B ↔ Meet B := by
  constructor
  · intro cb
    exact (cb _ (joined_step B) (literal_below_of_prefix sB prior (joined_step B))).mp
      ⟨0, 0, rfl⟩
  · intro meeting P hp _
    exact meet_sound hp meeting

def FirstFailure (test : ℕ → Prop) (B : ℕ) : Prop :=
  0 < B ∧ TriplingMersenneSupport.S B ∧ Prefix test B ∧ ¬ test B

theorem first_failure_iff (B : ℕ) : FirstFailure Callback B ↔ FirstFailure Meet B := by
  constructor
  · rintro ⟨pb, sb, pre, bad⟩
    exact ⟨pb, sb, (prefix_iff_meet B).mp pre,
      fun m => bad ((callback_iff_meet_of_prefix sb pre).mpr m)⟩
  · rintro ⟨pb, sb, meetings, bad⟩
    have pre := (prefix_iff_meet B).mpr meetings
    exact ⟨pb, sb, pre, fun h => bad ((callback_iff_meet_of_prefix sb pre).mp h)⟩

private theorem forward_connected (B x i : ℕ) (pos : 0 < x) :
    Connected B x (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => exact ⟨x, .refl x pos le_rfl⟩
  | succ i ih =>
    have first : Connected B x (shortcutStep x) :=
      ⟨max x (shortcutStep x), .ordinary x pos (Nat.le_max_left ..) (Nat.le_max_right ..)⟩
    rw [Function.iterate_succ_apply]
    have ps : 0 < shortcutStep x := by
      rw [shortcutStep]
      split
      · rename_i even
        have := Nat.even_iff.mp even
        omega
      · omega
    exact first.trans (ih (shortcutStep x) ps)

/-- The equality of components applies to all positive vertices, including
    vertices above the price cutoff and paths of arbitrary finite height. -/
theorem connected_iff_joined {B x y : ℕ} (sB : TriplingMersenneSupport.S B)
    (prior : Prefix Callback B) (px : 0 < x) (py : 0 < y) :
    Connected B x y ↔ OneFamilyComponentMinimum.Joined x y := by
  constructor
  · rintro ⟨_, path⟩
    exact (path.label sB (joined_step x) (literal_below_of_prefix sB prior (joined_step x))).mp
      ⟨0, 0, rfl⟩
  · rintro ⟨i, j, meeting⟩
    have a := forward_connected B x i px
    have b := forward_connected B y j py
    rw [meeting] at a
    exact a.trans b.symm

theorem wallet_converges {B : ℕ} (sB : TriplingMersenneSupport.S B)
    (prior : Prefix Callback B) {n : ℕ} (pn : 0 < n) (price : 196609*n ≤ B) :
    ReachesOne n := by
  have rB : V B = B := rank_at_sparse sB
  have labels := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds reachesOne_shortcut_invariant
    (literal_below_of_prefix sB prior reachesOne_shortcut_invariant) pn
    (show 196609*n ≤ V B by rwa [rB])
  exact labels.mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The first missed pair localizes the least positive nonconvergent start.
    The upper arm is reached in two steps from 4B-1. -/
theorem least_counterexample_window {B : ℕ} (first : FirstFailure Meet B) :
    ∃ n, 0 < n ∧ ¬ReachesOne n ∧ (∀ m, 0 < m → m < n → ReachesOne m) ∧
      B < 196609*n ∧ n ≤ 4*B-1 := by
  classical
  obtain ⟨pB, sB, meetings, failure⟩ := first
  have pre := (prefix_iff_meet B).mpr meetings
  have boundary : ∃ m, (0 < m ∧ ¬ReachesOne m) ∧ m ≤ 4*B-1 := by
    by_cases low : ReachesOne B
    · refine ⟨4*B-1, ⟨by omega, ?_⟩, le_rfl⟩
      intro small
      have hi := (OneFamilyChainEndToEnd.label_iterate reachesOne_shortcut_invariant
        2 (4*B-1)).mp small
      rw [StepFailsAtComponentMin.two_steps B pB] at hi
      exact failure (meet_of_convergence low hi)
    · exact ⟨B, ⟨pB, low⟩, by omega⟩
  obtain ⟨m, badm, cap⟩ := boundary
  have existsBad : ∃ k, 0 < k ∧ ¬ ReachesOne k := ⟨m, badm⟩
  let n := Nat.find existsBad
  have badn : 0 < n ∧ ¬ ReachesOne n := Nat.find_spec existsBad
  refine ⟨n, badn.1, badn.2, ?_, ?_, (Nat.find_min' existsBad badm).trans cap⟩
  · intro k pk hk
    by_contra no
    exact (Nat.find_min existsBad hk) ⟨pk, no⟩
  · by_contra! affordable
    exact badn.2 (wallet_converges sB pre badn.1 affordable)

/-- The least counterexample in the window has a live row of the paper
    certificate. Its failed comparison lies at or above the first split B. -/
theorem first_failure_request {B : ℕ} (first : FirstFailure Meet B) :
    ∃ n, 0 < n ∧ ¬ReachesOne n ∧ (∀ m, 0 < m → m < n → ReachesOne m) ∧
      n ≤ 4*B-1 ∧ ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t,
        source r t = n ∧ TriplingMersenneSupport.S (parent r t) ∧
        B ≤ parent r t ∧ parent r t < 196609*n ∧
        ¬Q (OneFamilyComponentMinimum.Joined n) (parent r t) := by
  obtain ⟨n, pn, bad, least, _, cap⟩ := least_counterexample_window first
  have hn : 1 < n := by
    have one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩
    have ne : n ≠ 1 := fun h => bad (h ▸ one)
    omega
  have minimal : OneFamilyComponentMinimum.ComponentMin n := by
    intro y py join
    by_contra! lt
    exact bad ((OneFamilyComponentMinimum.joined_label reachesOne_shortcut_invariant join).mpr
      (least y py lt))
  obtain ⟨r, mem, t, src, separated⟩ :=
    OneFamilyComponentMinimum.request_fails_at_min
      OneFamilyPaperSourceRule.sourceRule_paperRequests hn minimal
  obtain ⟨stride, row⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨positive, profile, cost⟩ := row t
  have survives : drops n (Nat.size n) n = false := by
    cases e : drops n (Nat.size n) n with
    | false => rfl
    | true =>
      obtain ⟨y, py, lt, label⟩ := drops_sound reachesOne_shortcut_invariant n _ _ e
      exact False.elim (bad (label.mpr (least y py lt)))
  have live : TriplingMersenneSupport.S (parent r t) :=
    sparse_of_request mem stride profile (by simpa only [src] using survives)
  have lower : B ≤ parent r t := by
    by_contra! lt
    exact separated (meet_sound (joined_step n) (first.2.2.1 _ positive live lt))
  exact ⟨n, pn, bad, least, cap, r, mem, t, src, live, lower, by rwa [src] at cost, separated⟩

/-- A batch of original-wallet certificates on a finite prefix admits an
    ordinary replay with a single bound on both clocks throughout the batch. -/
def MeetsBy (T B : ℕ) : Prop :=
  ∃ i ≤ T, ∃ j ≤ T, shortcutStep^[i] B = shortcutStep^[j] (9*B-1)

private theorem common_clock (N : ℕ) : Prefix Meet N → ∃ T, Prefix (MeetsBy T) N := by
  induction N with
  | zero => exact fun _ => ⟨0, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    intro meetings
    obtain ⟨T, old⟩ := ih (fun B pb sb lt => meetings B pb sb (by omega))
    by_cases present : 0 < N ∧ TriplingMersenneSupport.S N
    · obtain ⟨i, j, eq⟩ := meetings N present.1 present.2 (by omega)
      refine ⟨max T (max i j), ?_⟩
      intro B pb sb lt
      by_cases last : B = N
      · subst B
        exact ⟨i, Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_right ..),
          j, Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right ..), eq⟩
      · obtain ⟨a, ha, b, hb, e⟩ := old B pb sb (by omega)
        exact ⟨a, Nat.le_trans ha (Nat.le_max_left ..), b, Nat.le_trans hb (Nat.le_max_left ..), e⟩
    · refine ⟨T, ?_⟩
      intro B pb sb lt
      have ne : B ≠ N := fun h => present (h ▸ And.intro pb sb)
      exact old B pb sb (by omega)

theorem checked_prefix_iff_common_clock (N : ℕ) :
    Prefix (fun B => ∃ p : OriginalFinitePathCompleteness.Certificate,
      p.valid B = true ∧ p.ends = (B, 9*B-1)) N ↔ ∃ T, Prefix (MeetsBy T) N := by
  constructor
  · intro checked
    apply common_clock N
    apply (prefix_iff_meet N).mp
    intro B pb sb lt
    exact (OriginalFinitePathCompleteness.callback_iff_checked_certificate pb sb).mpr
      (checked B pb sb lt)
  · rintro ⟨T, meetings⟩ B pb sb lt
    apply (OriginalFinitePathCompleteness.callback_iff_checked_certificate pb sb).mp
    obtain ⟨i, _, j, _, e⟩ := meetings B pb sb lt
    exact fun _ hp _ => meet_sound hp ⟨i, j, e⟩

#print axioms prefix_iff_meet
#print axioms first_failure_iff
#print axioms connected_iff_joined
#print axioms least_counterexample_window
#print axioms first_failure_request
#print axioms checked_prefix_iff_common_clock

end CollatzConjecture.SparsePrefixOrbitAgreement
