import Mathlib
import Collatz.Community.Ledger.TriplingForwardBandResidual
import Collatz.Community.Ledger.TriplingSparseRowZero

/-!
# Bounded orbit-component residual at the original one-family rank

A path may alternate ordinary shortcut edges, earlier actual sparse
comparisons, and the original wallet edges. The finite ambient band only
restricts vertices. It does not change the rank or the price of an edge.
-/

namespace CollatzConjecture.TriplingOrbitComponentResidual

open Function

abbrev value {M : ℕ} (x : Fin M) : ℕ := x.val + 1

def vertex {M : ℕ} (n : ℕ) (pos : 0 < n) (cap : n ≤ M) : Fin M :=
  ⟨n - 1, by omega⟩

@[simp] theorem value_vertex {M n : ℕ} (pos : 0 < n) (cap : n ≤ M) :
    value (vertex n pos cap) = n := by
  unfold vertex
  change n - 1 + 1 = n
  omega

theorem value_pos {M : ℕ} (x : Fin M) : 0 < value x := Nat.succ_pos _

theorem value_le {M : ℕ} (x : Fin M) : value x ≤ M := x.isLt

theorem value_injective {M : ℕ} : Function.Injective (@value M) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel h)

abbrev upper (x : ℕ) : ℕ := 9 * x - 1

/-- Forget orientation and loops. A loop can always be replaced by the
empty walk in reachability arguments. -/
def graphOf {α : Type} (E : α → α → Prop) : SimpleGraph α where
  Adj x y := x ≠ y ∧ (E x y ∨ E y x)
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl

instance {α : Type} (E : α → α → Prop) [DecidableEq α] [DecidableRel E] :
    DecidableRel (graphOf E).Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (E x y ∨ E y x))
  infer_instance

theorem reaches_edge {α : Type} {E : α → α → Prop} {x y : α} (h : E x y) :
    (graphOf E).Reachable x y := by
  by_cases eq : x = y
  · subst y
    exact SimpleGraph.Reachable.refl x
  · exact SimpleGraph.Adj.reachable (G := graphOf E) ⟨eq, Or.inl h⟩

theorem map_reachable {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : α → β) (hedge : ∀ ⦃x y⦄, G.Adj x y → H.Reachable (f x) (f y))
    {x y : α} (h : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (hedge h).trans ih

def Ordinary {M : ℕ} (x y : Fin M) : Prop :=
  shortcutStep (value x) = value y

def Special (B : ℕ) {M : ℕ} (x y : Fin M) : Prop :=
  (TriplingMersenneSupport.S (value x) ∧ value x < B ∧ value y = upper (value x)) ∨
  (value x = 1 ∧ 196609 * value y ≤ B)

instance {M : ℕ} : DecidableRel (@Ordinary M) := by
  intro x y
  unfold Ordinary
  infer_instance

instance (B : ℕ) {M : ℕ} : DecidableRel (@Special B M) := by
  intro x y
  unfold Special TriplingMersenneSupport.S
  infer_instance

def ordinaryGraph (M : ℕ) : SimpleGraph (Fin M) := graphOf Ordinary

def boundedGraph (B M : ℕ) : SimpleGraph (Fin M) :=
  graphOf (fun x y => Ordinary x y ∨ Special B x y)

instance (B M : ℕ) : DecidableRel (boundedGraph B M).Adj := by
  unfold boundedGraph
  infer_instance

theorem reachable_special {B M : ℕ} {x y : Fin M} (h : Special B x y) :
    (boundedGraph B M).Reachable x y := reaches_edge (Or.inr h)

theorem bounded_of_ordinary {B M : ℕ} {x y : Fin M} (h : (ordinaryGraph M).Reachable x y) :
    (boundedGraph B M).Reachable x y := by
  apply map_reachable id (G := ordinaryGraph M) _ h
  intro a b hab
  rcases hab.2 with lo | hi
  · exact reaches_edge (Or.inl lo)
  · exact (reaches_edge (Or.inl hi) (E := fun x y => Ordinary x y ∨ Special B x y)).symm

def Join (B M : ℕ) : Prop :=
  ∃ x y : Fin M, value x = B ∧ value y = upper B ∧ (boundedGraph B M).Reachable x y

instance (B M : ℕ) : Decidable (Join B M) := by
  unfold Join
  infer_instance

private theorem shortcut_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rw [shortcutStep]
  split
  · rename_i he
    have h := Nat.even_iff.mp he
    omega
  · omega

/-- The capped shortcut map stays at its current vertex when it exits the band. -/
def stopped {M : ℕ} (x : Fin M) : Fin M :=
  if cap : shortcutStep (value x) ≤ M then
    vertex (shortcutStep (value x)) (shortcut_pos (value_pos x)) cap
  else x

theorem value_stopped {M : ℕ} (x : Fin M) :
    value (stopped x) =
      if shortcutStep (value x) ≤ M then shortcutStep (value x) else value x := by
  unfold stopped
  split <;> simp_all

theorem reachable_stopped {M : ℕ} (x : Fin M) :
    (ordinaryGraph M).Reachable x (stopped x) := by
  unfold stopped
  split
  · apply reaches_edge
    simp [Ordinary]
  · exact SimpleGraph.Reachable.refl x

theorem reaches_iterate_stopped {M : ℕ} (x : Fin M) (j : ℕ) :
    (ordinaryGraph M).Reachable x (stopped^[j] x) := by
  induction j with
  | zero => exact SimpleGraph.Reachable.refl x
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.trans (reachable_stopped _)

theorem value_iterate_stopped {M : ℕ} (x : Fin M) (j : ℕ)
    (cap : ∀ i ≤ j, shortcutStep^[i] (value x) ≤ M) :
    value (stopped^[j] x) = shortcutStep^[j] (value x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', value_stopped, ih (fun i hi => cap i (by omega))]
    have h := cap (j + 1) le_rfl
    rw [iterate_succ_apply'] at h ⊢
    rw [ite_eq_left h]

theorem join_implies_comparison {P : ℕ → Prop} {B M : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hS : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (join : Join B M) : TriplingOneFamilySparseRequests.Q P B := by
  have current : OneFamilyChainEndToEnd.V B = B :=
    TriplingOneFamilySparseRequests.rank_at_sparse hS
  have edge_preserves {x y : Fin M} (h : Ordinary x y ∨ Special B x y) :
      P (value x) ↔ P (value y) := by
    rcases h with h | (⟨hit, earlier, endpoint⟩ | ⟨one, paid⟩)
    · change shortcutStep (value x) = value y at h
      rw [← h]
      exact hp _
    · have prev : OneFamilyChainEndToEnd.V (value x) = value x :=
        TriplingOneFamilySparseRequests.rank_at_sparse hit
      rw [endpoint]
      exact below (value x) (value_pos x) (OneFamilyChainEndToEnd.S_mod_nine hit)
        (by rw [prev, current]; exact earlier)
    · rw [one]
      exact (TriplingOneFamilySparseRequests.interval
        OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
        hp below (value_pos y) (by
          change 196609 * value y ≤ OneFamilyChainEndToEnd.V B
          rw [current]
          exact paid)).symm
  obtain ⟨x, y, hxb, hyb, ⟨w⟩⟩ := join
  have preserved : P (value x) ↔ P (value y) := by
    clear hxb hyb
    induction w with
    | nil => rfl
    | cons h _ ih =>
      rcases h.2 with f | b
      · exact (edge_preserves f).trans ih
      · exact (edge_preserves b).symm.trans ih
  simpa only [hxb, hyb] using preserved

private theorem sparse_large {B : ℕ} (hS : TriplingMersenneSupport.S B) : 10 ≤ B := by
  have e := TriplingSparsePivotWallet.sparse_index hS
  unfold TriplingRankedPivotCore.B at e
  omega

private theorem upper_le_square {B : ℕ} (hB : 10 ≤ B) : upper B ≤ B ^ 2 := by
  change 9 * B - 1 ≤ B ^ 2
  have h := Nat.mul_le_mul_right B (show 9 ≤ B by omega)
  rw [pow_two]
  omega

/-- Both forward wallet contacts in the old residual test lie in the graph. -/
theorem join_of_bandPair {B : ℕ} (hS : TriplingMersenneSupport.S B)
    (h : TriplingForwardBandResidual.bandPair B = true) : Join B (B ^ 2) := by
  have hB := sparse_large hS
  have hu := upper_le_square hB
  have hlo : B ≤ upper B := by change B ≤ 9 * B - 1; omega
  have hpu : 0 < upper B := lt_of_lt_of_le (by omega : 0 < B) hlo
  have hcapB := hlo.trans hu
  let x := vertex B (by omega) hcapB
  let y := vertex (upper B) hpu hu
  let one := vertex 1 (by decide) (show 1 ≤ B ^ 2 from (by omega : 1 ≤ B).trans hcapB)
  obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨i, hcap, hpay⟩ := (TriplingForwardBandResidual.forwardBand_iff B (B ^ 2) B).mp lo
  obtain ⟨j, hcap', hpay'⟩ :=
    (TriplingForwardBandResidual.forwardBand_iff B (B ^ 2) (upper B)).mp hi
  let a := stopped^[i] x
  let b := stopped^[j] y
  have hx : value x = B := by simp [x]
  have hy : value y = upper B := by simp [y]
  have ha : value a = shortcutStep^[i] B := by
    simpa only [hx] using value_iterate_stopped x i (by simpa only [hx] using hcap)
  have hb : value b = shortcutStep^[j] (upper B) := by
    simpa only [hy] using value_iterate_stopped y j (by simpa only [hy] using hcap')
  have hax : (boundedGraph B (B ^ 2)).Reachable x a :=
    bounded_of_ordinary (reaches_iterate_stopped x i)
  have hby : (boundedGraph B (B ^ 2)).Reachable y b :=
    bounded_of_ordinary (reaches_iterate_stopped y j)
  have hpa : Special B one a := Or.inr ⟨by simp [one], by rw [ha]; exact hpay.2⟩
  have hpb : Special B one b := Or.inr ⟨by simp [one], by rw [hb]; exact hpay'.2⟩
  exact ⟨x, y, by simp [x], by simp [y],
    hax.trans ((reachable_special hpa).symm.trans ((reachable_special hpb).trans hby.symm))⟩

/-- The residual with the additional bounded connectivity test. -/
def ResidualOrbitComponents (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ ¬ Join B (B ^ 2)

instance (B : ℕ) : Decidable (ResidualOrbitComponents B) := by
  unfold ResidualOrbitComponents TriplingFullHorizonResidual.Residual4
  infer_instance

theorem outside_orbit_components_step :
    OneFamilyResidual.StepOn (fun B => ¬ ResidualOrbitComponents B) := by
  intro P hp B bp hS outside below
  by_cases h : TriplingFullHorizonResidual.Residual4 B
  · have hj : Join B (B ^ 2) := Decidable.byContradiction fun bad => outside ⟨h, bad⟩
    exact join_implies_comparison hp hS below hj
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B bp hS h below

theorem collatz_iff_orbit_components_residual :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn ResidualOrbitComponents :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_orbit_components_step

theorem residual_subset_on_sparse {B : ℕ} (hS : TriplingMersenneSupport.S B)
    (h : ResidualOrbitComponents B) : TriplingForwardBandResidual.ResidualBand B := by
  refine ⟨h.1, ?_⟩
  cases eq : TriplingForwardBandResidual.bandPair B with
  | false => rfl
  | true => exact False.elim (h.2 (join_of_bandPair hS eq))

private theorem no_payment_154 {y : ℕ} (pos : 0 < y) : ¬ 196609*y ≤ 154 := by omega

private theorem search_miss_154 (t x : ℕ) :
    TriplingShortAncestorResidual.search 154 t x = false := by
  cases h : TriplingShortAncestorResidual.search 154 t x with
  | false => rfl
  | true =>
    obtain ⟨y, j, pos, fee, _, _⟩ := (TriplingShortAncestorResidual.search_iff ..).mp h
    exact False.elim (no_payment_154 pos fee)

theorem sparse_154 : TriplingMersenneSupport.S 154 :=
  TriplingMersenneSupport.sparse_of_row_zero 154 (by decide) (by decide) (by decide)

theorem residual_band_154 : TriplingForwardBandResidual.ResidualBand 154 := by
  have hExtended : TriplingShortAncestorResidual.extended 1 = false :=
    TriplingGenuineSparseSymmetricResidual.old_rejects_of_lower_exclusions
      (fun ⟨_, _, pos, fee⟩ => no_payment_154 pos fee)
      (fun h => by
        obtain ⟨_, _, pos, fee, _⟩ := TriplingExactWordDecision.bank_orbit h
        exact no_payment_154 pos fee)
  have hPair : TriplingSymmetricResidual.pairSearch 1 = false := by
    simp only [TriplingSymmetricResidual.pairSearch, show 10 + 144 * 1 = 154 by decide,
      search_miss_154, Bool.false_and]
  have hFull : TriplingFullHorizonResidual.fullPair 1 = false := by
    simp only [TriplingFullHorizonResidual.fullPair, show 10 + 144 * 1 = 154 by decide,
      search_miss_154, Bool.false_and]
  constructor
  · change TriplingFullHorizonResidual.test4 1 = false
    simp [TriplingFullHorizonResidual.test4, TriplingSymmetricResidual.test, hExtended, hPair, hFull]
  · cases h : TriplingForwardBandResidual.bandPair 154 with
    | false => rfl
    | true =>
      obtain ⟨lo, _⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨_, _, hpay⟩ := (TriplingForwardBandResidual.forwardBand_iff 154 (154 ^ 2) 154).mp lo
      exact False.elim (no_payment_154 hpay.1 hpay.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Certificate from two orbit prefixes that meet at 29 inside the height band. -/
theorem join_154 : Join 154 (154 ^ 2) := by
  let x := vertex (M := 154 ^ 2) 154 (by decide) (by decide)
  let y := vertex (M := 154 ^ 2) 1385 (by decide) (by decide)
  have cx : ∀ i : Fin 5, shortcutStep^[i.val] 154 ≤ 5264 := by decide
  have cy : ∀ i : Fin 32, shortcutStep^[i.val] 1385 ≤ 5264 := by decide
  have hx : value (stopped^[4] x) = 29 := by
    rw [value_iterate_stopped x 4 (fun i hi => by
      have h := cx ⟨i, by omega⟩
      rw [show value x = 154 by simp [x]]
      exact h.trans (by decide))]
    decide
  have hy : value (stopped^[31] y) = 29 := by
    rw [value_iterate_stopped y 31 (fun i hi => by
      have h := cy ⟨i, by omega⟩
      rw [show value y = 1385 by simp [y]]
      exact h.trans (by decide))]
    decide
  have meet : stopped^[4] x = stopped^[31] y := value_injective (hx.trans hy.symm)
  have back := (reaches_iterate_stopped y 31).symm
  rw [← meet] at back
  have walk : (ordinaryGraph (154 ^ 2)).Reachable x y :=
    (reaches_iterate_stopped x 4).trans back
  exact ⟨x, y, by decide, by decide, bounded_of_ordinary walk⟩

theorem strict_on_sparse :
    ∃ B, TriplingMersenneSupport.S B ∧ TriplingForwardBandResidual.ResidualBand B ∧
      ¬ ResidualOrbitComponents B :=
  ⟨154, sparse_154, residual_band_154, fun h => h.2 join_154⟩

#print axioms join_implies_comparison
#print axioms collatz_iff_orbit_components_residual
#print axioms residual_subset_on_sparse
#print axioms strict_on_sparse

end CollatzConjecture.TriplingOrbitComponentResidual
