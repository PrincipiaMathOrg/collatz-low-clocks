import Collatz.Community.Ledger.TriplingOrbitComponentResidual

/-!
# Compression of bounded Collatz orbit components

Each ordinary component is represented by the least vertex on its stopped
orbit's eventual cycle. Projecting the purchase and wallet edges onto these
representatives gives the same reachability between the two arms.
-/

namespace CollatzConjecture.TriplingOrbitComponentQuotient

open Function

/-- After M steps, a map on M vertices is on a cycle of length at most M. -/
theorem period_after_card {M : ℕ} (f : Fin M → Fin M) (x : Fin M) :
    ∃ p, 0 < p ∧ p ≤ M ∧ f^[p] (f^[M] x) = f^[M] x := by
  let vis : Fin (M + 1) → Fin M := fun j => f^[j.val] x
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt vis hcard
  have from_ordered {i j : Fin (M + 1)} (lt : i.val < j.val) (eq : vis i = vis j) :
      ∃ p, 0 < p ∧ p ≤ M ∧ f^[p] (f^[M] x) = f^[M] x := by
    have hj := j.isLt
    let p := j.val - i.val
    refine ⟨p, by dsimp [p]; omega, by dsimp [p]; omega, ?_⟩
    have time : p + M = (M - i.val) + j.val := by dsimp [p]; omega
    have back : (M - i.val) + i.val = M := by omega
    change f^[i.val] x = f^[j.val] x at eq
    calc
      f^[p] (f^[M] x) = f^[p + M] x := (iterate_add_apply f p M x).symm
      _ = f^[M - i.val] (f^[j.val] x) := by rw [time, iterate_add_apply]
      _ = f^[M - i.val] (f^[i.val] x) := congrArg (f^[M - i.val]) eq.symm
      _ = f^[M] x := by rw [← iterate_add_apply, back]
  have hne : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact from_ordered h eq
  · exact from_ordered h eq.symm

/-- The M iterates starting at the first guaranteed cycle vertex. -/
def cycleVertices {M : ℕ} (f : Fin M → Fin M) (x : Fin M) : Finset (Fin M) :=
  (Finset.range M).image fun j => f^[j] (f^[M] x)

theorem mem_cycleVertices {M : ℕ} {f : Fin M → Fin M} {x y : Fin M} :
    y ∈ cycleVertices f x ↔ ∃ j < M, f^[j] (f^[M] x) = y := by
  simp [cycleVertices]

private theorem cycleVertices_nonempty {M : ℕ} (f : Fin M → Fin M) (x : Fin M) :
    (cycleVertices f x).Nonempty :=
  ⟨f^[M] x, mem_cycleVertices.mpr ⟨0, by have h := x.isLt; omega, rfl⟩⟩

/-- The least vertex on the eventual cycle. -/
def representative {M : ℕ} (f : Fin M → Fin M) (x : Fin M) : Fin M :=
  (cycleVertices f x).min' (cycleVertices_nonempty f x)

theorem representative_mem {M : ℕ} (f : Fin M → Fin M) (x : Fin M) :
    representative f x ∈ cycleVertices f x :=
  Finset.min'_mem _ _

theorem cycleVertices_step {M : ℕ} (f : Fin M → Fin M) (x : Fin M) :
    cycleVertices f (f x) = cycleVertices f x := by
  obtain ⟨p, ppos, pcap, hp⟩ := period_after_card f x
  have next (j : ℕ) : f^[j] (f^[M] (f x)) = f^[j + 1] (f^[M] x) := by
    rw [← iterate_succ_apply f M x, iterate_succ_apply' f M x,
      iterate_succ_apply f j (f^[M] x)]
  have last : f^[M] (f^[M] x) = f^[M - p] (f^[M] x) := by
    calc
      _ = f^[(M - p) + p] (f^[M] x) := by rw [Nat.sub_add_cancel pcap]
      _ = _ := by rw [iterate_add_apply, hp]
  ext y
  simp only [mem_cycleVertices]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [next] at h
    by_cases shorter : j + 1 < M
    · exact ⟨j + 1, shorter, h⟩
    · have e : j + 1 = M := by omega
      rw [e, last] at h
      exact ⟨M - p, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    cases j with
    | zero =>
      have e : p - 1 + 1 = p := by omega
      refine ⟨p - 1, by omega, ?_⟩
      rw [next, e, hp]
      exact h
    | succ j =>
      refine ⟨j, by omega, ?_⟩
      rw [next]
      exact h

theorem representative_step {M : ℕ} (f : Fin M → Fin M) (x : Fin M) :
    representative f (f x) = representative f x := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [cycleVertices_step]
    exact representative_mem f x
  · apply Finset.min'_le
    rw [← cycleVertices_step f x]
    exact representative_mem f (f x)

open TriplingOrbitComponentResidual

/-- The eventual minimum in the band, with vertices ordered by physical value. -/
abbrev rep {M : ℕ} (x : Fin M) : Fin M := representative stopped x

theorem ordinary_reaches_rep {M : ℕ} (x : Fin M) :
    (ordinaryGraph M).Reachable x (rep x) := by
  obtain ⟨j, _, h⟩ := mem_cycleVertices.mp (representative_mem stopped x)
  have tail := reaches_iterate_stopped (stopped^[M] x) j
  rw [h] at tail
  exact (reaches_iterate_stopped x M).trans tail

private theorem stopped_of_ordinary {M : ℕ} {x y : Fin M} (h : Ordinary x y) :
    stopped x = y := by
  change shortcutStep (value x) = value y at h
  apply value_injective
  rw [value_stopped, h, ite_eq_left (value_le y)]

private theorem rep_of_ordinary {M : ℕ} {x y : Fin M} (h : Ordinary x y) :
    rep x = rep y := by
  rw [← stopped_of_ordinary h]
  exact (representative_step stopped x).symm

/-- Equality of these finite representatives is exactly ordinary
in-band connectedness. -/
theorem ordinary_reachable_iff {M : ℕ} (x y : Fin M) :
    (ordinaryGraph M).Reachable x y ↔ rep x = rep y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih =>
      rcases h.2 with lo | hi
      · exact (rep_of_ordinary lo).trans ih
      · exact (rep_of_ordinary hi).symm.trans ih
  · intro h
    have back := (ordinary_reaches_rep y).symm
    rw [← h] at back
    exact (ordinary_reaches_rep x).trans back

/-- A purchase or wallet edge between ordinary components. -/
def Collapsed (B : ℕ) {M : ℕ} (x y : Fin M) : Prop :=
  ∃ a b : Fin M, Special B a b ∧ rep a = x ∧ rep b = y

instance (B : ℕ) {M : ℕ} : DecidableRel (@Collapsed B M) := by
  intro x y
  unfold Collapsed
  infer_instance

def collapsedGraph (B M : ℕ) : SimpleGraph (Fin M) := graphOf (Collapsed B)

instance (B M : ℕ) : DecidableRel (collapsedGraph B M).Adj := by
  unfold collapsedGraph
  infer_instance

private theorem quotient_of_bounded {B M : ℕ} {x y : Fin M}
    (h : (boundedGraph B M).Reachable x y) :
    (collapsedGraph B M).Reachable (rep x) (rep y) := by
  have along {u v : Fin M} (step : Ordinary u v ∨ Special B u v) :
      (collapsedGraph B M).Reachable (rep u) (rep v) := by
    rcases step with ord | special
    · rw [rep_of_ordinary ord]
    · exact reaches_edge (E := Collapsed B) ⟨u, v, special, rfl, rfl⟩
  apply map_reachable rep (G := boundedGraph B M) _ h
  intro u v h
  rcases h.2 with forward | backward
  · exact along forward
  · exact (along backward).symm

private theorem lift_collapsed_edge {B M : ℕ} {x y : Fin M} (h : Collapsed B x y) :
    (boundedGraph B M).Reachable x y := by
  obtain ⟨a, b, hspecial, rfl, rfl⟩ := h
  exact (bounded_of_ordinary (ordinary_reaches_rep a)).symm.trans
    ((reachable_special hspecial).trans (bounded_of_ordinary (ordinary_reaches_rep b)))

theorem bounded_iff_collapsed {B M : ℕ} (x y : Fin M) :
    (boundedGraph B M).Reachable x y ↔
      (collapsedGraph B M).Reachable (rep x) (rep y) := by
  refine ⟨quotient_of_bounded, ?_⟩
  intro h
  have lift : (boundedGraph B M).Reachable (rep x) (rep y) := by
    apply map_reachable id (G := collapsedGraph B M) _ h
    intro u v huv
    rcases huv.2 with lo | hi
    · exact lift_collapsed_edge lo
    · exact (lift_collapsed_edge hi).symm
  exact (bounded_of_ordinary (ordinary_reaches_rep x)).trans
    (lift.trans (bounded_of_ordinary (ordinary_reaches_rep y)).symm)

/-- Retain the arm representatives, both representatives of each
remaining nonordinary edge, and the representative of one when present. -/
def retained (B : ℕ) {M : ℕ} (x y : Fin M) : Set (Fin M) :=
  {z | z = rep x ∨ z = rep y ∨
    (∃ a b : Fin M, Special B a b ∧ (z = rep a ∨ z = rep b)) ∨
    (∃ a : Fin M, value a = 1 ∧ z = rep a)}

instance (B : ℕ) {M : ℕ} (x y : Fin M) : DecidablePred (· ∈ retained B x y) := by
  intro z
  simp only [retained, Set.mem_ofPred_eq]
  infer_instance

def retainedGraph (B : ℕ) {M : ℕ} (x y : Fin M) : SimpleGraph (retained B x y) :=
  SimpleGraph.induce (retained B x y) (collapsedGraph B M)

instance (B : ℕ) {M : ℕ} (x y : Fin M) : DecidableRel (retainedGraph B x y).Adj := by
  intro a b
  change Decidable ((collapsedGraph B M).Adj a.val b.val)
  infer_instance

def leftArm (B : ℕ) {M : ℕ} (x y : Fin M) : retained B x y :=
  ⟨rep x, Or.inl rfl⟩

def rightArm (B : ℕ) {M : ℕ} (x y : Fin M) : retained B x y :=
  ⟨rep y, Or.inr (Or.inl rfl)⟩

private theorem retained_endpoints {B M : ℕ} {x y u v : Fin M}
    (e : (collapsedGraph B M).Adj u v) : u ∈ retained B x y ∧ v ∈ retained B x y := by
  have both {a b : Fin M} (h : Collapsed B a b) :
      a ∈ retained B x y ∧ b ∈ retained B x y := by
    obtain ⟨p, q, hp, rfl, rfl⟩ := h
    exact ⟨Or.inr (Or.inr (Or.inl ⟨p, q, hp, Or.inl rfl⟩)),
      Or.inr (Or.inr (Or.inl ⟨p, q, hp, Or.inr rfl⟩))⟩
  rcases e.2 with forward | backward
  · exact both forward
  · exact (both backward).symm

private theorem restrict_walk {B M : ℕ} {x y a b : Fin M}
    (w : (collapsedGraph B M).Walk a b) :
    ∀ (ha : a ∈ retained B x y) (hb : b ∈ retained B x y),
      (retainedGraph B x y).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil =>
    intro ha _
    exact SimpleGraph.Reachable.refl (G := retainedGraph B x y) ⟨_, ha⟩
  | @cons u v w e _ ih =>
    intro hu hw
    have hv := (retained_endpoints (x := x) (y := y) e).2
    have he : (retainedGraph B x y).Adj ⟨u, hu⟩ ⟨v, hv⟩ := e
    exact he.reachable.trans (ih hv hw)

theorem bounded_iff_retained {B M : ℕ} (x y : Fin M) :
    (boundedGraph B M).Reachable x y ↔
      (retainedGraph B x y).Reachable (leftArm B x y) (rightArm B x y) := by
  rw [bounded_iff_collapsed]
  constructor
  · rintro ⟨p⟩
    exact restrict_walk p (leftArm B x y).property (rightArm B x y).property
  · intro h
    apply map_reachable Subtype.val (G := retainedGraph B x y) _ h
    intro a b e
    exact SimpleGraph.Adj.reachable (G := collapsedGraph B M) (show _ from e)

/-- Exact bounded connectivity using only the retained representatives. -/
def QuotientJoin (B M : ℕ) : Prop :=
  ∃ x y : Fin M, value x = B ∧ value y = upper B ∧
    (retainedGraph B x y).Reachable (leftArm B x y) (rightArm B x y)

instance (B M : ℕ) : Decidable (QuotientJoin B M) := by
  unfold QuotientJoin
  infer_instance

theorem quotient_join_iff (B M : ℕ) : QuotientJoin B M ↔ Join B M := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, (bounded_iff_retained x y).mpr h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, (bounded_iff_retained x y).mp h⟩

theorem residual_iff_quotient_gap (B : ℕ) :
    ResidualOrbitComponents B ↔
      TriplingFullHorizonResidual.Residual4 B ∧ ¬ QuotientJoin B (B ^ 2) := by
  change (TriplingFullHorizonResidual.Residual4 B ∧ ¬ Join B (B ^ 2)) ↔ _
  rw [quotient_join_iff]

#print axioms period_after_card
#print axioms representative_step
#print axioms ordinary_reachable_iff
#print axioms bounded_iff_retained
#print axioms quotient_join_iff
#print axioms residual_iff_quotient_gap

end CollatzConjecture.TriplingOrbitComponentQuotient
