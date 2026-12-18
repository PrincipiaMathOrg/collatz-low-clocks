import Collatz.Community.Ledger.TriplingOrbitComponentResidual
import Collatz.Community.Ledger.OriginalFinitePathCompleteness

namespace CollatzConjecture.TriplingBandCapacity

open TriplingOrbitComponentResidual
open OriginalFinitePathCompleteness (Path)

private theorem forward_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  rw [shortcutStep]
  split
  · rename_i even
    have := Nat.even_iff.mp even
    omega
  · omega

theorem path_of_reachable {B M : ℕ} {x y : Fin M}
    (h : (boundedGraph B M).Reachable x y) : Path B M (value x) (value y) := by
  have edge {a b : Fin M} (e : Ordinary a b ∨ Special B a b) :
      Path B M (value a) (value b) := by
    rcases e with e | (⟨hit, earlier, target⟩ | ⟨one, paid⟩)
    · change shortcutStep (value a) = value b at e
      rw [← e]
      exact .ordinary _ (value_pos a) (value_le a) (e ▸ value_le b)
    · have cap : upper (value a) ≤ M := by simpa only [target] using value_le b
      rw [target]
      exact .earlier _ hit (value_pos a) earlier (value_le a) cap
    · rw [one]
      exact .wallet _ (value_pos b) paid (one ▸ value_le a) (value_le b)
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _ (value_pos _) (value_le _)
  | cons h _ ih =>
    rcases h.2 with f | b
    · exact (edge f).trans ih
    · exact (edge b).symm.trans ih

theorem reachable_of_path {B M a b : ℕ} (h : Path B M a b) :
    ∃ x y : Fin M, value x = a ∧ value y = b ∧ (boundedGraph B M).Reachable x y := by
  induction h with
  | refl a pa ca =>
    let x := vertex a pa ca
    exact ⟨x, x, by simp [x], by simp [x], SimpleGraph.Reachable.refl _⟩
  | ordinary a pa ca cb =>
    let x := vertex a pa ca
    let y := vertex (shortcutStep a) (forward_pos pa) cb
    have edge : Ordinary x y := by simp [Ordinary, x, y]
    exact ⟨x, y, by simp [x], by simp [y], bounded_of_ordinary (reaches_edge edge)⟩
  | earlier a ha pa hB ca cb =>
    have pb : 0 < upper a := by change 0 < 9*a-1; omega
    let x := vertex a pa ca
    let y := vertex (upper a) pb cb
    have edge : Special B x y := Or.inl ⟨by simpa [x] using ha,
      by simpa [x] using hB, by simp [x, y]⟩
    exact ⟨x, y, by simp [x], by simp [y], reachable_special edge⟩
  | wallet b pb hB ca cb =>
    let x := vertex 1 (by decide) ca
    let y := vertex b pb cb
    have edge : Special B x y := Or.inr ⟨by simp [x], by simpa [y] using hB⟩
    exact ⟨x, y, by simp [x], by simp [y], reachable_special edge⟩
  | symm _ ih =>
    obtain ⟨x, y, hx, hy, w⟩ := ih
    exact ⟨y, x, hy, hx, w.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨x, y, hx, hy, w⟩ := ih₁
    obtain ⟨y', z, hy', hz, w'⟩ := ih₂
    have he : y = y' := value_injective (hy.trans hy'.symm)
    subst y'
    exact ⟨x, z, hx, hz, w.trans w'⟩

/-- The two original-wallet models agree at each finite height. -/
theorem join_iff_path (B M : ℕ) : Join B M ↔ Path B M B (upper B) := by
  constructor
  · rintro ⟨x, y, hx, hy, walk⟩
    simpa only [hx, hy] using path_of_reachable walk
  · exact reachable_of_path

theorem join_mono {B M N : ℕ} (hM : M ≤ N) (h : Join B M) : Join B N :=
  (join_iff_path B N).mpr (((join_iff_path B M).mp h).lift hM)

/-- When the arms can be joined, their feasible heights form a final interval. -/
theorem join_threshold {B : ℕ} (h : ∃ M, Join B M) :
    ∃ M₀, ∀ M, Join B M ↔ M₀ ≤ M := by
  refine ⟨Nat.find h, fun M => ⟨fun w => Nat.find_min' h w, fun bound => ?_⟩⟩
  exact join_mono bound (Nat.find_spec h)

theorem callback_iff_some_join {B : ℕ} (pos : 0 < B) (hit : TriplingMersenneSupport.S B) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
        TriplingOneFamilySparseRequests.Q P B) ↔ ∃ M, Join B M :=
  (OriginalFinitePathCompleteness.callback_iff_finite_path pos hit).trans
    (exists_congr fun M => (join_iff_path B M).symm)

#print axioms join_iff_path
#print axioms join_threshold
#print axioms callback_iff_some_join

end CollatzConjecture.TriplingBandCapacity
