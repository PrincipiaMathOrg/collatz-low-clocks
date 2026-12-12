import Collatz.Community.Ledger.OneFamilyTernaryGateReturn
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # What the sparse Below pays of a `OneFamilyBoundedRank.Step` premise

`OneFamilyResidual.StepOn R` hands the prover, at a sparse parent `B` (`TriplingMersenneSupport.S B`,
so `V B = B`), exactly one induction hypothesis: `TriplingAgreementBelowWith V P B`, that is `Q P c`
for every admitted `c` with `V c < B`. The line-(a) Step families are instead stated as
`OneFamilyBoundedRank.Step P k`, whose first premise is `Q P (10 + 144 j)` for EVERY `j < k`. The two
do not match, and the mismatch is exact:

* `V c = c` for `c ∈ S`, so every `S`-member below `B` is paid (`q_of_sparse_below`);
* `V c = 9 * 196609 * c = 1769481 c` for every other admitted `c`, so a parent outside `S` is paid
  only when `1769481 c < B`;
* the labels `P x ↔ P 1` for `196609 x ≤ B` are paid in full (`labels_of_sparse_below`), which is the
  second premise of `Step` verbatim.

So a Step family bridges to `StepOn` iff every smaller family parent its certificate actually
consumes is itself in `S`, or lies below `B / 1769481`. `q_of_cert_at` makes "actually consumes"
precise for the checker of `OneFamilyTernaryGateReturn`: the comparisons are needed only at the
gates named by `down` / `up` moves in the move list, not at every `j < k`.

For the height-11 class (`cert11`, two gates, no `paid` move) the two gate parents are
`gateA t = 10 + 144 (10300 + 16384 t)` and `gateB t = 10 + 144 (7725 + 12288 t)`, at the exact
ratios `B / gateA → 3^9 / 2^14 = 1.2013…` and `B / gateB → 3^8 / 2^12 = 1.6018…`. Both sit far
above `B / 1769481`, so the cheap window is useless and the only bridge is `gateA t, gateB t ∈ S`.
`height11_stepOn` proves `StepOn` on exactly that class, and `collatz_iff_stepOn_residual11` removes
it from `Residual4`. Whether the class is non-empty is not decided here: on the one landed infinite
subfamily of `S` (`TriplingMersenneSupport.in_sparse`, the Mersenne ray) the parents sit at
exponent spacing 18, so no two of them have ratio `3^9 / 2^14` or `3^8 / 2^12`. -/

namespace CollatzConjecture.OneFamilyStepBridge

open OneFamilyTernaryGateReturn

/-! ## What the sparse Below at a sparse parent actually pays -/

/-- Every `S`-member strictly below a sparse parent `B` is paid by the sparse Below at `B`:
both ranks are the numbers themselves. -/
theorem q_of_sparse_below {P : ℕ → Prop} {B c : ℕ}
    (hB : TriplingMersenneSupport.S B) (hc : TriplingMersenneSupport.S c) (lt : c < B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B) :
    P c ↔ P (9 * c - 1) := by
  have hc' : TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests c = true := hc
  have hB' : TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests B = true := hB
  have prof : c % 144 = 10 := TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) hc'
  refine below c (by omega) (by omega) ?_
  show TriplingOneFamilySparseRequests.rank Nat.size
      TriplingMersenneSupport.paperRequests 196609 c <
    TriplingOneFamilySparseRequests.rank Nat.size
      TriplingMersenneSupport.paperRequests 196609 B
  rw [TriplingOneFamilySparseRequests.rank_at_sparse hc',
    TriplingOneFamilySparseRequests.rank_at_sparse hB']
  exact lt

/-- The second premise of `OneFamilyBoundedRank.Step` verbatim, from the sparse Below alone:
at a sparse parent `B` the one-family rank pays every label with `196609 x ≤ B`. -/
theorem labels_of_sparse_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x : ℕ}
    (hB : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (px : 0 < x) (paid : 196609 * x ≤ B) : P x ↔ P 1 := by
  have hB' : TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests B = true := hB
  refine TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below px ?_
  rw [TriplingOneFamilySparseRequests.rank_at_sparse hB']
  exact paid

/-! ## Certificate soundness with `Q` demanded only at the gates the certificate names -/

private theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; exact Iff.rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih _)

private theorem val_gateLo (j : ℕ × ℕ) (t : ℕ) : val (gateLo j) t = 10 + 144 * val j t := by
  unfold val gateLo; simp only; ring

private theorem val_gateHi (j : ℕ × ℕ) (t : ℕ) :
    val (gateHi j) t = 9 * (10 + 144 * val j t) - 1 := by
  unfold val gateHi; simp only
  have e : 1296 * j.2 * t = 1296 * (j.2 * t) := by ring
  rw [e]
  generalize j.2 * t = m
  omega

private theorem paid_label {P : ℕ → Prop} {k x : ℕ × ℕ} (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    (h : isPaid k x) : P (val x t) ↔ P 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  apply lab
  · unfold val; omega
  · unfold val
    have a := Nat.mul_le_mul_right t h2
    have e1 : 196609 * x.2 * t = 196609 * (x.2 * t) := by ring
    have e2 : 144 * k.2 * t = 144 * (k.2 * t) := by ring
    rw [e1, e2] at a
    generalize x.2 * t = m at a ⊢
    generalize k.2 * t = w at a ⊢
    omega

/-- One move of the checker of `OneFamilyTernaryGateReturn`, with the comparison demanded only at
the gate that this move itself names. -/
theorem stepM_sound_at {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ) (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    {x y : ℕ × ℕ} {m : Move}
    (hq : ∀ j : ℕ × ℕ, (m = Move.down j ∨ m = Move.up j) →
      (P (10 + 144 * val j t) ↔ P (9 * (10 + 144 * val j t) - 1)))
    (h : stepM k x m = some y) : P (val x t) ↔ P (val y t) := by
  cases m with
  | fwd n z =>
    have h' : (if walk n x = some z then some z else none) = some y := h
    by_cases hw : walk n x = some z
    · rw [if_pos hw] at h'
      cases h'
      rw [← walk_sound n hw t]
      exact iter_label hp n _
    · rw [if_neg hw] at h'
      cases h'
  | back n z =>
    have h' : (if walk n z = some x then some z else none) = some y := h
    by_cases hw : walk n z = some x
    · rw [if_pos hw] at h'
      cases h'
      rw [← walk_sound n hw t]
      exact (iter_label hp n _).symm
    · rw [if_neg hw] at h'
      cases h'
  | down j =>
    have h' : (if x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateLo j) else none) = some y := h
    by_cases hw : x = gateHi j ∧ j.1 < k.1 ∧ j.2 ≤ k.2
    · rw [if_pos hw] at h'
      cases h'
      obtain ⟨hx, -, -⟩ := hw
      rw [hx, val_gateHi, val_gateLo]
      exact Iff.symm (hq j (Or.inl rfl))
    · rw [if_neg hw] at h'
      cases h'
  | up j =>
    have h' : (if x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2 then some (gateHi j) else none) = some y := h
    by_cases hw : x = gateLo j ∧ j.1 < k.1 ∧ j.2 ≤ k.2
    · rw [if_pos hw] at h'
      cases h'
      obtain ⟨hx, -, -⟩ := hw
      rw [hx, val_gateHi, val_gateLo]
      exact hq j (Or.inr rfl)
    · rw [if_neg hw] at h'
      cases h'
  | paid z =>
    have h' : (if isPaid k x ∧ isPaid k z then some z else none) = some y := h
    by_cases hw : isPaid k x ∧ isPaid k z
    · rw [if_pos hw] at h'
      cases h'
      exact (paid_label t lab hw.1).trans (paid_label t lab hw.2).symm
    · rw [if_neg hw] at h'
      cases h'

/-- The checker's soundness with the comparisons demanded only at the gates occurring in the move
list, in place of `Q` at every smaller family parent. -/
theorem run_sound_at {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ) (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1)) :
    ∀ (ms : List Move),
      (∀ j : ℕ × ℕ, (Move.down j ∈ ms ∨ Move.up j ∈ ms) →
        (P (10 + 144 * val j t) ↔ P (9 * (10 + 144 * val j t) - 1))) →
      ∀ {x y : ℕ × ℕ}, run k ms x = some y → (P (val x t) ↔ P (val y t)) := by
  intro ms
  induction ms with
  | nil =>
    intro _ x y h
    have e : x = y := by simpa [run] using h
    rw [e]
  | cons m ms ih =>
    intro hq x y h
    have h' : (stepM k x m).bind (run k ms) = some y := h
    cases hz : stepM k x m with
    | none => rw [hz] at h'; simp at h'
    | some z =>
      rw [hz] at h'
      have hw : run k ms z = some y := h'
      have head : ∀ j : ℕ × ℕ, (m = Move.down j ∨ m = Move.up j) →
          (P (10 + 144 * val j t) ↔ P (9 * (10 + 144 * val j t) - 1)) := by
        intro j hj
        rcases hj with hj | hj
        · exact hq j (Or.inl (by rw [hj]; exact List.mem_cons.mpr (Or.inl rfl)))
        · exact hq j (Or.inr (by rw [hj]; exact List.mem_cons.mpr (Or.inl rfl)))
      have tail : ∀ j : ℕ × ℕ, (Move.down j ∈ ms ∨ Move.up j ∈ ms) →
          (P (10 + 144 * val j t) ↔ P (9 * (10 + 144 * val j t) - 1)) := by
        intro j hj
        rcases hj with hj | hj
        · exact hq j (Or.inl (List.mem_cons_of_mem _ hj))
        · exact hq j (Or.inr (List.mem_cons_of_mem _ hj))
      exact (stepM_sound_at hp k t lab head hz).trans (ih tail hw)

/-- A checked certificate on the progression `k = k₀ + k₁ t` proves the comparison at its parent
from the labels below `B / 196609` and the comparisons at its own gates. No `Q` at any other
smaller family parent is used. -/
theorem q_of_cert_at {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ × ℕ)
    (ms : List Move) (hrun : run k ms (gateLo k) = some (gateHi k)) (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    (hq : ∀ j : ℕ × ℕ, (Move.down j ∈ ms ∨ Move.up j ∈ ms) →
      (P (10 + 144 * val j t) ↔ P (9 * (10 + 144 * val j t) - 1))) :
    P (10 + 144 * val k t) ↔ P (9 * (10 + 144 * val k t) - 1) := by
  have e := run_sound_at hp k t lab ms hq hrun
  rwa [val_gateLo, val_gateHi] at e

/-! ## The height-11 class, with its two gate parents in `S` -/

/-- The two gate parents of `cert11` on the class `k = 12374 + 19683 t`:
`gateA t = 0.8324… B` and `gateB t = 0.6243… B`, exactly `(2^14/3^9) B` and `(2^12/3^8) B`
up to the additive `10`. -/
def gateA (t : ℕ) : ℕ := 10 + 144 * (10300 + 16384 * t)

def gateB (t : ℕ) : ℕ := 10 + 144 * (7725 + 12288 * t)

/-- The height-11 ternary class `3^11 ∣ B - 10396` restricted to the parents whose two gate
parents are themselves members of `S`. On that class, and only there, the sparse Below at `B`
pays both gates of `cert11`. -/
def Class11 (B : ℕ) : Prop :=
  ∃ t, B = 10 + 144 * (12374 + 19683 * t) ∧
    TriplingMersenneSupport.S (gateA t) ∧ TriplingMersenneSupport.S (gateB t)

private theorem cert11_gates {j : ℕ × ℕ} (h : Move.down j ∈ cert11 ∨ Move.up j ∈ cert11) :
    j = (10300, 16384) ∨ j = (7725, 12288) := by
  rcases h with h | h
  · left
    rw [cert11] at h
    simp at h
    exact h
  · right
    rw [cert11] at h
    simp at h
    exact h

/-- **The bridge, on the height-11 class.** `OneFamilyResidual.StepOn Class11`: for a sparse
parent of the height-11 class whose two gate parents are also sparse, the sparse Below at the
original wallet pays both gates (rank of a sparse parent is itself) and every label with
`196609 x ≤ B`, which is all `cert11` consumes. -/
theorem height11_stepOn : OneFamilyResidual.StepOn Class11 := by
  intro P hp B pB hS hC below
  obtain ⟨t, rfl, hA, hB⟩ := hC
  have key : P (10 + 144 * val (12374, 19683) t) ↔
      P (9 * (10 + 144 * val (12374, 19683) t) - 1) := by
    refine q_of_cert_at hp (12374, 19683) cert11 cert11_ok t ?_ ?_
    · intro x px paid
      refine labels_of_sparse_below hp hS below px ?_
      simpa only [val] using paid
    · intro j hj
      have hSB : TriplingMersenneSupport.S (10 + 144 * (12374 + 19683 * t)) := hS
      rcases cert11_gates hj with rfl | rfl
      · have lt : gateA t < 10 + 144 * (12374 + 19683 * t) := by unfold gateA; omega
        have := q_of_sparse_below hSB hA lt below
        simpa only [val, gateA] using this
      · have lt : gateB t < 10 + 144 * (12374 + 19683 * t) := by unfold gateB; omega
        have := q_of_sparse_below hSB hB lt below
        simpa only [val, gateB] using this
  simpa only [val] using key

/-! ## The residual after removing that class -/

/-- What is left of `Residual4` once the height-11 class with sparse gates is removed. -/
def Residual11 (B : ℕ) : Prop := TriplingFullHorizonResidual.Residual4 B ∧ ¬ Class11 B

/-- The complement is covered: outside `Residual4` by the landed full-horizon step, and inside it
by `height11_stepOn`. -/
theorem off_residual11 : OneFamilyResidual.StepOn (fun c => ¬ Residual11 c) := by
  intro P hp B pB hS hoff below
  by_cases h4 : TriplingFullHorizonResidual.Residual4 B
  · have hC : Class11 B := by
      by_contra hn
      exact hoff ⟨h4, hn⟩
    exact height11_stepOn P hp B pB hS hC below
  · exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS h4 below

/-- **The combined residual statement.** The conjecture is equivalent to Step on
`Residual4 ∩ ¬ Class11`. -/
theorem collatz_iff_stepOn_residual11 :
    (∀ n, 0 < n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual11 :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual11

end CollatzConjecture.OneFamilyStepBridge
