import Collatz.Community.Ledger.ThreeRow314Height41FarShell

/-! # Row 314, height 41 (odd), every shell `V >= 7`, both halves: the callback is one tower jump.
Under the original-rank Below, the five V-independent far-shell helpers of the landed
`ThreeRow314Height41FarShell` give `Q(B) <-> [P(3^(V-1) w - 1) <-> P(3^V w - 1)]`; on the near half
`3^V w = 3 mod 4` this is the crest link `P(e) <-> P(9e+2)`, `4e + 1 = 3^(V-1) w`.

Main theorems: `q314_a41_shell_iff` (the callback `Q(B)` is equivalent to the tower-jump link
at the shell) and `q314_a41_of_towerJump` (a `TowerJump 6 P` hypothesis closes row 314 at height 41).

Credits: builds on the landed `ThreeRow314Height41FarShell` (V-independent far-shell helpers) and
its imports `ThreeRow314Height22FarShell`, `TriplingNineStackedThree`, `ThreeGradeLadder`,
`ThreeOriginalPrices`.

Connection to Collatz: this is a partial, conditional step, not a proof of the conjecture. It reduces one row/height of the `noDivergentOrbit` / `noNontrivialCycle` chain (the sparse-Below callback for row 314, height 41) to the tower-jump property `TowerJump 6 P`, which is itself not proved here; unconditionally it only rewrites the callback as a tower-jump link.
-/

namespace CollatzConjecture.TowerA41
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices

def TowerJump (G : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ g w : ℕ, G ≤ g → 1 ≤ w → (P (3^g*w - 1) ↔ P (3^(g+1)*w - 1))

section Rows
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

set_option maxHeartbeats 800000 in
/-- **Row 314, height 41, every shell `V ≥ 7`, both halves**: under the original-rank Below the
callback is the single tower jump `P (3^(V-1) w - 1) ↔ P (3^V w - 1)`. -/
theorem q314_a41_shell_iff (k n V w : ℕ) (h : 46 + 162*k = 2^41*n) (hV : 7 ≤ V)
    (hs : 3^22*n + 1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    (P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1)) ↔ (P (3^(V-1)*w - 1) ↔ P (3^V*w - 1)) := by
  obtain ⟨u, rfl⟩ : ∃ u, V = u + 7 := ⟨V - 7, by omega⟩
  have e1 : P (2^u*(729*w) - 1) ↔ P (3^(u+7-1)*w - 1) := by
    rw [ThreeRow314Height22FarShell.esc_iff hp u (729*w) (by omega),
      show 3^u*(729*w) = 3^(u+7-1)*w by rw [show u + 7 - 1 = u + 6 by omega]; ring]
  have e3 : P (2^u*(2187*w) - 1) ↔ P (3^(u+7)*w - 1) := by
    rw [ThreeRow314Height22FarShell.esc_iff hp u (2187*w) (by omega),
      show 3^u*(2187*w) = 3^(u+7)*w by ring]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^u*w := ⟨_, rfl⟩
  have e1' : P (729*Y - 1) ↔ P (3^(u+7-1)*w - 1) := by
    rw [hY, show 729*(2^u*w) = 2^u*(729*w) by ring]; exact e1
  have e3' : P (2187*Y - 1) ↔ P (3^(u+7)*w - 1) := by
    rw [hY, show 2187*(2^u*w) = 2^u*(2187*w) by ring]; exact e3
  clear e1 e3
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^u*w) = 2^(u+7)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, hnz, hYz, hkz⟩ := ThreeRow314Height41FarShell.coords k n Y h' hs'
  clear h hs hY hs' h'
  have bB : Bottom (82 + 288*k) := by unfold Bottom; omega
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have b1 := buy (1647557090243092 + 2533274790395904*z) (by unfold Bottom; omega) (by omega)
    (by omega) (by omega)
  have b2 := buy (804471235444 + 1236950581248*z) (by unfold Bottom; omega) (by omega)
    (by omega) (by omega)
  have b3 := buy (24075660509125723 + 2^17*3^24*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  have b4 := buy (22545474495971410 + 2^28*3^17*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  have b5 := buy (25363658807967835 + 2^25*3^19*z) (by unfold Bottom; norm_num <;> omega)
    (by positivity) (by norm_num <;> omega) (by norm_num <;> omega)
  obtain ⟨aB, aU, aH1, aU1, aH2, aU2, aH3, aU3, aH4, aU4, aH5, aU5⟩ :=
    ThreeRow314Height41FarShell.arms hp z
  have j3a : P (1205142277529708 + 3^32*z) ↔ P (729*Y - 1) := by
    rw [hYz]; exact Iff.of_eq (congrArg P (by norm_num <;> omega))
  have j3b : P (3615426832589126 + 3^33*z) ↔ P (2187*Y - 1) := by
    rw [hYz]; exact Iff.of_eq (congrArg P (by norm_num <;> omega))
  rw [hkz]
  have L : P (26360913443888242 + 40532396646334464*z) ↔ P (3^(u+7-1)*w - 1) :=
    aB.trans (aU1.symm.trans (b1.symm.trans (aH1.trans (aU2.symm.trans (b2.symm.trans
      ((aH2.trans j3a).trans e1'))))))
  have U : P (2187*Y - 1) ↔ P (9*(26360913443888242 + 40532396646334464*z) - 1) :=
    (aU3.trans j3b).symm.trans (b3.symm.trans (aH3.trans (aH4.symm.trans (b4.trans
      (aU4.trans (aH5.symm.trans (b5.trans (aU5.trans aU.symm))))))))
  have U' : P (9*(26360913443888242 + 40532396646334464*z) - 1) ↔ P (3^(u+7)*w - 1) :=
    U.symm.trans e3'
  exact ⟨fun hq => L.symm.trans (hq.trans U'), fun hr => L.trans (hr.trans U'.symm)⟩

/-- Row 314, height 41, every shell `V ≥ 7` (near half included): the callback from `TowerJump 6`. -/
theorem q314_a41_of_towerJump (t : TowerJump 6 P) (k n V w : ℕ) (h : 46 + 162*k = 2^41*n)
    (hV : 7 ≤ V) (hs : 3^22*n + 1 = 2^V*w) (w1 : 1 ≤ w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  refine (q314_a41_shell_iff hp k n V w h hV hs w1 below).mpr ?_
  have j := t (V-1) w (by omega) w1
  rwa [show V - 1 + 1 = V by omega] at j

end Rows

#print axioms q314_a41_shell_iff
#print axioms q314_a41_of_towerJump

end CollatzConjecture.TowerA41
