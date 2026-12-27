import Collatz.Community.Ledger.Profile214GapThreeTower

/-! A parametric meeting family for the gap-three tower pair.
If `3^(h+8) w + 63 = 2^(K+5) q` with `K ≥ 1` and `q ≡ 3^K (mod 4)`, the arms of `B` and
`9B-1` meet at clock `h+20+K` (input-dependent). After the tower exits (clock `13+h`) the arms
are `27u-1`, `u-1` (`u = 3^(h+5) w`); five more steps make them the adjacent pair
`2^K q - 2`, `2^K q - 1`, which `adjacent_merge` joins after `K+2` steps (the -1 ladder).

Main theorem: `ladder_meet` (with helpers `lower5`, `upper5`).

Credits: landed `Profile214GapThreeTower` (`parent`, `exits`) and `AdjacentMergeRow18717`
(`step_even`, `step_odd`, `adjacent_merge`).

Connection to Collatz: this is a partial result, not a proof of the conjecture. A meeting of the two arms of `B` and `9B-1` gives the callback `P B <-> P (9B-1)` for the gap-three family, one ingredient of the sparse-Below step of the `noDivergentOrbit` / `noNontrivialCycle` chain; it covers only the stated residue condition `q = 3^K mod 4`.
-/

namespace CollatzConjecture.GapThreeLadderMeet
open Function
open CollatzConjecture.Profile214GapThreeTower (parent exits)
open CollatzConjecture.AdjacentMergeRow18717 (step_even step_odd adjacent_merge)

private theorem extend {i j x y z : ℕ} (l : shortcutStep^[i] x=y)
    (r : shortcutStep^[j] y=z) : shortcutStep^[i+j] x=z := by
  rw [Nat.add_comm i j,iterate_add_apply,l,r]

theorem lower5 (A : ℕ) : shortcutStep^[5] (32*A) = A := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (32*A))))) = A
  rw [show 32*A = 2*(2*(2*(2*(2*A)))) by ring, step_even, step_even, step_even, step_even,
    step_even]

theorem upper5 (m : ℕ) : shortcutStep^[5] (18+32*m) = 17+27*m := by
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (18+32*m))))) = _
  rw [show 18+32*m = 2*(9+16*m) by ring, step_even, show 9+16*m = 2*(4+8*m)+1 by ring, step_odd,
    show 3*(4+8*m)+2 = 2*(7+12*m) by ring, step_even, show 7+12*m = 2*(3+6*m)+1 by ring,
    step_odd, show 3*(3+6*m)+2 = 2*(5+9*m)+1 by ring, step_odd]
  ring

set_option maxHeartbeats 400000 in
/-- **Parametric gap-three meeting.** Clock `h+20+K`, `K = v₂(3^(h+8) w + 63) - 5`. -/
theorem ladder_meet {h k w K q : ℕ} (phase : 4+27*k = 2^(h+9)*w) (hK : 1 ≤ K)
    (hy : 3^(h+8)*w + 63 = 2^(K+5)*q) (hq : q % 4 = 3^K % 4) :
    shortcutStep^[h+20+K] (parent k) = shortcutStep^[h+20+K] (9*parent k - 1) := by
  have hc : h+20+K = (K+2)+(13+h+5) := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = 3^(h+5)*w := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = 2^K*q := ⟨_, rfl⟩
  have e27 : 3^(h+8)*w = 27*u := by
    rw [hu, show h+8 = (h+5)+3 by omega, pow_add]; ring
  have e32 : 2^(K+5)*q = 32*Q := by rw [hQd, pow_add]; ring
  have hy' : 27*u + 63 = 32*Q := by rw [← e27, ← e32]; exact hy
  obtain ⟨m, hm⟩ : ∃ m, u = 19 + 32*m := ⟨u/32, by clear hu hQd e27 e32 hy phase; omega⟩
  have hQm : Q = 18 + 27*m := by clear hu hQd e27 e32 hy phase; omega
  have lowv : 3^(h+8)*w - 1 = 32*(16+27*m) := by rw [e27, hm]; omega
  have upv : 3^(h+5)*w - 1 = 18+32*m := by rw [← hu, hm]; omega
  have qa : 2^K*q - 2 = 16+27*m := by rw [← hQd, hQm]; omega
  have qb : 2^K*q - 1 = 17+27*m := by rw [← hQd, hQm]; omega
  have M := adjacent_merge K q hK hq
  rw [qa, qb] at M
  obtain ⟨lo, hi⟩ := exits phase
  change shortcutStep^[13+h] (parent k) = 3^(h+8)*w-1 at lo
  change shortcutStep^[13+h] (9*parent k-1) = 3^(h+5)*w-1 at hi
  rw [lowv] at lo
  rw [upv] at hi
  have L : shortcutStep^[13+h+5] (parent k) = 16+27*m := extend lo (lower5 _)
  have U : shortcutStep^[13+h+5] (9*parent k-1) = 17+27*m := extend hi (upper5 m)
  calc shortcutStep^[h+20+K] (parent k)
      = shortcutStep^[K+2] (shortcutStep^[13+h+5] (parent k)) := by rw [hc, iterate_add_apply shortcutStep (K+2) (13+h+5)]
    _ = shortcutStep^[K+2] (16+27*m) := by rw [L]
    _ = shortcutStep^[K+2] (17+27*m) := M
    _ = shortcutStep^[K+2] (shortcutStep^[13+h+5] (9*parent k-1)) := by rw [U]
    _ = shortcutStep^[h+20+K] (9*parent k-1) := by rw [hc, iterate_add_apply shortcutStep (K+2) (13+h+5)]

#print axioms ladder_meet

end CollatzConjecture.GapThreeLadderMeet
