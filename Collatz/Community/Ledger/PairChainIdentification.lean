import Collatz.Community.Ledger.AbstractMDPSoundness

/-!
# Six pair chains for the Shield both-contact problem

Formalizes §1 of findings note n-87d7b1414d. Four lift processes
with increments `A_i * 3^{o_i}`, `A = (729, 9, 6561, 81) =
(3^6, 3^2, 3^8, 3^4)`, initials `s = (10, 91, 21734, 2369)`,
`o = (1, 7, 6, 8)`. For a pair `(i,j)`, with
`σ_ij = log_3 (A_i / A_j)`, `e_ij = o_j - o_i - σ_ij` and
`M_ij = 3^{e_ij} s_i - s_j` (`e ≥ 0`) resp.
`s_i - 3^{-e_ij} s_j` (`e < 0`), merge holds iff `(e,M) = (0,0)`,
which is absorbing for the `(e,M)` chain of
`AbstractMDPSoundness`. Initial states: lower `(2,-1)`, upper
`(-2,413)`, donor sync `(7,136)`, buyer sync `(3,88)`, cross
`(5,61)`, `(5,379)`. A spanning tree of merged pairs forces all
four processes equal, hence lower and upper contact.
-/

namespace CollatzConjecture.PairChainIdentification

open CollatzConjecture.AbstractMDPSoundness

/-- Pair exponent `e = o_j - o_i - σ`. -/
def pairE (oi oj σ : ℤ) : ℤ := oj - oi - σ

/-- Pair difference `M`, cleared of denominators. -/
def pairM (si sj e : ℤ) : ℤ :=
  if 0 ≤ e then 3 ^ e.toNat * si - sj else si - 3 ^ (-e).toNat * sj

/-- Merge of a pair: equal states and equal lift increments,
i.e. `si = sj` and `oj - oi = σ`. -/
def Merged (si sj oi oj σ : ℤ) : Prop := si = sj ∧ oj - oi = σ

/-- Merge iff `(e, M) = (0, 0)`. -/
theorem merged_iff (si sj oi oj σ : ℤ) :
    Merged si sj oi oj σ ↔
      pairE oi oj σ = 0 ∧ pairM si sj (pairE oi oj σ) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have he : pairE oi oj σ = 0 := by unfold pairE; omega
    refine ⟨he, ?_⟩
    unfold pairM
    rw [he]
    simp [h1]
  · rintro ⟨he, hM⟩
    have hσ : oj - oi = σ := by unfold pairE at he; omega
    refine ⟨?_, hσ⟩
    unfold pairM at hM
    rw [he] at hM
    simp at hM
    omega

/-- `(0,0)` is absorbing for the `(e,M)` chain, for either coin. -/
theorem absorbing (p : ℕ) (hp : p = 0 ∨ p = 1) :
    stepE 0 0 p = 0 ∧ stepM 0 0 p = 0 := by
  unfold stepE stepM
  rcases hp with rfl | rfl <;> norm_num

/-- Parity: `p_i xor p_j = M mod 2` in the form: the two lift
parities agree iff `M` is even, when lifts are
`L_i = si + b * A_i * 3^{oi}`, `L_j = sj + b * A_j * 3^{oj}` with
equal increments `A_i * 3^{oi} = A_j * 3^{oj}` at `e = 0`... in
general the cleared numerator parity statement: for `e ≥ 0`,
`M % 2 = (si + sj) % 2`. -/
theorem pairM_mod_two_nonneg (si sj : ℤ) {e : ℤ} (he : 0 ≤ e) :
    pairM si sj e % 2 = (si + sj) % 2 := by
  unfold pairM
  rw [if_pos he]
  obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ e.toNat) :=
    Odd.pow ⟨1, by norm_num⟩
  rw [hk, show (2 * k + 1) * si - sj = (si + sj) + 2 * (k * si - sj) by ring]
  omega

theorem pairM_mod_two_neg (si sj : ℤ) {e : ℤ} (he : ¬0 ≤ e) :
    pairM si sj e % 2 = (si + sj) % 2 := by
  unfold pairM
  rw [if_neg he]
  obtain ⟨k, hk⟩ : Odd ((3 : ℤ) ^ (-e).toNat) :=
    Odd.pow ⟨1, by norm_num⟩
  rw [hk, show si - (2 * k + 1) * sj = (si + sj) - 2 * ((k + 1) * sj) by ring]
  omega

/-- The six initial pair states. Processes in order
`(x, y, xu, yu)`, `s = (10, 91, 21734, 2369)`, `o = (1, 7, 6, 8)`,
`log_3 A = (6, 2, 8, 4)`, `σ_ij = log_3 A_i - log_3 A_j`. -/
theorem initial_lower :
    pairE 1 7 (6 - 2) = 2 ∧ pairM 10 91 (pairE 1 7 (6 - 2)) = -1 := by
  unfold pairE pairM; norm_num

theorem initial_upper :
    pairE 6 8 (8 - 4) = -2 ∧ pairM 21734 2369 (pairE 6 8 (8 - 4)) = 413 := by
  unfold pairE pairM; norm_num

theorem initial_donor_sync :
    pairE 1 6 (6 - 8) = 7 ∧ pairM 10 21734 (pairE 1 6 (6 - 8)) = 136 := by
  unfold pairE pairM; norm_num

theorem initial_buyer_sync :
    pairE 7 8 (2 - 4) = 3 ∧ pairM 91 2369 (pairE 7 8 (2 - 4)) = 88 := by
  unfold pairE pairM; norm_num

theorem initial_cross_xyu :
    pairE 1 8 (6 - 4) = 5 ∧ pairM 10 2369 (pairE 1 8 (6 - 4)) = 61 := by
  unfold pairE pairM; norm_num

theorem initial_cross_yxu :
    pairE 7 6 (2 - 8) = 5 ∧ pairM 91 21734 (pairE 7 6 (2 - 8)) = 379 := by
  unfold pairE pairM; norm_num

/-- Spanning-tree sufficiency: if donor sync (`x = xu`), buyer
sync (`y = yu`) and lower contact (`x = y`) all hold, then upper
contact (`xu = yu`) holds; all four states are equal. Any
spanning tree of the six pairs gives the same conclusion by
transitivity of equality. -/
theorem spanning_tree_contact {x y xu yu : ℤ}
    (h_donor : x = xu) (h_buyer : y = yu) (h_lower : x = y) :
    x = y ∧ xu = yu ∧ x = xu ∧ y = yu := by
  refine ⟨h_lower, ?_, h_donor, h_buyer⟩
  omega

/-- In merge form: merged donor-sync, buyer-sync and lower pairs
imply merged upper pair (state equality part). -/
theorem merged_spanning {x y xu yu : ℤ}
    (h_donor : x = xu) (h_buyer : y = yu) (h_lower : x = y) :
    xu = yu := by omega

end CollatzConjecture.PairChainIdentification
