import Collatz.Ledger.RawExitFirstWindow
import Collatz.Ledger.RoundedEndpointTail

/-! # All-clock ancestry along short-shift progression comparisons -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

/-- A meeting at the same shortcut clock and with the same odd count. -/
def shortcutBalancedAt (s x y : ℕ) : Prop :=
  shortcutStep^[s] x = shortcutStep^[s] y ∧ shortcutOddCount s x = shortcutOddCount s y

theorem shortcutBalancedAt_add_pow_iff (s x y q : ℕ) :
    shortcutBalancedAt s (x + 2^s*q) (y + 2^s*q) ↔ shortcutBalancedAt s x y := by
  unfold shortcutBalancedAt
  rw [shortcutOddCount_add_pow, shortcutOddCount_add_pow, shortcutIterate_add_pow,
    shortcutIterate_add_pow]
  simp only [shortcutSlope_eq_three_pow]
  constructor
  · rintro ⟨he, hc⟩
    rw [hc] at he
    exact ⟨Nat.add_right_cancel he, hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨by rw [he, hc], hc⟩

theorem shortcutBalancedAt_shift_iff_mod (s x d : ℕ) :
    shortcutBalancedAt s x (x+d) ↔
      shortcutBalancedAt s (x%2^s) (x%2^s+d) := by
  have h := shortcutBalancedAt_add_pow_iff s (x%2^s) (x%2^s+d) (x/2^s)
  rw [Nat.mod_add_div, show x%2^s+d+2^s*(x/2^s) = x+d by
    rw [Nat.add_right_comm, Nat.mod_add_div]] at h
  exact h

noncomputable def shortcutBalancedFailureCount (s d : ℕ) : ℕ :=
  ((range (2^s)).filter fun r => ¬shortcutBalancedAt s r (r+d)).card

noncomputable def shortcutProgressionHitCount (z a p J : ℕ) : ℕ :=
  ((range J).filter fun j => shortcutReachesTarget z (a+p*j)).card

private theorem progression_mod_filter_card_le (Q p a L : ℕ) (hQ : 0 < Q)
    (hp : Q.Coprime p) (P : ℕ → Prop) :
    ((range (L*Q)).filter fun j => P ((a+p*j)%Q)).card ≤ L * ((range Q).filter P).card := by
  suffices h : ((range (L*Q)).filter fun j => P ((a+p*j)%Q)).card ≤
      ((range L) ×ˢ (range Q).filter P).card by
    simpa only [card_product, card_range] using h
  apply card_le_card_of_injOn (fun j => (j/Q,(a+p*j)%Q))
  · intro j hj
    obtain ⟨hr, hP⟩ := mem_filter.mp hj
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).2 (mem_range.mp hr)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQ), hP⟩⟩
  · intro i _ j _ he
    have hdiv := congrArg Prod.fst he
    have hmod : a+p*i ≡ a+p*j [MOD Q] := congrArg Prod.snd he
    have hij := (Nat.ModEq.add_left_cancel' a hmod).cancel_left_of_coprime hp
    change i%Q = j%Q at hij
    change i/Q = j/Q at hdiv
    calc
      i = i%Q + Q*(i/Q) := (Nat.mod_add_div _ _).symm
      _ = j%Q + Q*(j/Q) := by rw [hij,hdiv]
      _ = j := Nat.mod_add_div _ _

private theorem progression_earlyHit_card_le (z a p J s : ℕ) (hp : 0 < p) :
    ((range J).filter fun j => ∃ i ≤ s, shortcutStep^[i] (a+p*j) = z).card ≤ 2^(s+1) := by
  apply le_trans _ (shortcut_hit_by_clock_card_le (a+p*J) z s)
  apply card_le_card_of_injOn (fun j => a+p*j)
  · intro j hj
    obtain ⟨hr, hhit⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) hp) _), hhit⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)

/-- A uniform estimate for an unrestricted future visit, on two adjacent
progression windows of the same stride. The only input about synchronization
is the number of failures in one complete residue block. The early-hit loss
is independent of the target, source heights and displacement. -/
theorem shortcut_progression_hitCount_difference_le (s z a d p L : ℕ)
    (hp : 0 < p) (hcop : (2^s).Coprime p) :
    let J := L*2^s
    |(shortcutProgressionHitCount z a p J : ℝ) - shortcutProgressionHitCount z (a+d) p J| ≤
      (L : ℝ) * shortcutBalancedFailureCount s d + (2 : ℝ)^(s+1) := by
  let Q := (2 : ℕ)^s
  let J := L*Q
  let U (j : ℕ) := a+p*j
  let V (j : ℕ) := a+d+p*j
  let Bad := (range J).filter fun j => ¬shortcutBalancedAt s (U j) (V j)
  let A := (range J).filter fun j => shortcutReachesTarget z (U j)
  let B := (range J).filter fun j => shortcutReachesTarget z (V j)
  have hBad : Bad.card ≤ L * shortcutBalancedFailureCount s d := by
    have he (j : ℕ) : V j = U j+d := by dsimp [U,V]; omega
    have hfilter : Bad = (range J).filter (fun j =>
        ¬shortcutBalancedAt s (U j%Q) (U j%Q+d)) := by
      apply Finset.filter_congr
      intro j _
      rw [he]
      exact not_congr (shortcutBalancedAt_shift_iff_mod s (U j) d)
    rw [hfilter]
    have hbase := progression_mod_filter_card_le Q p a L (by dsimp [Q]; positivity) hcop
      (fun r => ¬shortcutBalancedAt s r (r+d))
    unfold shortcutBalancedFailureCount
    convert hbase using 1 <;> first
      | (apply congrArg Finset.card; ext j; simp only [mem_filter, J, U])
      | (apply congrArg (fun S : Finset ℕ => L * S.card); ext r; simp only [mem_filter, Q])
  have hbound {u v : ℕ → ℕ} (h : ∀ j ∈ range J, j ∉ Bad → shortcutBalancedAt s (u j) (v j)) :
      ((range J).filter fun j => shortcutReachesTarget z (u j)).card ≤
        ((range J).filter fun j => shortcutReachesTarget z (v j)).card + Bad.card +
          ((range J).filter fun j => ∃ i ≤ s, shortcutStep^[i] (u j) = z).card := by
    let C := (range J).filter fun j => shortcutReachesTarget z (v j)
    let E := (range J).filter fun j => ∃ i ≤ s, shortcutStep^[i] (u j) = z
    have hsub : (range J).filter (fun j => shortcutReachesTarget z (u j)) ⊆ C ∪ Bad ∪ E := by
      intro j hj
      obtain ⟨hr,i,hi⟩ := mem_filter.mp hj
      by_cases hbad : j ∈ Bad
      · exact mem_union_left _ (mem_union_right _ hbad)
      by_cases hs : i ≤ s
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,i,hs,hi⟩)
      · obtain ⟨he,hk⟩ := h j hr hbad
        have hz := (shortcut_counted_tail_of_common_hit he hk i (by omega)).1
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr,i,hz.symm.trans hi⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hbetter (j : ℕ) (hj : j ∈ range J) (hbad : j ∉ Bad) : shortcutBalancedAt s (U j) (V j) := by
    by_contra h
    exact hbad (mem_filter.mpr ⟨hj,h⟩)
  -- The bound only queries meetings of indices in the source range.
  have hforward : A.card ≤ B.card + Bad.card + 2^(s+1) := by
    apply le_trans (hbound (u := U) (v := V) ?_) (by
      apply Nat.add_le_add_left
      exact progression_earlyHit_card_le z a p J s hp)
    exact hbetter
  have hreverse : B.card ≤ A.card + Bad.card + 2^(s+1) := by
    apply le_trans (hbound (u := V) (v := U) ?_) (by
      apply Nat.add_le_add_left
      exact progression_earlyHit_card_le z (a+d) p J s hp)
    intro j hr hj
    obtain ⟨he,hk⟩ := hbetter j hr hj
    exact ⟨he.symm,hk.symm⟩
  change |(A.card : ℝ) - B.card| ≤ _
  have hf : (A.card : ℝ) ≤ (B.card : ℝ) + Bad.card + (2 : ℝ)^(s+1) := by exact_mod_cast hforward
  have hr : (B.card : ℝ) ≤ (A.card : ℝ) + Bad.card + (2 : ℝ)^(s+1) := by exact_mod_cast hreverse
  have hc : (Bad.card : ℝ) ≤ (L : ℝ) * shortcutBalancedFailureCount s d := by exact_mod_cast hBad
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms shortcutBalancedAt_add_pow_iff
#print axioms shortcutBalancedAt_shift_iff_mod
#print axioms shortcut_progression_hitCount_difference_le

end CollatzConjecture
