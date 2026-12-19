import Collatz.Community.Ledger.TriplingChargedClassRank

/-! A natural rank discounted only on one old-free parent cell.
The least-cost definition is bounded by every displayed valuation witness;
no normalization algorithm or global rank floor is needed for the induction. -/
namespace CollatzConjecture.TriplingSelectiveValuationRank
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

private def CostAt (offset n m : ℕ) : Prop :=
  m=n ∨ ∃ a b q : ℕ, 6≤a ∧ 2≤b ∧ 0<q ∧
    n+offset=2^a*3^b*q ∧ m=(a+2*b)*q

private theorem cost_exists (offset n : ℕ) : ∃ m, CostAt offset n m :=
  ⟨n,Or.inl rfl⟩

noncomputable def cost (offset n : ℕ) : ℕ := by
  classical
  exact Nat.find (cost_exists offset n)

theorem cost_le_self (offset n : ℕ) : cost offset n≤n := by
  classical
  exact Nat.find_min' (cost_exists offset n) (Or.inl rfl)

theorem cost_le_witness {offset n a b q : ℕ}
    (ha : 6≤a) (hb : 2≤b) (hq : 0<q)
    (eqn : n+offset=2^a*3^b*q) : cost offset n≤(a+2*b)*q := by
  classical
  exact Nat.find_min' (cost_exists offset n) (Or.inr ⟨a,b,q,ha,hb,hq,eqn,rfl⟩)

/-- Only physical235 parents in568mod576 are discounted. All other parents
keep their old rank exactly. The class list itself is unchanged. -/
noncomputable def weight (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  if n%576=568 then cost 8 n
  else TriplingChargedClassRank.rank bl n

theorem weight_le_rank (bl : List (ℕ × ℕ)) (n : ℕ) :
    weight bl n≤TriplingChargedClassRank.rank bl n := by
  have base : n≤TriplingChargedClassRank.rank bl n := by
    unfold TriplingChargedClassRank.rank
    split <;> omega
  unfold weight
  split
  · exact (cost_le_self 8 n).trans base
  · exact le_rfl

theorem prices (bl : List (ℕ × ℕ)) : Prices bl (weight bl) := by
  intro x k allowed
  exact (weight_le_rank bl _).trans (TriplingChargedClassRank.prices bl x k allowed)

private theorem free_at_residue {bl : List (ℕ × ℕ)} {n r : ℕ}
    (allowed : permit bl (r,576)=true) (hit : n%576=r) : Free bl n := by
  have h := permit_free allowed (n/576)
  have eqn : value (r,576) (n/576)=n := by
    simpa only [value,hit] using Nat.mod_add_div n 576
  rw [eqn] at h
  exact h

theorem charged_unchanged {bl : List (ℕ × ℕ)}
    (free235 : permit bl (568,576)=true)
    {n : ℕ} (heavy : ¬Free bl n) : weight bl n=152*n := by
  have no235 : n%576≠568 := fun h => heavy (free_at_residue free235 h)
  simp only [weight,if_neg no235]
  exact rank_charged heavy

private theorem witness_div {offset n a b q : ℕ}
    (ha : 6≤a) (hb : 2≤b) (eqn : n+offset=2^a*3^b*q) : 576∣n+offset := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨2^i*3^j*q,?_⟩
  rw [eqn,pow_add,pow_add]
  norm_num
  ring

theorem minus_eight_price {bl : List (ℕ × ℕ)} {n a b q : ℕ}
    (ha : 6≤a) (hb : 2≤b) (hq : 0<q)
    (eqn : n+8=2^a*3^b*q) : weight bl n≤(a+2*b)*q := by
  have h := Nat.mod_eq_zero_of_dvd (witness_div ha hb eqn)
  have hit : n%576=568 := by omega
  rw [weight,if_pos hit]
  exact cost_le_witness ha hb hq eqn

/-- The old literal interval certificate and the same old-Free callback suffice
at the new rank. No premise V(n)>=n is introduced at discounted parents. -/
theorem agreement {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    (free235 : permit bl (568,576)=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ n, 0<n → n%9=1 → Free bl n →
      TriplingAgreementBelowWith (weight bl) P n → (P n ↔ P (9*n-1)))
    {n : ℕ} (pos : 0<n) (adm : n%9=1) : P n ↔ P (9*n-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=weight bl) ?_ pos adm
  intro c pc ac below
  by_cases free : Free bl c
  · exact callback c pc ac free below
  · exact TriplingLowClockRank.charged hp pc
      (charged_unchanged free235 free).ge
      (fun _ pn fee => interval_of ht hp (prices bl) below pn fee)

/-- Full well-founded reduction with exactly the previous class-list callback.
The interval certificate and the open callback remain explicit hypotheses. -/
theorem collatz {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    (free235 : permit bl (568,576)=true)
    (callback : ∀ n, 0<n → n%9=1 → Free bl n →
      TriplingAgreementBelowWith (weight bl) ReachesOne n →
        (ReachesOne n ↔ ReachesOne (9*n-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement ht free235 hp callback hb hb9) n pos

#print axioms minus_eight_price
#print axioms agreement
#print axioms collatz
end CollatzConjecture.TriplingSelectiveValuationRank
