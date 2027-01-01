import Collatz.Community.Ledger.Row314OriginalWallet

/-!
# No ties and the exact successor rank: the rank layer

Part lean-101012ddbb24, first half of n-9a3acb154c. `W` is any price, `prepaid W` its prepaid
version, `L` the set of protected buyers, and `rank W L` the certified budget rank built on them
(at the actual price and `Live` this is `Row314ResidualBuyerRank.rank`).

`Sep` says that no price, and no protected number, lies strictly between `p - a` and `p` or
strictly between `p` and `p + f`, and that `p` itself is attained only at `b`. From `Sep` alone
the rank has no ties at `b`, the stated gaps, and the successor value `rank b + 1` is
characterised by connectivity at the budgets `p` and `p + 1`.

`Sep` for the actual price is a hypothesis here; it is not proved in this file.
-/

namespace CollatzConjecture.Row314SuccessorRankCore

open Row314CertifiedBudgetRank (Supports budget Discounted)
open Row314FundedBasin (Path)
open private Candidate attained least from Collatz.Community.Ledger.Row314CertifiedBudgetRank

noncomputable abbrev prepaid (W : ℕ → ℕ) : ℕ → ℕ := Row314PrepaidRank.weight W

noncomputable abbrev rank (W : ℕ → ℕ) (L : ℕ → Prop) : ℕ → ℕ :=
  Row314CertifiedBudgetRank.weight (prepaid W) (fun c => ¬L c)

/-- Separation of prices around the budget `p` of the buyer `b`. -/
structure Sep (W : ℕ → ℕ) (L : ℕ → Prop) (b p a f : ℕ) : Prop where
  one : 1 ≤ a
  room : a ≤ p + 1
  eq : ∀ x, W x = p → x = b
  lo : ∀ x, W x < p → W x + a ≤ p
  hi : ∀ x, p < W x → p + f ≤ W x
  slotEq : ∀ x, L x → x = p → x = b
  slotLo : ∀ x, L x → x < p → x + a ≤ p
  slotHi : ∀ x, L x → p < x → p + f ≤ x

variable {W : ℕ → ℕ} {L : ℕ → Prop} {b p a f x : ℕ}

theorem support_iff {k : ℕ} : Supports (prepaid W) x k ↔ Supports W x k :=
  Row314OriginalWallet.supports_iff

/-- A budget can be lowered across an interval that contains no price. -/
theorem shrink {i j : ℕ} (gap : ∀ y, W y < j → W y < i) (s : Supports W x j) :
    Supports W x i :=
  fun P inv below => s P inv (fun y yp yu h => below y yp yu (gap y h))

/-- An even rank is twice the least supporting budget of an unprotected number. -/
theorem even_data (d : Discounted (prepaid W) (fun c => ¬L c) x) :
    ∃ j, rank W L x = 2 * j ∧ ¬L x ∧ Supports W x j ∧ ∀ k, Supports W x k → j ≤ k := by
  classical
  refine ⟨budget (prepaid W) (fun c => ¬L c) x, ?_, d.1, support_iff.mp d.2, ?_⟩
  · show Row314CertifiedBudgetRank.weight (prepaid W) (fun c => ¬L c) x = _
    unfold Row314CertifiedBudgetRank.weight
    exact if_pos d
  · intro k sk
    have cand : Candidate (prepaid W) (fun c => ¬L c) x k := Or.inr ⟨d.1, support_iff.mpr sk⟩
    exact least cand

/-- An odd rank comes from the price itself, or from a protected number at its own size. -/
theorem odd_data (d : ¬Discounted (prepaid W) (fun c => ¬L c) x) :
    ∃ v, rank W L x = 2 * v + 1 ∧ (v = W x ∨ (v = x ∧ L x)) ∧
      (¬L x → ∀ k, Supports W x k → v < k) := by
  classical
  have small : ¬L x → ∀ k, Supports W x k → prepaid W x < k := by
    intro nl k sk
    have sk' : Supports (prepaid W) x k := support_iff.mpr sk
    have cand : Candidate (prepaid W) (fun c => ¬L c) x k := Or.inr ⟨nl, sk'⟩
    have le : budget (prepaid W) (fun c => ¬L c) x ≤ k := least cand
    have att : Candidate (prepaid W) (fun c => ¬L c) x
        (budget (prepaid W) (fun c => ¬L c) x) := attained _ _ _
    rcases att with e | e
    · rcases Nat.lt_or_ge (prepaid W x) k with h | h
      · exact h
      · exfalso
        have same : budget (prepaid W) (fun c => ¬L c) x = k := by omega
        apply d
        refine ⟨nl, ?_⟩
        rw [same]
        exact sk'
    · exact (d ⟨nl, e.2⟩).elim
  refine ⟨prepaid W x, ?_, ?_, small⟩
  · show Row314CertifiedBudgetRank.weight (prepaid W) (fun c => ¬L c) x = _
    unfold Row314CertifiedBudgetRank.weight
    exact if_neg d
  · by_cases pre : x ≤ W x ∧ Row314PrepaidRank.Certificate W x
    · right
      have vx : prepaid W x = x := Row314PrepaidRank.at_prepaid pre.1 pre.2
      refine ⟨vx, ?_⟩
      by_contra nl
      have cert : Supports W x x := pre.2
      have := small nl x cert
      omega
    · left
      show Row314PrepaidRank.weight W x = W x
      unfold Row314PrepaidRank.weight
      exact if_neg pre

theorem rank_buyer (live : L b) (hp : prepaid W b = p) : rank W L b = 2 * p + 1 := by
  rw [← hp]
  exact Row314CertifiedBudgetRank.at_protected (not_not_intro live)

/-- Every smaller rank is smaller by at least `2 a - 1`. -/
theorem gap_below (S : Sep W L b p a f) (live : L b) (hp : prepaid W b = p)
    (h : rank W L x < rank W L b) : rank W L x + (2 * a - 1) ≤ rank W L b := by
  rw [rank_buyer live hp] at h ⊢
  have h1 := S.one
  have h2 := S.room
  by_cases d : Discounted (prepaid W) (fun c => ¬L c) x
  · obtain ⟨j, e, -, s, m⟩ := even_data d
    rw [e] at h ⊢
    have t : j ≤ p + 1 - a := m _ (shrink (fun y hy => by
      have := S.lo y (by omega)
      omega) s)
    omega
  · obtain ⟨v, e, hv, -⟩ := odd_data d
    rw [e] at h ⊢
    have t : v + a ≤ p := by
      rcases hv with hv | ⟨hv, l⟩
      · have := S.lo x (by omega)
        omega
      · have := S.slotLo x l (by omega)
        omega
    omega

/-- **No ties.** Only the buyer itself has its rank. -/
theorem no_ties (S : Sep W L b p a f) (live : L b) (hp : prepaid W b = p) :
    rank W L x = rank W L b ↔ x = b := by
  refine ⟨?_, fun h => by rw [h]⟩
  intro h
  rw [rank_buyer live hp] at h
  by_cases d : Discounted (prepaid W) (fun c => ¬L c) x
  · obtain ⟨j, e, -⟩ := even_data d
    omega
  · obtain ⟨v, e, hv, -⟩ := odd_data d
    rcases hv with hv | ⟨hv, l⟩
    · exact S.eq x (by omega)
    · exact S.slotEq x l (by omega)

/-- Every larger rank is the successor, or larger by at least `2 f`. -/
theorem gap_above (S : Sep W L b p a f) (live : L b) (hp : prepaid W b = p)
    (h : rank W L b < rank W L x) :
    rank W L x = rank W L b + 1 ∨ rank W L b + 2 * f ≤ rank W L x := by
  rw [rank_buyer live hp] at h ⊢
  by_cases d : Discounted (prepaid W) (fun c => ¬L c) x
  · obtain ⟨j, e, -, s, m⟩ := even_data d
    rw [e] at h ⊢
    by_cases far : p + f < j
    · right
      omega
    · left
      have t : j ≤ p + 1 := m _ (shrink (fun y hy => by
        by_contra big
        have := S.hi y (by omega)
        omega) s)
      omega
  · obtain ⟨v, e, hv, -⟩ := odd_data d
    rw [e] at h ⊢
    right
    have t : p + f ≤ v := by
      rcases hv with hv | ⟨hv, l⟩
      · have := S.hi x (by omega)
        omega
      · have := S.slotHi x l (by omega)
        omega
    omega

/-- **Successor rank.** An eligible unprotected number has rank `rank b + 1` exactly when its two
arms are connected at the budget `p + 1` and not at the budget `p`. -/
theorem successor_iff (S : Sep W L b p a f) (live : L b) (hp : prepaid W b = p)
    (xp : 0 < x) (xu : x % 9 = 1) (nl : ¬L x) :
    rank W L x = rank W L b + 1 ↔
      Path W (p + 1) x (9 * x - 1) ∧ ¬Path W p x (9 * x - 1) := by
  rw [rank_buyer live hp, ← Row314FundedBasin.supports_iff_path,
    ← Row314FundedBasin.supports_iff_path]
  constructor
  · intro h
    by_cases d : Discounted (prepaid W) (fun c => ¬L c) x
    · obtain ⟨j, e, -, s, m⟩ := even_data d
      have hj : j = p + 1 := by omega
      subst hj
      refine ⟨s, fun low => ?_⟩
      have := m p low
      omega
    · obtain ⟨v, e, -⟩ := odd_data d
      omega
  · rintro ⟨s, n⟩
    by_cases d : Discounted (prepaid W) (fun c => ¬L c) x
    · obtain ⟨j, e, -, sj, m⟩ := even_data d
      have h1 := m (p + 1) s
      have h2 : ¬j ≤ p := fun le => n (Row314CertifiedBudgetRank.mono sj le)
      omega
    · exfalso
      obtain ⟨v, -, hv, small⟩ := odd_data d
      have h1 := small nl (p + 1) s
      rcases hv with hv | ⟨-, l⟩
      · rcases Nat.lt_or_ge (W x) p with lt | ge
        · exact n (fun P _ below => below x xp xu lt)
        · have same : x = b := S.eq x (by omega)
          exact nl (same ▸ live)
      · exact nl l

end CollatzConjecture.Row314SuccessorRankCore

#print axioms CollatzConjecture.Row314SuccessorRankCore.gap_below
#print axioms CollatzConjecture.Row314SuccessorRankCore.no_ties
#print axioms CollatzConjecture.Row314SuccessorRankCore.gap_above
#print axioms CollatzConjecture.Row314SuccessorRankCore.successor_iff
