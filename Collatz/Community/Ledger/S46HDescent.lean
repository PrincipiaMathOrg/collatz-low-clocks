import Collatz.Community.Ledger.S46CoverHLeastMember

/-!
# S46: cover `H` together with class descent at `B` (n-ac4534c879)

`H ∧ Descent ⇔ ∀ n > 0, Same n 1`, and the per-class form. This is a restatement:
it proves no link of the chain. It builds on the landed least-member form
`coverH_iff_least_member`.
-/

namespace CollatzConjecture.PairedOrbitCover

/-- Every class of `B p` has a positive member below `2^40 * p`. -/
def Descent : Prop := ∀ p, 0 < p → ∃ n, 0 < n ∧ n < 2^40 * p ∧ Same (B p) n

/-- Cover `H` and `Descent` together say exactly that every positive `n` meets `1`. -/
theorem coverH_and_descent_iff :
    ((∀ n, 0 < n → Hit n (n / 2^40 + 1)) ∧ Descent) ↔ ∀ n, 0 < n → Same n 1 := by
  constructor
  · rintro ⟨hH, hD⟩ n hn
    by_contra h1
    classical
    have hex : ∃ m, 0 < m ∧ Same m n := ⟨n, hn, same_refl n⟩
    obtain ⟨hMpos, hMn⟩ := Nat.find_spec hex
    have hMnot1 : ¬ Same (Nat.find hex) 1 := fun h => h1 (same_trans (same_symm hMn) h)
    have hleast : ∀ m, 0 < m → m < Nat.find hex → ¬ Same m (Nat.find hex) := by
      intro m hm hlt hsame
      exact Nat.find_min hex hlt ⟨hm, same_trans hsame hMn⟩
    obtain ⟨p, hp, hple, hsame⟩ :=
      coverH_iff_least_member.mp hH _ hMpos hMnot1 hleast
    obtain ⟨m, hm, hlt, hBm⟩ := hD p hp
    exact hleast m hm (lt_of_lt_of_le hlt hple)
      (same_trans (same_symm hBm) (same_trans (same_B hp) hsame))
  · intro h
    refine ⟨fun n hn => Or.inl (h n hn), fun p hp => ?_⟩
    have h63 : (2 : ℕ)^63 ≤ 2^63 * p := Nat.le_mul_of_pos_right _ hp
    have h5 : (5 : ℕ) < 2^63 := by norm_num
    have hBpos : 0 < B p := by
      show 0 < 2^63 * p - 5
      exact Nat.sub_pos_of_lt (lt_of_lt_of_le h5 h63)
    have h1lt : 1 < 2^40 * p :=
      lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2^40) (Nat.le_mul_of_pos_right _ hp)
    exact ⟨1, Nat.one_pos, h1lt, h (B p) hBpos⟩

/-- For the least member `M` of a class not containing `1`: `H` holds at `M` exactly when
some `B p` in the class has no positive class member below `2^40 * p`. -/
theorem class_dichotomy {M : ℕ} (hM : 0 < M) (h1 : ¬ Same M 1)
    (least : ∀ m, 0 < m → m < M → ¬ Same m M) :
    Hit M (M / 2^40 + 1) ↔
      ∃ p, 0 < p ∧ Same (B p) M ∧ ∀ n, 0 < n → n < 2^40 * p → ¬ Same (B p) n := by
  have hpos : (0 : ℕ) < 2^40 := by positivity
  constructor
  · rintro (h | ⟨p, hp, hplt, hsame⟩)
    · exact absurd h h1
    · have hple : p * 2^40 ≤ M :=
        (Nat.le_div_iff_mul_le hpos).mp (Nat.le_of_lt_succ hplt)
      rw [Nat.mul_comm] at hple
      refine ⟨p, hp, same_symm hsame, fun n hn hlt hBn => ?_⟩
      exact least n hn (lt_of_lt_of_le hlt hple)
        (same_trans (same_symm hBn) (same_symm hsame))
  · rintro ⟨p, hp, hBM, hmin⟩
    have hple : 2^40 * p ≤ M := Nat.le_of_not_lt fun hlt => hmin M hM hlt hBM
    rw [Nat.mul_comm] at hple
    exact Or.inr ⟨p, hp, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr hple),
      same_symm hBM⟩

end CollatzConjecture.PairedOrbitCover
