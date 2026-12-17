import Collatz.Community.Ledger.OneFamilyChainEndToEnd

namespace CollatzConjecture.HeightOneSparseRefinementRank
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests Function

/-- The actual original Sparse wallet cannot buy another member of this prefix.
This holds on both branches of the *helper's* true price, without any retention
or propagation hypothesis on the helper. -/
theorem no_earlier {b c m : ℕ} (live : TriplingMersenneSupport.S b)
    (width : b < m) (same : c ≡ b [MOD m]) : V b ≤ V c := by
  have small : c%m=b%m := same
  rw [Nat.mod_eq_of_lt width] at small
  have le : b≤c := small ▸ Nat.mod_le c m
  have base : V b=b := rank_at_sparse live
  rw [base]
  by_cases cheap : TriplingMersenneSupport.S c
  · rw [show V c=c from rank_at_sparse cheap]
    exact le
  · unfold V rank
    change ¬ sparse Nat.size TriplingMersenneSupport.paperRequests c = true at cheap
    rw [ite_eq_right cheap]
    omega

theorem no_original_helper {b d : ℕ} (live : TriplingMersenneSupport.S b) (deep : b < 2^d) :
    ¬ ∃ c, 0 < c ∧ c%9=1 ∧ V c < V b ∧ c ≡ b [MOD 2^d] := by
  rintro ⟨c,_,_,lt,res⟩
  exact (Nat.not_lt.mpr (no_earlier live deep res)) lt

private theorem cycle : ∀ n : ℕ, (shortcutStep^[n] 1=1 ∧ shortcutStep^[n] 2=2) ∨
    (shortcutStep^[n] 1=2 ∧ shortcutStep^[n] 2=1)
  | 0 => Or.inl ⟨rfl,rfl⟩
  | n+1 => by
    simp only [Function.iterate_succ_apply']
    rcases cycle n with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inr ⟨by rw [a]; decide,by rw [b]; decide⟩
    · exact Or.inl ⟨by rw [a]; decide,by rw [b]; decide⟩

private theorem away (a b k : ℕ) (x : shortcutStep^[k] a=1) (y : shortcutStep^[k] b=2) :
    ∀ n : ℕ, shortcutStep^[n] a ≠ shortcutStep^[n] b := by
  intro n collide
  have equal:=congrArg (shortcutStep^[k]) collide
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm k n,
      Function.iterate_add_apply,Function.iterate_add_apply,x,y] at equal
  rcases cycle n with ⟨l,r⟩|⟨l,r⟩ <;> omega

/-- Least counterexample to the equal-clock surrogate. The actual adjacent
pair at z=1 already meets with two genuinely different clocks. -/
theorem synchronized_control :
    shortcutStep^[22] 39=shortcutStep^[22] 40 ∧
    (∀ n : ℕ, shortcutStep^[n] 327 ≠ shortcutStep^[n] 328) ∧
    shortcutStep^[91] 327=shortcutStep^[72] 328 :=
  ⟨by decide +kernel,away 327 328 91 (by decide +kernel) (by decide +kernel),by decide +kernel⟩

/-- Sparse row 13765 at parameter 3857. The positive input is authenticated
in the separate original source/Residual4 control archive. -/
theorem sparse13765 :
    (∀ n : ℕ, shortcutStep^[n] 27962610134410 ≠ shortcutStep^[n] 251663491209689) ∧
    shortcutStep^[167] 27962610134410=shortcutStep^[148] 251663491209689 :=
  ⟨away _ _ 167 (by decide +kernel) (by decide +kernel),by decide +kernel⟩

#print axioms no_original_helper
#print axioms synchronized_control
#print axioms sparse13765
end CollatzConjecture.HeightOneSparseRefinementRank
