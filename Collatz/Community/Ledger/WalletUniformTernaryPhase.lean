import Collatz.Community.Ledger.WalletTernaryPower
namespace CollatzConjecture.WalletUniformTernaryPhase
theorem bound (k A H : ℕ) (au : k=0 ∨ ¬3∣A) :
    ∃ E,∀ y,¬3∣y → ∃ e,H≤e ∧ e≤E ∧ 2^e*y ≡ A [MOD 3^k] :=by
  classical
  by_cases zero : k=0
  · subst k
    exact ⟨H,fun _ _=>⟨H,le_rfl,le_rfl,by simp [Nat.ModEq,Nat.mod_one]⟩⟩
  have ps : 0<3^k :=by positivity
  have div : 3∣3^k :=dvd_pow_self _ zero
  have pick (r : Fin (3^k)) : ∃ e,¬3∣r.val → H≤e ∧ 2^e*r.val ≡ A [MOD 3^k] :=by
    by_cases u : 3∣r.val
    · exact ⟨0,fun no=>False.elim (no u)⟩
    obtain ⟨e,big,hit⟩:=WalletTernaryPower.scaled k A r.val H au u
    exact ⟨e,fun _=>⟨big,hit⟩⟩
  choose phase stamp using pick
  refine ⟨∑ r,phase r,?_⟩
  intro y yu
  let r : Fin (3^k):=⟨y%3^k,Nat.mod_lt _ ps⟩
  have cong : y ≡ r.val [MOD 3^k] :=by simp [r,Nat.ModEq]
  have unit : ¬3∣r.val :=by
    intro bad
    apply yu
    have h:=cong.of_dvd div
    exact (h.dvd_iff (dvd_refl 3)).mpr bad
  obtain ⟨big,h⟩:=stamp r unit
  exact ⟨phase r,big,Finset.single_le_sum (f:=phase) (fun _ _=>Nat.zero_le _) (Finset.mem_univ r),
    (cong.mul_left _).trans h⟩
#print axioms bound
end CollatzConjecture.WalletUniformTernaryPhase
