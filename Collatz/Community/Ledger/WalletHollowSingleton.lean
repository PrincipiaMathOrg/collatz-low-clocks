import Collatz.Community.Ledger.WalletHollowSets
namespace CollatzConjecture.WalletHollowSets
theorem Hollow.singleton (a : ℕ) : Hollow (fun x => x=a) :=by
  intro d r
  let P:=2^d
  let s:=r%P
  have pos : 0<P := Nat.two_pow_pos d
  have tiny : s<P := Nat.mod_lt _ pos
  have next : 2^(d+1)=2*P :=by rw [pow_succ];dsimp [P];ring
  have sr : s ≡ r [MOD P] := Nat.mod_modEq _ _
  by_cases h : a ≡ s [MOD 2^(d+1)]
  · refine ⟨d+1,s+P,by omega,(Nat.add_modEq_right.trans sr),?_⟩
    rintro t close rfl
    have both : s ≡ s+P [MOD 2^(d+1)] := h.symm.trans close
    rw [next] at both
    change s%(2*P)=(s+P)%(2*P) at both
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at both
    omega
  · exact ⟨d+1,s,by omega,sr,fun t close eq => h (eq ▸ close)⟩

theorem Hollow.image_any {E : ℕ → Prop} (h : Hollow E) (a b : ℕ) :
    Hollow (fun x => ∃ t,E t ∧ x=a+b*t) :=by
  cases b with
  | zero =>
    apply (Hollow.singleton a).subset
    rintro x ⟨t,_,rfl⟩;simp
  | succ b => exact h.image a (b+1) (Nat.succ_pos _)
#print axioms Hollow.image_any
end CollatzConjecture.WalletHollowSets
