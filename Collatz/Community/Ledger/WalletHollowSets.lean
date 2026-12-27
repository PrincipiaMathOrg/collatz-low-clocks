import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic
namespace CollatzConjecture.WalletHollowSets

/-- Every dyadic residue contains an entire smaller residue disjoint from E. -/
def Hollow (E : ℕ → Prop) : Prop :=
  ∀ d r, ∃ e s, d ≤ e ∧ s ≡ r [MOD 2^d] ∧ ∀ t, t ≡ s [MOD 2^e] → ¬E t

theorem Hollow.subset {E F : ℕ → Prop} (h : Hollow E) (sub : ∀ t,F t → E t) : Hollow F :=by
  intro d r
  obtain ⟨e,s,de,sr,free⟩ := h d r
  exact ⟨e,s,de,sr,fun t close hit => free t close (sub t hit)⟩

theorem Hollow.union {E F : ℕ → Prop} (h : Hollow E) (g : Hollow F) :
    Hollow (fun t => E t ∨ F t) :=by
  intro d r
  obtain ⟨e,s,de,sr,free⟩ := h d r
  obtain ⟨f,v,ef,vs,more⟩ := g e s
  exact ⟨f,v,de.trans ef,(vs.of_dvd (pow_dvd_pow 2 de)).trans sr,fun t close hit =>
    hit.elim (free t ((close.of_dvd (pow_dvd_pow 2 ef)).trans vs)) (more t close)⟩

theorem Hollow.finite {α : Type*} (l : List α) (E : α → ℕ → Prop)
    (h : ∀ i ∈ l,Hollow (E i)) : Hollow (fun t => ∃ i ∈ l,E i t) :=by
  induction l with
  | nil => intro d r; exact ⟨d,r,le_rfl,.rfl,by simp⟩
  | cons a l ih =>
    apply ((h _ List.mem_cons_self).union (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))).subset
    simpa

theorem Hollow.image {E : ℕ → Prop} (h : Hollow E) (a b : ℕ) (bp : 0 < b) :
    Hollow (fun x => ∃ t,E t ∧ x=a+b*t) :=by
  obtain ⟨v,o,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd bp.ne'
  intro d r
  by_cases live : ∃ u,a+2^v*o*u ≡ r [MOD 2^d]
  · obtain ⟨u,ur⟩ := live
    obtain ⟨e,s,de,su,free⟩ := h d u
    refine ⟨v+e,a+2^v*o*s,by omega,((su.mul_left _).add_left _).trans ur,?_⟩
    rintro x hx ⟨t,hit,rfl⟩
    have raw := Nat.ModEq.add_left_cancel' a hx
    rw [pow_add,mul_assoc,mul_assoc] at raw
    have slim := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos v).ne' raw
    exact free t (Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).symm.pow_left e) slim) hit
  · refine ⟨d,r,le_rfl,.rfl,?_⟩
    rintro x hx ⟨t,_,rfl⟩
    exact live ⟨t,hx⟩

theorem Hollow.preimage {E : ℕ → Prop} (h : Hollow E) (a b : ℕ) (bp : 0 < b) :
    Hollow (fun t => E (a+b*t)) :=by
  obtain ⟨v,o,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd bp.ne'
  intro d r
  let c := a+2^v*o*r
  let P := 2^(v+d)
  obtain ⟨e,s,big,sc,free⟩ := h (v+d) c
  let M := 2^e
  let u := s+M*(c+1)
  have pos : 0<M := Nat.two_pow_pos _
  have high : c ≤ u :=by
    have hh := Nat.mul_le_mul_right (c+1) (show 1 ≤ M from pos)
    dsimp [u];omega
  have us : u ≡ s [MOD M] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have uc : u ≡ c [MOD P] := (us.of_dvd (pow_dvd_pow 2 big)).trans sc
  obtain ⟨A,div⟩ := (Nat.modEq_iff_dvd' high).mp uc.symm
  obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_of_coprime A ((Nat.coprime_two_right.mpr odd).pow_right e) pos.ne'
  have lift : a+2^v*o*(r+2^d*x) ≡ s [MOD M] :=by
    have sh : a+2^v*o*(r+2^d*x)=c+P*(o*x) :=by dsimp [c,P];rw [pow_add];ring
    rw [sh]
    have work : o*x ≡ A [MOD M] := hx
    have same : c+P*A=u :=by omega
    exact ((work.mul_left P).add_left c).trans (same ▸ us)
  refine ⟨e,r+2^d*x,by omega,Nat.add_modulus_mul_modEq_iff.mpr .rfl,?_⟩
  intro t close
  exact free _ (((close.mul_left _).add_left _).trans lift)

#print axioms Hollow.finite
#print axioms Hollow.image
#print axioms Hollow.preimage
end CollatzConjecture.WalletHollowSets
