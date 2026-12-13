import Mathlib.Tactic
namespace CollatzConjecture.OriginalSmallOwnerFilter
def eligible (a m len r s : ℕ) (modular : Bool) :=
  if a+m*(len-1)<(if modular then r%s else r) then true else
  (List.range len).all fun t=>decide ((if modular then True else r≤a+m*t) → (a+m*t)%s≠r%s)
def clear (r s : ℕ) (modular : Bool) :=
  eligible 2098 2304 633 r s modular && eligible (82+288*4775) (288*8192) 3 r s modular
def Small (c : ℕ) := (∃ t<633,c=2098+2304*t) ∨ (∃ t<3,c=82+288*4775+(288*8192)*t)
private theorem excludes' {a m len r s t : ℕ} {modular : Bool} (ok : eligible a m len r s modular=true)
    (small : t<len) (size : if modular then True else r≤a+m*t) :
    (a+m*t)%s≠r%s :=by
  by_cases top : a+m*(len-1)<(if modular then r%s else r)
  · have prev : t≤len-1 :=by omega
    have grow:=Nat.mul_le_mul_left m prev
    have le:=Nat.mod_le (a+m*t) s
    cases modular <;> simp only [Bool.false_eq_true,if_false,if_true] at top size <;> omega
  · rw [eligible,if_neg top] at ok
    exact (of_decide_eq_true (List.all_eq_true.mp ok _ (List.mem_range.mpr small))) size
theorem excludes {r s c : ℕ} {modular : Bool} (ok : clear r s modular=true) (small : Small c)
    (size : if modular then True else r≤c) : c%s≠r%s :=by
  obtain ⟨o,i⟩:=Bool.and_eq_true_iff.mp ok
  rcases small with ⟨t,lt,rfl⟩|⟨t,lt,rfl⟩
  · exact excludes' o lt size
  · exact excludes' i lt size
theorem missing {r s c : ℕ} (ok : clear r s false=true) (small : Small c) (u : ℕ) : c≠r+s*u :=by
  intro e;subst c
  apply excludes ok small (by simp)
  exact Nat.add_mul_mod_self_left ..
end CollatzConjecture.OriginalSmallOwnerFilter
