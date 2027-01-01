import Collatz.Community.Ledger.OneFamilySparseCharacterTower
import Collatz.Community.Ledger.OneFamilySparseCharacterResidue

namespace CollatzConjecture.OneFamilySparseCharacterTower

open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

def Member (k v : ℕ) : Prop := ∃ t u s, v=1+3*t ∧ Phase k t u s

private theorem digit {m : ℕ} (hm : 0 < m) (t : ℕ) :
    (1+3*t)%(3*m)=1+3*(t%m) := by
  have expansion : 1+3*t=(1+3*(t%m))+(3*m)*(t/m) := by
    calc
      1+3*t=1+3*(t%m+m*(t/m)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have small : 1+3*(t%m)<3*m := by have := Nat.mod_lt t hm;omega
  rw [expansion,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem parameter_class (k : ℕ) : ∃ r<3^(k+25), ∀ v,
    Member k v ↔ v%3^(k+25)=r := by
  obtain ⟨a,ha,law⟩ := pure_class k
  let m := 3^(k+24)
  have mp : 0 < m := Nat.pow_pos (by decide)
  have scale : 3^(k+25)=3*m := by
    dsimp [m]
    rw [show k+25=(k+24)+1 by omega,pow_succ,Nat.mul_comm]
  change a < m at ha
  refine ⟨1+3*a,by rw [scale];omega,fun v => ⟨?_,?_⟩⟩
  · rintro ⟨t,u,s,rfl,hp⟩
    rw [scale,digit mp,show t%m=a from (law t).mp ⟨u,s,hp⟩]
  · intro hv
    rw [scale] at hv
    let t := a+m*(v/(3*m))
    have ht : t%m=a := by dsimp [t];rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    obtain ⟨u,s,hp⟩ := (law t).mpr ht
    refine ⟨t,u,s,?_,hp⟩
    calc
      v=v%(3*m)+(3*m)*(v/(3*m)) := (Nat.mod_add_div _ _).symm
      _=1+3*t := by rw [hv];dsimp [t];ring

theorem all_cofactors {k : ℕ} (hk : 67≤k) : ∃ r<3^(k+25),
    (∀ v, Member k v ↔ v%3^(k+25)=r) ∧
    ∀ v, v%3^(k+25)=r → ∀ P : ℕ → Prop,
      (∀ n,P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith V P (10+144*v) → Q P (10+144*v) := by
  obtain ⟨r,hr,law⟩ := parameter_class k
  refine ⟨r,hr,law,?_⟩
  intro v hv P inv below
  obtain ⟨t,u,s,rfl,hp⟩ := (law v).mpr hv
  have hb : 10+144*(1+3*t)=buyer t := by unfold buyer;omega
  rw [hb] at below ⊢
  exact (paid inv hk hp below).2

end CollatzConjecture.OneFamilySparseCharacterTower
