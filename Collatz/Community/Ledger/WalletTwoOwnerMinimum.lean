import Collatz.Community.Ledger.WalletConvergentOwners
import Collatz.Community.Ledger.WalletTwoCycleWall
namespace CollatzConjecture.WalletTwoOwnerMinimum
open WalletConvergentOwners (Valid Admits)
open Row314CommonRank (Guard parent)
private theorem guard_of {h : ℕ} (one : ¬64∣46+162*h) (two : ¬128∣56+216*h)
    (three : (3*(82+288*h)-278)%4194304≠0) : Guard h :=by
  intro bad
  rcases bad with a|b|⟨g,w,eq,_⟩
  · exact one a
  · exact two b
  · have small : 4^11∣(3*(82+288*h)-278) :=by
      apply dvd_trans (pow_dvd_pow 4 (show 11≤g+11 by omega))
      exact ⟨w,by change 3*(82+288*h)=278+4^(g+11)*w at eq;omega⟩
    exact three (Nat.mod_eq_zero_of_dvd small)

theorem first : Valid 55 :=
  ⟨guard_of (by decide) (by decide) (by decide),by decide,by decide,WalletTwoCycleWall.first,
    ⟨95,by decide +kernel⟩,⟨94,by decide +kernel⟩⟩

theorem second : Valid 4015 :=
  ⟨guard_of (by decide) (by decide) (by decide),by decide,by decide,WalletTwoCycleWall.sharp,
    ⟨163,by decide +kernel⟩,⟨162,by decide +kernel⟩⟩

theorem single {L s h : ℕ} (lp : 0<L) (valid : Valid h) :
    Admits L s (fun i=>i=h) ↔ parent h ≤ 82*s :=by
  rw [WalletConvergentOwners.attainable (D:=fun i=>i=h) lp ⟨h,rfl⟩ (by rintro _ rfl;exact valid)]
  constructor
  · rintro ⟨M,mp,room,div⟩
    exact (Nat.le_of_dvd mp (div h rfl)).trans room
  · intro room
    exact ⟨parent h,by unfold parent;omega,room,by rintro _ rfl;exact dvd_refl _⟩

theorem pair {L s a b : ℕ} (lp : 0<L) (va : Valid a) (vb : Valid b) :
    Admits L s (fun i=>i=a ∨ i=b) ↔ Nat.lcm (parent a) (parent b) ≤ 82*s :=by
  rw [WalletConvergentOwners.attainable (D:=fun i=>i=a ∨ i=b) lp ⟨a,Or.inl rfl⟩ (by rintro _ (rfl|rfl) <;> assumption)]
  constructor
  · rintro ⟨M,mp,room,div⟩
    exact (Nat.le_of_dvd mp (Nat.lcm_dvd (div a (Or.inl rfl)) (div b (Or.inr rfl)))).trans room
  · intro room
    refine ⟨_,Nat.lcm_pos (by unfold parent;omega) (by unfold parent;omega),room,?_⟩
    rintro i (rfl|rfl)
    · exact Nat.dvd_lcm_left .. 
    · exact Nat.dvd_lcm_right ..

theorem independent {L s : ℕ} (lp : 0<L) :
    (Admits L s (fun i=>i=55) ↔ 195 ≤ s) ∧
    (Admits L s (fun i=>i=4015) ↔ 14103 ≤ s) ∧
    (Admits L s (fun i=>i=55 ∨ i=4015) ↔ 112269712 ≤ s) :=by
  rw [single lp first,single lp second,pair lp first second]
  change (15922≤82*s ↔ _) ∧ (1156402≤82*s ↔ _) ∧ (9206116322≤82*s ↔ _)
  omega
#print axioms independent
end CollatzConjecture.WalletTwoOwnerMinimum
