import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.HeavyLockShieldWitness
open Row314FootRank (b81_42)
open Row314IndependentOwnOne (replace2187_1460)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
set_option maxRecDepth 36000
set_option maxHeartbeats 2800000

def q (t : ℕ) := 110264380372+66119763456*t
def buyer (t : ℕ) := 82+576*q t
def owner (t : ℕ) := 196025565106+117546246144*t
def idx (t : ℕ) := 525187+314928*t

theorem shape (t : ℕ) :
    buyer t=183944530+120932352*idx t ∧
    owner t=567730+373248*idx t ∧ buyer t%576=82 ∧ owner t%4608=946 := by
  unfold buyer q owner idx
  omega

theorem shield (t : ℕ) : Shield (buyer t) := by
  obtain ⟨g,p,one,six⟩ := shape t
  have old : Row314RebookedFootprints.Shield (buyer t) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b81_42,.of81_42,by decide +kernel,b81_42[28]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change buyer t%120932352=183944530%120932352
    rw [g]; simp
  have edge : Row314CarrySix.Edge (owner t) (buyer t) :=
    ⟨_,_,Row314CarrySix.Book.b81_42,b81_42[28]'(by decide +kernel),
       List.getElem_mem (by decide +kernel),idx t,p,g⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor (owner t) :=
    ⟨six,replace2187_1460,Row314TwoFamilyIndependentOne.Used.breplace2187_1460,
      replace2187_1460[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,rfl⟩
  exact .seed old (Or.inr ⟨owner t,Or.inl cheap,edge⟩)

theorem address {t : ℕ} (deep : 4096 ∣ 940+6561*q t) :
    buyer t%15925248=5283154 := by
  unfold buyer q at *
  omega

private theorem even_lift (a d k : ℕ) (odd : d%2=1) :
    ∃ t z, a+d*t=2^k*z := by
  induction k with
  | zero => exact ⟨0,a,by simp⟩
  | succ k ih =>
    obtain ⟨t,z,eq⟩:=ih
    by_cases even : z%2=0
    · refine ⟨t,z/2,?_⟩
      rw [eq,pow_succ,mul_assoc,show 2*(z/2)=z by omega]
    · refine ⟨t+2^k,(z+d)/2,?_⟩
      calc
        a+d*(t+2^k)=2^k*(z+d) := by rw [Nat.mul_add,←Nat.add_assoc,eq]; ring
        _ =2^(k+1)*((z+d)/2) := by
          rw [pow_succ,mul_assoc,show 2*((z+d)/2)=z+d by omega]

theorem locks (depth floor : ℕ) : ∃ t, floor≤t ∧ 2^depth ∣ 940+6561*q t := by
  obtain ⟨u,z,eq⟩ := even_lift
    (1412977733636+847288609443*floor) 847288609443 depth (by decide +kernel)
  refine ⟨floor+u,by omega,512*z,?_⟩
  have lift : 940+6561*q (floor+u)=512*(1412977733636+847288609443*floor+847288609443*u) := by unfold q; omega
  rw [lift,eq]
  ring

#print axioms shield
#print axioms address
#print axioms locks
end CollatzConjecture.HeavyLockShieldWitness
