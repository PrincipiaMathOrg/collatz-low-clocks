import Collatz.Community.Ledger.Row314SmallCycles

namespace CollatzConjecture.Row314IssuerC
open Row314SmallCycles (Valid walk Dip no_dip)
open Row314PositiveFloor (Pool Ticket cheap)
open Row314CriticalOriginal (old L original_buyer)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314OrbitRank (Origin)
open Row314UnitCore (Smaller First)
open Row314FourIntervalCore (clock_label)
open Row314Ray40Price (buyer)
open ThreeHeightSixGateCertificates (Form endpoint value)
open AffineHelperChain (Hop chainOK chain_sound)
open ThreeLowPairRank (Q)
set_option maxRecDepth 95000
set_option maxHeartbeats 54000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {M n b : ℕ}

def xC1 : Form := ⟨7083549724304467820543,10625324586456701730816⟩
def zC1 : Form := ⟨81064793292668927,121597189939003392⟩
def hopsC1 : List Hop := [
  ⟨⟨121694457621910022543683506636082,182541686432865033815525261574144⟩, true, 58, 104⟩]

theorem validC1 : Valid xC1 zC1 24 52 hopsC1 := by decide +kernel

theorem ticketC1_0 (t : ℕ) : Ticket (121694457621910022543683506636082+182541686432865033815525261574144*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inl
  let u := 25790417485112089060398420+38685626227668133590597632*t
  refine ⟨⟨463762,419904⟩,Row314JointCheap.book729_76,.of729_76,
    Row314JointCheap.book729_76[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),u,?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,
      Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (463762+419904*u)%147456=198802%147456
    unfold u
    omega
  change 121694457621910022543683506636082+182541686432865033815525261574144*t=5211442+4718592*u
  unfold u
  ring

theorem branchC1 (inv : Inv P) (t : ℕ) (pool : Pool P M)
    (fit : L*(17*value xC1 t) ≤ M) : Dip P 1 (value xC1 t) := by
  refine walk (k:=1) inv t validC1 (by norm_num [value,xC1,zC1] <;> omega) ?_
  intro h mem
  simp only [hopsC1,List.mem_cons,List.not_mem_nil,or_false] at mem
  subst h
  exact cheap (x:=17*value xC1 t) (c:=(121694457621910022543683506636082+182541686432865033815525261574144*t)) pool (ticketC1_0 t) (by norm_num [value,xC1] <;> omega) fit

theorem place {w : ℕ} (rem : w%9=6) (eq : n+1=2^70*w) :
    n=value xC1 (w/9) := by
  have a : w=6+9*(w/9) := (Nat.mod_add_div w 9).symm.trans
    (congrArg (fun b : ℕ => b+9*(w/9)) rem)
  suffices n+1=value xC1 (w/9)+1 from Nat.add_right_cancel this
  rw [eq]
  conv => lhs; rw [a]
  simp only [xC1,value]
  ring

theorem rule (inv : Inv P) (pool : Pool P M) (fit : L*(17*n) ≤ M)
    (e : n%9=5) (h : 2^70 ∣ n+1) : Dip P 1 n := by
  obtain ⟨w,eq⟩ := h
  have a : (n+1)%9=6 := by rw [Nat.add_mod,e] <;> decide
  rw [eq,Nat.mul_mod,show 2^70%9=7 by decide +kernel] at a
  have rem : w%9=6 := by
    have tab : ∀ u : Fin 9, (7*u.val)%9=6 → u.val=6 := by decide +kernel
    exact tab ⟨w%9,Nat.mod_lt _ (by decide)⟩ a
  rw [place rem eq] at fit ⊢
  exact branchC1 inv _ pool fit

theorem obstruction (q : Origin old b n) (le : L*(17*n) ≤ old b)
    (e : n%9=5) : ¬2^70 ∣ n+1 := by
  intro h
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact no_dip f (Iff.rfl : P n ↔ P n) (show n ≤ 1*n by rw [one_mul]) (rule inv low le e h)

#print axioms branchC1
#print axioms place
#print axioms rule
#print axioms obstruction
end CollatzConjecture.Row314IssuerC
