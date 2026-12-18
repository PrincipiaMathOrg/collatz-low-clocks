import Collatz.Community.Ledger.Row314SmallCycles

namespace CollatzConjecture.Row314IssuerA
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

def xA1 : Form := ⟨151115727451828646838271,226673591177742970257408⟩
def zA1 : Form := ⟨54043195528445951,81064793292668928⟩
def hopsA1 : List Hop := [
  ⟨⟨124615124604835863084731911784640562,186922686907253794627097867851923456⟩, false, 60, 108⟩,
  ⟨⟨140192015180440345970323400739408178,210288022770660518955485101333413888⟩, false, 105, 111⟩,
  ⟨⟨157716017077995389216613824602458418,236574025616993083824920739000090624⟩, false, 108, 108⟩]

theorem validA1 : Valid xA1 zA1 22 53 hopsA1 := by decide +kernel

theorem ticketA1_0 (t : ℕ) : Ticket (124615124604835863084731911784640562+186922686907253794627097867851923456*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b13824_4274,.b13824_4274Path,
    Row314JointInterior.b13824_4274[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (124615124604835863084731911784640562+186922686907253794627097867851923456*t)%4831838208=11157647410%4831838208
  omega

theorem ticketA1_1 (t : ℕ) : Ticket (140192015180440345970323400739408178+210288022770660518955485101333413888*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_31204,.b41472_31204Path,
    Row314JointInterior.b41472_31204[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (140192015180440345970323400739408178+210288022770660518955485101333413888*t)%603979776=1662404914%603979776
  omega

theorem ticketA1_2 (t : ℕ) : Ticket (157716017077995389216613824602458418+236574025616993083824920739000090624*t) := by
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b124416_103090,.b124416_103090Path,
    Row314JointInterior.b124416_103090[20]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (157716017077995389216613824602458418+236574025616993083824920739000090624*t)%8153726976=23063578930%8153726976
  omega

theorem branchA1 (inv : Inv P) (t : ℕ) (pool : Pool P M)
    (fit : L*(973*value xA1 t) ≤ M) : Dip P 1 (value xA1 t) := by
  refine walk (k:=1) inv t validA1 (by norm_num [value,xA1,zA1] <;> omega) ?_
  intro h mem
  simp only [hopsA1,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact cheap (x:=973*value xA1 t) (c:=(124615124604835863084731911784640562+186922686907253794627097867851923456*t)) pool (ticketA1_0 t) (by norm_num [value,xA1] <;> omega) fit
  · exact cheap (x:=973*value xA1 t) (c:=(140192015180440345970323400739408178+210288022770660518955485101333413888*t)) pool (ticketA1_1 t) (by norm_num [value,xA1] <;> omega) fit
  · exact cheap (x:=973*value xA1 t) (c:=(157716017077995389216613824602458418+236574025616993083824920739000090624*t)) pool (ticketA1_2 t) (by norm_num [value,xA1] <;> omega) fit

theorem place {w : ℕ} (rem : w%3=2) (eq : n+1=2^76*w) :
    n=value xA1 (w/3) := by
  have a : w=2+3*(w/3) := (Nat.mod_add_div w 3).symm.trans
    (congrArg (fun b : ℕ => b+3*(w/3)) rem)
  suffices n+1=value xA1 (w/3)+1 from Nat.add_right_cancel this
  rw [eq]
  conv => lhs; rw [a]
  simp only [xA1,value]
  ring

theorem rule (inv : Inv P) (pool : Pool P M) (fit : L*(973*n) ≤ M)
    (e : n%3=1) (h : 2^76 ∣ n+1) : Dip P 1 n := by
  obtain ⟨w,eq⟩ := h
  have a : (n+1)%3=2 := by rw [Nat.add_mod,e] <;> decide
  rw [eq,Nat.mul_mod,show 2^76%3=1 by decide +kernel] at a
  have rem : w%3=2 := by
    have tab : ∀ u : Fin 3, (1*u.val)%3=2 → u.val=2 := by decide +kernel
    exact tab ⟨w%3,Nat.mod_lt _ (by decide)⟩ a
  rw [place rem eq] at fit ⊢
  exact branchA1 inv _ pool fit

theorem obstruction (q : Origin old b n) (le : L*(973*n) ≤ old b)
    (e : n%3=1) : ¬2^76 ∣ n+1 := by
  intro h
  obtain ⟨P,inv,low,_,f⟩ := q.obstruction
  exact no_dip f (Iff.rfl : P n ↔ P n) (show n ≤ 1*n by rw [one_mul]) (rule inv low le e h)

#print axioms branchA1
#print axioms place
#print axioms rule
#print axioms obstruction
end CollatzConjecture.Row314IssuerA
