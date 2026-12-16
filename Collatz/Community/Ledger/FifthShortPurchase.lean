import Collatz.Community.Ledger.FifthShortPaths
import Collatz.Community.Ledger.FifthRowPurchase
namespace CollatzConjecture.FifthShortPurchase
open Finset EvenCoverActualParent TriplingNineStackedThree
open FifthShortPaths (source A B C q57 q45)
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000

theorem price_A (q : ℕ) : W (A q)=81000*A q := SingleBottomPrice.bottom_price q

private theorem two_price {x : ℕ} (r : x%1152=946) : W x=16384000*x := by
  have row : x%288=82 := by omega
  have h : x/288=3+4*(x/1152) := by omega
  have bot : Bottom x:=Or.inr (Or.inr row)
  have off : ¬2^22∣46+162*(x/288) := by rw [h];omega
  have ext : ThreeExtendedSkipRank.W x=16384*x := by
    unfold ThreeExtendedSkipRank.W
    rw [if_neg (by
      rintro (no|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,bad⟩)
      · exact no bot
      · omega
      · omega
      · exact off bad),if_pos ⟨row,by rw [h];omega,by rw [h];omega⟩,
      ThreeOriginalPrices.rank_bottom _ bot]
  unfold W ThreeLow224RankWindow.W
  rw [if_neg (by rintro ⟨bad,_⟩;omega)]
  split <;> rw [ext] <;> ring

theorem prices (q : ℕ) : W (A q)=81000*A q ∧ W (B q)=16384000*B q ∧ W (C q)=16384000*C q :=
  ⟨price_A q,two_price (by unfold B;omega),two_price (by unfold C;omega)⟩

private theorem bounds (q : ℕ) :
    81000*A q ≤ 16384000*B q ∧ 16384000*C q ≤ 16384000*B q := by
  unfold A B C
  omega

theorem largest (q : ℕ) : max (W (A q)) (max (W (B q)) (W (C q)))=W (B q) := by
  obtain ⟨pa,pb,pc⟩ := prices q
  rw [pa,pb,pc,max_eq_left (bounds q).2,max_eq_right (bounds q).1]

def hardFactor : ℕ := 43830941607417126532
def threeFactor : ℕ := 385232885221439586

private theorem rows (q : ℕ) :
    (0<A q ∧ A q%9=1) ∧ (0<B q ∧ B q%9=1) ∧ (0<C q ∧ C q%9=1) := by
  unfold A B C
  omega

private theorem address45 {q : ℕ} (r : q%35184372088832=12730685455813) :
    ∃ t,q=q45 t := by
  refine ⟨q/35184372088832,?_⟩
  unfold q45
  have h:=Nat.mod_add_div q 35184372088832
  rw [r] at h
  exact h.symm

theorem funded {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (outer q : ℕ)
    (wallet : TriplingAgreementBelowWith W P outer)
    (receipt : (144115188075855872∣3*q+4 ∧ 81000*A q<W outer) ∨
      (q%35184372088832=12730685455813 ∧ 16384000*B q<W outer)) :
    P (source q)↔P (9*source q-1) := by
  rcases receipt with ⟨phase,fee⟩|⟨phase,fee⟩
  · obtain ⟨t,eq⟩ := (FifthShortPaths.hard_phase q).mpr phase
    have qa := wallet (A q) (rows q).1.1 (rows q).1.2 ((price_A q).le.trans_lt fee)
    rw [eq] at qa ⊢
    exact (FifthShortPaths.hard inv t).mpr qa
  · obtain ⟨t,eq⟩ := address45 phase
    obtain ⟨pa,pb,pc⟩ := prices q
    have qa := wallet (A q) (rows q).1.1 (rows q).1.2 (pa.le.trans_lt ((bounds q).1.trans_lt fee))
    have qb := wallet (B q) (rows q).2.1.1 (rows q).2.1.2 (pb.le.trans_lt fee)
    have qc := wallet (C q) (rows q).2.2.1 (rows q).2.2.2 (pc.le.trans_lt ((bounds q).2.trans_lt fee))
    rw [eq] at qa qb qc ⊢
    exact FifthShortPaths.three inv t qa qb qc

theorem exact_factors (t : ℕ) :
    hardFactor*W (A (q57 t))<W (source (q57 t)) ∧
    threeFactor*W (B (q45 t))<W (source (q45 t)) ∧
    W (source (q57 0))≤(hardFactor+1)*W (A (q57 0)) ∧
    W (source (q45 0))≤(threeFactor+1)*W (B (q45 0)) := by
  have cost (q : ℕ) : W (source q)=4847351494247474857508864000*source q := EightGateOuterPurchase.price q
  rw [price_A (q57 t),price_A (q57 0),(prices (q45 t)).2.1,(prices (q45 0)).2.1,
    cost (q57 t),cost (q45 t),cost (q57 0),cost (q45 0)]
  unfold hardFactor threeFactor source A B q45 q57
  omega

theorem outside_prior (t : ℕ) : ¬OneBottomTransport.hit (q57 t) ∧ ¬OneBottomTransport.hit (q45 t) := by
  have hs : q57 t%16384=5460 := by unfold q57;omega
  have hl : q57 t%131072=87380 := by unfold q57;omega
  have ts : q45 t%16384=15813 := by unfold q45;omega
  have tl : q45 t%131072=130501 := by unfold q45;omega
  unfold OneBottomTransport.hit
  rw [hs,hl,ts,tl]
  decide +kernel

def buys (outer e : ℕ) : Prop := e%3456=298 ∧
  ((144115188075855872∣3*(e/3456)+4 ∧ 81000*A (e/3456)<W outer) ∨
   (e/3456%35184372088832=12730685455813 ∧ 16384000*B (e/3456)<W outer))
instance (outer e : ℕ) : Decidable (buys outer e) := by unfold buys;infer_instance

def frontier (outer : ℕ) := (FifthRowPurchase.frontier outer).filter fun e=>¬buys outer e

theorem refines (outer : ℕ) : frontier outer ⊆ FifthRowPurchase.frontier outer := filter_subset _ _

private theorem decode {e : ℕ} (row : e%3456=298) : e=source (e/3456) := by
  unfold source
  omega

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ outer,Bottom outer → TriplingAgreementBelowWith W P outer →
      ∀ e∈frontier outer,P e ↔ P (9*e-1)) := by
  constructor
  · intro all outer bot wallet e mem
    exact (FifthRowPurchase.criterion inv).mp all outer bot wallet e (refines _ mem)
  · intro new
    apply (FifthRowPurchase.criterion inv).mpr
    intro outer bot wallet e mem
    by_cases hit : buys outer e
    · have paid := funded inv outer (e/3456) wallet hit.2
      exact (congrArg (fun x => P x ↔ P (9*x-1)) (decode hit.1)).mpr paid
    · exact new outer bot wallet e (mem_filter.mpr ⟨mem,hit⟩)

#print axioms outside_prior
#print axioms largest
#print axioms prices
#print axioms funded
#print axioms exact_factors
#print axioms criterion
end CollatzConjecture.FifthShortPurchase
