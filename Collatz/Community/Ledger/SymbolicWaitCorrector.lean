import Collatz.Community.Ledger.SymbolicAffineWait
import Collatz.Community.Ledger.SymbolicMergerValuation
import Collatz.Community.Ledger.SymbolicWalkCost

namespace CollatzConjecture.SymbolicWaitCorrector
open SymbolicAffineFairBits SymbolicAffineWait SymbolicMergerValuation
set_option maxHeartbeats 3000000

/-- A bounded valuation classifier including the zero offset:
the value m means divisibility by 2^m, with no finite valuation needed. -/
def truncVal : ℕ → ℤ → ℕ
  | 0, _ => 0
  | m+1,e => if e%2=0 then 1+truncVal m (e/2) else 0

private theorem exact_half (k : ℕ) (e : ℤ) (h : Exact (k+1) e) :
    e%2=0 ∧ Exact k (e/2) := by
  rcases h with ⟨u,hu,he⟩
  have he' : e=2*((2:ℤ)^k*u) := by rw [he,pow_succ]; ring
  refine ⟨by omega,u,hu,?_⟩
  omega

private theorem high_half (k : ℕ) (e : ℤ) (h : High (k+1) e) :
    e%2=0 ∧ High k (e/2) := by
  rcases h with ⟨u,he⟩
  have he' : e=2*((2:ℤ)^k*u) := by rw [he,pow_succ]; ring
  exact ⟨by omega,u,by omega⟩

theorem exact_value (m k : ℕ) (e : ℤ) (hk : k < m) (he : Exact k e) :
    truncVal m e=k := by
  induction m generalizing k e with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      rcases he with ⟨u,hu,he⟩
      have h : e%2=1 := by simpa [he] using hu
      simp [truncVal,show e%2≠0 by omega]
    | succ k =>
      obtain ⟨he,hhalf⟩ := exact_half k e he
      simp [truncVal,he,ih k (e/2) (by omega) hhalf,Nat.add_comm]

theorem high_value (m : ℕ) (e : ℤ) (he : High m e) : truncVal m e=m := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    obtain ⟨he,hhalf⟩ := high_half m e he
    simp [truncVal,he,ih (e/2) hhalf,Nat.add_comm]

theorem classify (m : ℕ) (e : ℤ) :
    (truncVal m e < m ∧ Exact (truncVal m e) e) ∨
    (truncVal m e=m ∧ High m e) := by
  induction m generalizing e with
  | zero => exact Or.inr ⟨rfl,e,by simp⟩
  | succ m ih =>
    by_cases he : e%2=0
    · have hdiv : e=2*(e/2) := by omega
      simp only [truncVal,he,if_true]
      rcases ih (e/2) with ⟨hl,u,hu,hh⟩|⟨hm,u,hh⟩
      · left
        refine ⟨by omega,u,hu,?_⟩
        calc
          e=2*(e/2) := hdiv
          _=2*((2:ℤ)^(truncVal m (e/2))*u) := congrArg (fun z : ℤ => 2*z) hh
          _=2^(1+truncVal m (e/2))*u := by rw [pow_add]; norm_num <;> ring
      · right
        refine ⟨by omega,u,?_⟩
        calc
          e=2*(e/2) := hdiv
          _=2*((2:ℤ)^m*u) := by rw [hh]
          _=2^(m+1)*u := by rw [pow_succ]; ring
    · left
      have ho : e%2=1 := by omega
      simp only [truncVal,he,if_false]
      exact ⟨by omega,e,ho,by simp⟩

/-- Expected cost until an odd relative offset at a fixed positive
exponent: exact low valuation or the high geometric-wait cost. -/
def waitCost (m : ℕ) (e : ℤ) : ℕ :=
  if truncVal m e=m then m+1 else truncVal m e

theorem waitCost_le (m : ℕ) (e : ℤ) : waitCost m e ≤ m+1 := by
  unfold waitCost
  rcases classify m e with ⟨h,_⟩|⟨h,_⟩
  · have hn : truncVal m e≠m := by omega
    simp [hn] <;> omega
  · simp [h]

theorem waitCost_exact (m k : ℕ) (e : ℤ) (hk : k < m) (he : Exact k e) :
    waitCost m e=k := by
  have hne : k≠m := by omega
  simp [waitCost,exact_value m k e hk he,hne]

theorem waitCost_high (m : ℕ) (e : ℤ) (he : High m e) :
    waitCost m e=m+1 := by simp [waitCost,high_value m e he]

theorem waitCost_odd (m : ℕ) (e : ℤ) (hm : 0 < m) (he : e%2=1) :
    waitCost m e=0 := waitCost_exact m 0 e hm ⟨e,he,by simp⟩

/-- Exact single-physical-tick cost equation, including high
valuation and the signed offset zero. -/
theorem waitCost_even (q m : ℕ) (u e : ℤ) (hm : 0 < m) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^m*u) (he : e%2=0) :
    2*waitCost m e=2+waitCost m (next (q,e) false).2+
      waitCost m (next (q,e) true).2 := by
  rcases classify m e with ⟨hk,hx⟩|⟨hk,hx⟩
  · generalize hval : truncVal m e=k at hk hx
    cases k with
    | zero =>
      rcases hx with ⟨v,hv,hh⟩
      have ho : e%2=1 := by simpa [hh] using hv
      omega
    | succ k =>
      have hm' : m=k+1+(m-(k+2))+1 := by omega
      have hf' : (3:ℤ)^q-1=2^(k+1+(m-(k+2))+1)*u := by rw [←hm']; exact hf
      obtain ⟨x,y,hx',hy',hex,hey⟩ :=
        low_split q k (m-(k+2)) u e hu hf' hx
      rw [hx',hy',waitCost_exact m (k+1) e hk hx,
        waitCost_exact m k x (by omega) hex,waitCost_exact m k y (by omega) hey]
      omega
  · have hm' : m=m-1+1 := by omega
    have hf' : (3:ℤ)^q-1=2^(m-1+1)*u := by rw [←hm']; exact hf
    have hx' : High (m-1+1) e := by rw [←hm']; exact hx
    obtain ⟨x,y,hx',hy',hh⟩ := high_split q (m-1) u e hu hf' hx'
    rw [hx',hy',waitCost_high m e hx]
    rcases hh with ⟨hh,hlo⟩|⟨hlo,hh⟩
    · rw [←hm'] at hh
      rw [waitCost_high m x hh,waitCost_exact m (m-1) y (by omega) hlo]
      omega
    · rw [←hm'] at hh
      rw [waitCost_high m y hh,waitCost_exact m (m-1) x (by omega) hlo]
      omega

theorem actual_wait_cost (q : ℕ) (e : ℤ) (hq : 0<q) (he : e%2=0) :
    2*waitCost (tau q) e=2+waitCost (tau q) (next (q,e) false).2+
      waitCost (tau q) (next (q,e) true).2 := by
  obtain ⟨u,hu,hf⟩ := ternary_valuation q hq
  have ht : 0<tau q := by unfold tau; split <;> omega
  exact waitCost_even q (tau q) u e ht hu hf he

open SymbolicWalkCost

noncomputable section

/-- Killed physical-tick Green potential. At the upper barrier it
is zero, so the drift there can only be stronger than the uncut
Green sum identity. -/
def F (A : ℕ) (s : State) : ℝ :=
  if 0<s.1 ∧ s.1<A then
    potential A clockCost s.1-((tau s.1:ℝ)+1)+(waitCost (tau s.1) s.2:ℝ)
  else 0

theorem F_le_green (A : ℕ) (s : State) :
    F A s≤potential A clockCost s.1 := by
  unfold F
  split
  · have h : (waitCost (tau s.1) s.2:ℝ)≤(tau s.1:ℝ)+1 := by
      exact_mod_cast waitCost_le (tau s.1) s.2
    linarith
  · exact potential_nonneg A s.1 clockCost clockCost_nonneg

theorem F_nonneg (A : ℕ) (s : State) : 0≤F A s := by
  unfold F
  split
  · rename_i h
    have hg := valuation_cost_lower A s.1 h.1 h.2
    change (tau s.1:ℝ)+2≤potential A clockCost s.1 at hg
    linarith [show 0≤(waitCost (tau s.1) s.2:ℝ) by positivity]
  · exact le_rfl

theorem F_bounds (A : ℕ) (s : State) :
    0≤F A s ∧ F A s≤9*(s.1:ℝ)*(A:ℝ) :=
  ⟨F_nonneg A s,(F_le_green A s).trans (valuation_cost A s.1)⟩

/-- Every physical fair tick is paid while the exponent is interior.
No embedded jump clock or limit of waiting distributions is used. -/
theorem F_drift (A : ℕ) (s : State) (hq : 0<s.1) (hA : s.1<A) :
    1+(F A (next s false)+F A (next s true))/2≤F A s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  change q<A at hA
  have hi : 0<q ∧ q<A := ⟨hq,hA⟩
  by_cases he : e%2=0
  · have h0 : (next (q,e) false).1=q := by simp [next,he]
    have h1 : (next (q,e) true).1=q := by simp [next,he]
    have hw := actual_wait_cost q e hq he
    have hwR : 2*(waitCost (tau q) e:ℝ)=
        2+(waitCost (tau q) (next (q,e) false).2:ℝ)+
          (waitCost (tau q) (next (q,e) true).2:ℝ) := by exact_mod_cast hw
    unfold F
    rw [h0,h1]
    simp only [Prod.fst,Prod.snd,hq,hA,true_and,ite_true]
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hs0 := F_le_green A (next (j+1,e) false)
    have hs1 := F_le_green A (next (j+1,e) true)
    rw [h0] at hs0
    rw [h1] at hs1
    have hg := potential_drift A j clockCost hA
    have ht : 0<tau (j+1) := by unfold tau; split <;> omega
    have hz := waitCost_odd (tau (j+1)) e ht ho
    change 1+(F A (next (j+1,e) false)+F A (next (j+1,e) true))/2≤F A (j+1,e)
    rw [show F A (j+1,e)=potential A clockCost (j+1)-((tau (j+1):ℝ)+1) by
      simp [F,hi,hA,hz]]
    change potential A clockCost (j+1)-(potential A clockCost j + potential A clockCost (j+2))/2=(tau (j+1):ℝ)+2 at hg
    linarith

end

#print axioms classify
#print axioms waitCost_even
#print axioms actual_wait_cost
#print axioms F_bounds
#print axioms F_drift
end CollatzConjecture.SymbolicWaitCorrector
