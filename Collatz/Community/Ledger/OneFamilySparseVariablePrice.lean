import Collatz.Community.Ledger.OneFamilySparseVariableReturns

namespace CollatzConjecture.OneFamilySparseVariablePrice
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OneFamilySparseVariableReturns (Code codes Run physical)
open OneFamilySparseEarlierReturn (b Funded)
open OneFamilyResidual (StepOn)

def pricedAt (c : Code) (s : ℕ) : Prop :=
  1000*3^s*b c.target ≤ 381*b c.residue ∧ 1000*3^s*c.stride ≤ 381*8388608
instance (c : Code) (s : ℕ) : Decidable (pricedAt c s) := by unfold pricedAt; infer_instance

def level (c : Code) : ℕ :=
  if pricedAt c 3 then 3 else if pricedAt c 2 then 2 else if pricedAt c 1 then 1 else 0

theorem levels : codes.all (fun c => decide (pricedAt c (level c))) = true := by decide +kernel

theorem price (c : Code) (hc : c∈codes) (j : ℕ) :
    1000*3^(level c)*b (c.target+c.stride*j) ≤ 381*b (c.residue+8388608*j) := by
  have h := of_decide_eq_true (List.all_eq_true.mp levels c hc)
  obtain ⟨p,q⟩ := h
  calc
    1000*3^(level c)*b (c.target+c.stride*j)
        = 1000*3^(level c)*b c.target+(1000*3^(level c)*c.stride)*(144*j) := by unfold b;ring
    _ ≤ 381*b c.residue +(381*8388608)*(144*j) := Nat.add_le_add p (Nat.mul_le_mul_right (144*j) q)
    _ = _ := by unfold b;ring

/-- Both indices are exact: length and total ternary exponent of the price saving. -/
inductive Charged : ℕ → ℕ → ℕ → ℕ → Prop where
  | stay (v : ℕ) : Charged 0 0 v v
  | step {j n s w : ℕ} (c : Code) (hc : c∈codes) (rest : Charged n s (c.target+c.stride*j) w) :
      Charged (n+1) (s+level c) (c.residue+8388608*j) w

theorem path {n s v w : ℕ} (h : Charged n s v w) : Run n v w := by
  induction h with
  | stay _ => exact .stay _
  | step c m _ ih => exact .step c m ih

theorem price_bound {n s v w : ℕ} (h : Charged n s v w) :
    (1000^n*3^s)*b w ≤ 381^n*b v := by
  induction h with
  | stay _ => simp
  | @step j n s w c hc _ ih =>
    calc
      (1000^(n+1)*3^(s+level c))*b w =
          (1000*3^(level c))*((1000^n*3^s)*b w) := by rw [pow_succ,pow_add]; ac_rfl
      _ ≤ (1000*3^(level c))*(381^n*b (c.target+c.stride*j)) := Nat.mul_le_mul_left _ ih
      _ = 381^n*(1000*3^(level c)*b (c.target+c.stride*j)) := by ac_rfl
      _ ≤ 381^n*(381*b (c.residue+8388608*j)) := Nat.mul_le_mul_left _ (price c hc j)
      _ = _ := by rw [pow_succ];ac_rfl

theorem stop {n s v w : ℕ} (h : Charged n s v w) (gain : 1769481*381^n ≤ 1000^n*3^s) : Funded (b v) := by
  have lim : 381^n*(1769481*b w) ≤ 381^n*b v := calc
    381^n*(1769481*b w) = (1769481*381^n)*b w := by ac_rfl
    _ ≤ (1000^n*3^s)*b w := Nat.mul_le_mul_right _ gain
    _ ≤ _ := price_bound h
  have cheap : 1769481*b w ≤ b v := Nat.le_of_mul_le_mul_left lim (by positivity)
  intro B hv P inv below
  have rankB : B ≤ V B := by unfold V rank;split <;> omega
  have pos : 0 < b w := by unfold b;omega
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below pos (show 196609*b w ≤ V B by omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<9*b w-1 by omega) (show 196609*(9*b w-1)≤V B by omega)
  exact (OneFamilySparseReturnWalk.transport (physical (path h)) inv).mpr (lo.trans hi.symm)

theorem less {n v w : ℕ} (h : Run (n+1) v w) : b w < b v := by
  have p := OneFamilySparseReturnWalk.bound (physical h)
  have a : 381^(n+1)<1000^(n+1) := Nat.pow_lt_pow_left (by decide) (by omega)
  by_contra! bad
  have positive : 0<b w := by unfold b;omega
  have strict := Nat.mul_lt_mul_of_pos_right a positive
  have le := Nat.mul_le_mul_left (381^(n+1)) bad
  omega

/-- A genuinely retained terminal is an earlier original buyer at the same original wallet. -/
theorem issued {n v w : ℕ} (h : Run (n+1) v w) (live : TriplingMersenneSupport.S (b w)) : Funded (b v) := by
  intro B hv P inv below
  have small:=less h
  have rwallet : V (b w)=b w := rank_at_sparse live
  have rankB : B≤V B := by unfold V rank;split <;> omega
  apply (OneFamilySparseReturnWalk.transport (physical h) inv).mpr
  apply below _ (by unfold b;omega) (by unfold b;omega)
  omega

/-- Every natural input has a bounded attempt, with an explicit uncovered exit. -/
theorem exit_or_length (v N : ℕ) :
    ∃ w n, Run n v w ∧ (n=N ∨ (n<N ∧ ¬∃ z, Run 1 w z)) := by
  induction N generalizing v with
  | zero => exact ⟨v,0,.stay _,Or.inl rfl⟩
  | succ N ih =>
    by_cases ex : ∃ y,Run 1 v y
    · obtain ⟨y,first⟩ := ex
      cases first with
      | step c m rest =>
        cases rest with
        | stay _ =>
          obtain ⟨w,n,h,alt⟩ := ih _
          refine ⟨w,n+1,.step c m h,?_⟩
          rcases alt with h|⟨lt,exit⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega,exit⟩
    · exact ⟨v,0,.stay _,Or.inr ⟨by omega,ex⟩⟩

def Accepted (x : ℕ) : Prop := ∃ v w, x=b v ∧
  ((∃ n s, Charged n s v w ∧ 1769481*381^n ≤ 1000^n*3^s) ∨
   (∃ n,Run (n+1) v w ∧ TriplingMersenneSupport.S (b w)) ∨
   (∃ n,Run (n+1) v w ∧ Funded (b w)))

theorem original {x : ℕ} (ok : Accepted x) : Funded x := by
  obtain ⟨v,w,rfl,h⟩ := ok
  rcases h with ⟨n,s,hs,g⟩|⟨n,hs,g⟩|⟨n,hs,g⟩
  · exact stop hs g
  · exact issued hs g
  · exact OneFamilySparseVariableReturns.terminal hs g

theorem residual : StepOn TriplingFullHorizonResidual.Residual4 ↔
    StepOn (fun x => TriplingFullHorizonResidual.Residual4 x ∧ ¬Accepted x) := by
  constructor
  · intro all P inv x pos src h below
    exact all P inv x pos src h.1 below
  · intro rest P inv x pos src h below
    by_cases ok : Accepted x
    · exact original ok x le_rfl P inv below
    · exact rest P inv x pos src ⟨h,ok⟩ below
#print axioms levels
#print axioms price_bound
#print axioms stop
#print axioms issued
#print axioms exit_or_length
#print axioms original
#print axioms residual
end CollatzConjecture.OneFamilySparseVariablePrice
