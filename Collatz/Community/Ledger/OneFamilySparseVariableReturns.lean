import Collatz.Community.Ledger.OneFamilySparseReturnWalk

namespace CollatzConjecture.OneFamilySparseVariableReturns
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OneFamilySparseEarlierReturn (b Funded)
open OneFamilySparseReturnWalk (Link Walk)
open OneFamilyResidual (StepOn)
open private affine coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private top from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

structure Code where
  residue : ℕ
  target : ℕ
  stride : ℕ
  swap : Bool
deriving DecidableEq

def codes : List Code := [
  ⟨5725936,725507,1062882,false⟩,
  ⟨3576304,453137,1062882,false⟩,
  ⟨6353080,89441,118098,false⟩,
  ⟨8249380,1045241,1062882,false⟩,
  ⟨660580,83699,1062882,false⟩,
  ⟨7394452,936917,1062882,false⟩,
  ⟨1745364,221147,1062882,false⟩,
  ⟨6072268,256463,354294,false⟩,
  ⟨4912348,622421,1062882,false⟩,
  ⟨5730562,242031,354294,false⟩,
  ⟨6150402,259763,354294,false⟩,
  ⟨7290306,307907,354294,false⟩,
  ⟨1599878,67571,354294,false⟩,
  ⟨60070,2537,354294,false⟩,
  ⟨2323745,294431,1062882,false⟩,
  ⟨5443233,689687,1062882,false⟩,
  ⟨8285449,349937,354294,false⟩,
  ⟨2682345,37763,118098,false⟩,
  ⟨2107669,267053,1062882,false⟩,
  ⟨6996821,886535,1062882,false⟩,
  ⟨7539213,955259,1062882,false⟩,
  ⟨6569357,832373,1062882,false⟩,
  ⟨2290029,290159,1062882,false⟩,
  ⟨3279901,138527,354294,false⟩,
  ⟨7729277,326447,354294,false⟩,
  ⟨5677635,719387,1062882,false⟩,
  ⟨1018339,129029,1062882,false⟩,
  ⟨7704715,976229,1062882,false⟩,
  ⟨7874763,997775,1062882,false⟩,
  ⟨685867,86903,1062882,false⟩,
  ⟨5134727,1951793,3188646,false⟩,
  ⟨2634055,1001247,3188646,false⟩,
  ⟨4544839,1727567,3188646,false⟩,
  ⟨5977927,2272307,3188646,false⟩,
  ⟨708807,269429,3188646,false⟩,
  ⟨5753543,2187015,3188646,false⟩,
  ⟨3981559,504485,1062882,false⟩,
  ⟨984623,124757,1062882,false⟩]

def valid (c : Code) : Bool :=
  let x := b c.residue
  let y := b c.target
  let s := 144*8388608
  let t := 144*c.stride
  let l := coeff y t 5
  let u := coeff (9*y-1) (9*t) 5
  decide (32 ∣ t ∧ 1000*y ≤ 381*x ∧ 1000*t ≤ 381*s ∧
    coeff x s 27 = (if c.swap then u else l) ∧
    coeff (9*x-1) (9*s) 27 = (if c.swap then l else u))

theorem checked : codes.all valid = true := by decide +kernel

private theorem match_rails (x d h y s k j : ℕ) (dx : 2^h ∣ d) (dy : 2^k ∣ s)
    (same : coeff x d h = coeff y s k) :
    shortcutStep^[h] (x+d*j) = shortcutStep^[k] (y+s*j) := by
  rw [affine _ _ _ _ dx,affine _ _ _ _ dy,same]

theorem basic (c : Code) (mem : c∈codes) (j : ℕ) :
    Link 381 1000 (b (c.residue+8388608*j)) (b (c.target+c.stride*j)) := by
  have ok := List.all_eq_true.mp checked c mem
  simp only [valid,decide_eq_true_eq] at ok
  obtain ⟨dy,p,q,lo,hi⟩ := ok
  have dx : 2^27 ∣ 144*8388608 := by decide
  have dx9 : 2^27 ∣ 9*(144*8388608) := dx.trans (dvd_mul_left _ _)
  have dy9 : 2^5 ∣ 9*(144*c.stride) := dy.trans (dvd_mul_left _ _)
  have fx : b (c.residue+8388608*j)=b c.residue+(144*8388608)*j := by unfold b;ring
  have fy : b (c.target+c.stride*j)=b c.target+(144*c.stride)*j := by unfold b;ring
  rw [fx,fy]
  constructor
  · unfold b;omega
  · calc 1000*(b c.target+144*c.stride*j) = 1000*b c.target+(1000*(144*c.stride))*j := by ring
         _ ≤ 381*b c.residue+(381*(144*8388608))*j := Nat.add_le_add p (Nat.mul_le_mul_right j q)
         _ = _ := by ring
  · refine ⟨27,5,c.swap,?_⟩
    rw [top (b c.residue) (144*8388608) (by unfold b;omega) j,
        top (b c.target) (144*c.stride) (by unfold b;omega) j]
    cases flip : c.swap
    · simp only [flip,Bool.false_eq_true,if_false] at lo hi ⊢
      exact ⟨match_rails _ _ _ _ _ _ j dx dy lo,match_rails _ _ _ _ _ _ j dx9 dy9 hi⟩
    · simp only [flip,if_true] at lo hi ⊢
      exact ⟨match_rails _ _ _ _ _ _ j dx dy9 lo,match_rails _ _ _ _ _ _ j dx9 dy hi⟩

/-- Each step chooses one of the 38 actual original maps. -/
inductive Run : ℕ → ℕ → ℕ → Prop where
  | stay (v : ℕ) : Run 0 v v
  | step {j n z : ℕ} (c : Code) (mem : c∈codes) (tail : Run n (c.target+c.stride*j) z) :
      Run (n+1) (c.residue+8388608*j) z

theorem physical {n v w : ℕ} (h : Run n v w) : Walk 381 1000 n (b v) (b w) := by
  induction h with
  | stay _ => exact .stay _
  | step c m tail ih => exact .via (basic c m _) ih

private theorem lower {n v w : ℕ} (h : Run n v w) : b w ≤ b v := by
  induction h with
  | stay _ => exact le_rfl
  | @step j n z c m tail ih =>
    apply ih.trans
    have price := (basic c m j).price
    omega

/-- The same original Below wallet pays the terminal on every finite accepted word. -/
theorem terminal {n v w : ℕ} (steps : Run n v w) (paid : Funded (b w)) : Funded (b v) := by
  intro B hv P inv below
  exact (OneFamilySparseReturnWalk.transport (physical steps) inv).mpr
    (paid B ((lower steps).trans hv) P inv below)

/-- Fifteen selected returns pay both original inputs regardless of the exit. -/
theorem fifteen {v w : ℕ} (steps : Run 15 v w) : Funded (b v) :=
  OneFamilySparseReturnWalk.funded (physical steps) (by decide) (by unfold b;omega) (by decide +kernel)

theorem no_infinite (f : ℕ → ℕ) (steps : ∀ k, Run 1 (f k) (f (k+1))) : False := by
  have dec : ∀ k, b (f (k+1)) < b (f k) := by
    intro k
    have h := OneFamilySparseReturnWalk.bound (physical (steps k))
    simp only [pow_one] at h
    have pos : 0 < b (f (k+1)) := by unfold b; omega
    omega
  have limit : ∀ k, b (f k)+k ≤ b (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k hk => have d:=dec k;omega
  have lim:=limit (b (f 0)+1)
  omega

def Accepted (x : ℕ) : Prop :=
  ∃ v w, x=b v ∧ (Run 15 v w ∨ ∃ n, Run (n+1) v w ∧ Funded (b w))

theorem original {x : ℕ} (h : Accepted x) : Funded x := by
  obtain ⟨v,w,rfl,h⟩ := h
  rcases h with long|⟨n,steps,paid⟩
  · exact fifteen long
  · exact terminal steps paid

theorem remaining {R : ℕ → Prop} : StepOn R ↔ StepOn (fun x => R x ∧ ¬Accepted x) := by
  constructor
  · intro all P inv x pos live h below
    exact all P inv x pos live h.1 below
  · intro rest P inv x pos live h below
    by_cases ok : Accepted x
    · exact original ok x (by rfl) P inv below
    · exact rest P inv x pos live ⟨h,ok⟩ below

theorem residual : StepOn TriplingFullHorizonResidual.Residual4 ↔
    StepOn (fun x => TriplingFullHorizonResidual.Residual4 x ∧ ¬Accepted x) := remaining

#print axioms checked
#print axioms basic
#print axioms terminal
#print axioms fifteen
#print axioms no_infinite
#print axioms original
#print axioms residual
end CollatzConjecture.OneFamilySparseVariableReturns
