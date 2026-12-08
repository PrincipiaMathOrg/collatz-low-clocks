import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
Integer replay of the frozen candidate170 height profiles. The selected
elementary/window/transport steps are untrusted data; `valid` checks each
step using natural-number arithmetic, and `replay` proves its meaning.
The original fixed-bracket/marked-population and table authors retain
credit. The cap169 actual client discharges the scalar transport rule.
GPT-6.1-Sol. No assertion that the remaining natural rows hold.
-/
namespace CollatzConjecture.Cap169Profile
open Finset
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

abbrev Row := ℕ × ℕ × ℕ
def scale : ℕ := 79228162514264337593543950336
def slope : ℕ := 125573666586150569315490533899
def restart : ℕ := 1720227912124780480626947414829590
def err : ℕ → ℕ
  | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 10 | 6 => 14 | 7 => 19 | r => r
def gainNum (d : ℕ) : ℕ := 13*73^d
def gainDen (d : ℕ) : ℕ := 10*50^d

inductive Step where
  | elementary
  | window (r N B : ℕ)
  | growth (i : ℕ)
  deriving DecidableEq, Repr

def value (bounds : Array ℕ) (j : ℕ) : ℕ := bounds[j]?.getD 0
def pick (steps : Array Step) (j : ℕ) : Step := steps[j]?.getD .elementary

def StepValid (grid : List Row) (bounds : Array ℕ) (j : ℕ) : Step → Prop
  | .elementary => slope*value bounds j ≤ scale*value bounds (j+1)
  | .window r N B =>
      (r,N,B) ∈ grid ∧ 0 < r ∧ r ≤ j+1 ∧
      value bounds (j+1-r) ≤ N*scale ∧
      value bounds (j+1-r)+(slope-scale)*B+err r*2^25 ≤
        value bounds (j+1)+r*scale
  | .growth i =>
      i < j+1 ∧ gainNum (j+1-i)*max (value bounds i) restart ≤
        gainDen (j+1-i)*value bounds (j+1)

instance (g : List Row) (b : Array ℕ) (j : ℕ) (s : Step) :
    Decidable (StepValid g b j s) := by cases s <;> unfold StepValid <;> infer_instance

def valid (grid : List Row) (root : ℕ) (bounds : Array ℕ) (steps : Array Step) : Bool :=
  decide (bounds.size=170 ∧ steps.size=169 ∧ value bounds 0=root*scale) &&
    (List.range 169).all (fun j => decide (StepValid grid bounds j (pick steps j)))

/-- Rules on a scaled height X=2^96 H. The actual client supplies these
from actual dynamics, the remaining natural rows, and proved transport. -/
def Rules (X : ℕ → ℝ) (grid : List Row) : Prop :=
  (∀ j,(scale:ℝ)*X (j+1) ≤ (slope:ℝ)*X j) ∧
  (∀ r N B,(r,N,B) ∈ grid → ∀ j,X j ≤ (N*scale:ℕ) →
    X (j+r)+(r*scale:ℕ) ≤ X j+((slope-scale)*B+err r*2^25:ℕ)) ∧
  (∀ i d,(gainDen d:ℝ)*X (i+d) ≤
    (gainNum d:ℝ)*max (X i) (restart:ℝ))

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem gainDen_pos (d : ℕ) : (0:ℝ) < gainDen d := by
  unfold gainDen
  positivity

theorem rules_shift (X : ℕ → ℝ) (grid : List Row) (h : Rules X grid) (t : ℕ) :
    Rules (fun j => X (t+j)) grid := by
  rcases h with ⟨he,hw,hg⟩
  refine ⟨?_,?_,?_⟩
  · intro j
    simpa only [Nat.add_assoc] using he (t+j)
  · intro r N B hm j hj
    simpa only [Nat.add_assoc] using hw r N B hm (t+j) hj
  · intro i d
    simpa only [Nat.add_assoc] using hg (t+i) d

/-- An ordinary-kernel certificate entails every height in the profile. -/
theorem replay (grid : List Row) (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (X : ℕ → ℝ)
    (hrules : Rules X grid) (h0 : X 0 ≤ (root*scale:ℕ)) :
    ∀ n,n ≤ 169 → X n ≤ value bounds n := by
  have hparts : (bounds.size=170 ∧ steps.size=169 ∧ value bounds 0=root*scale) ∧
      ∀ j ∈ List.range 169,StepValid grid bounds j (pick steps j) := by
    simpa only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hv
  rcases hrules with ⟨he,hw,hg⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => simpa only [hparts.1.2.2] using h0
    | succ j =>
      have hs := hparts.2 j (List.mem_range.mpr (by omega))
      cases hp : pick steps j with
      | elementary =>
        have hc : slope*value bounds j ≤ scale*value bounds (j+1) := by
          simpa only [hp,StepValid] using hs
        have hcR : (slope:ℝ)*(value bounds j:ℝ) ≤
            (scale:ℝ)*(value bounds (j+1):ℝ) := by exact_mod_cast hc
        have hm := mul_le_mul_of_nonneg_left (ih j (by omega) (by omega))
          (show (0:ℝ) ≤ slope by norm_num [slope])
        exact (mul_le_mul_iff_right₀ scale_pos).mp ((he j).trans (hm.trans hcR))
      | window r N B =>
        obtain ⟨hmem,hr,hrj,hN,hc⟩ :
            (r,N,B) ∈ grid ∧ 0 < r ∧ r ≤ j+1 ∧
            value bounds (j+1-r) ≤ N*scale ∧
            value bounds (j+1-r)+(slope-scale)*B+err r*2^25 ≤
              value bounds (j+1)+r*scale := by
          simpa only [hp,StepValid] using hs
        have hi := ih (j+1-r) (by omega) (by omega)
        have hNR : (value bounds (j+1-r):ℝ) ≤ (N*scale:ℕ) := by exact_mod_cast hN
        have hh := hw r N B hmem (j+1-r) (hi.trans hNR)
        rw [Nat.sub_add_cancel hrj] at hh
        have hcR : (value bounds (j+1-r):ℝ)+((slope-scale)*B+err r*2^25:ℕ) ≤
            (value bounds (j+1):ℝ)+(r*scale:ℕ) := by
          have hc' : value bounds (j+1-r)+((slope-scale)*B+err r*2^25) ≤
              value bounds (j+1)+r*scale := by simpa only [add_assoc] using hc
          exact_mod_cast hc'
        linarith
      | growth i =>
        obtain ⟨hij,hc⟩ : i < j+1 ∧
            gainNum (j+1-i)*max (value bounds i) restart ≤
              gainDen (j+1-i)*value bounds (j+1) := by
          simpa only [hp,StepValid] using hs
        have hi := ih i hij (by omega)
        have hm : max (X i) (restart:ℝ) ≤ (max (value bounds i) restart:ℕ) := by
          apply max_le
          · exact hi.trans (by exact_mod_cast le_max_left (value bounds i) restart)
          · exact_mod_cast le_max_right (value bounds i) restart
        have hm' := mul_le_mul_of_nonneg_left hm
          (show (0:ℝ) ≤ gainNum (j+1-i) by exact_mod_cast Nat.zero_le _)
        have hcR : (gainNum (j+1-i):ℝ)*(max (value bounds i) restart:ℕ) ≤
            (gainDen (j+1-i):ℝ)*(value bounds (j+1):ℝ) := by exact_mod_cast hc
        have hh := hg i (j+1-i)
        rw [Nat.add_sub_of_le hij.le] at hh
        exact (mul_le_mul_iff_right₀ (gainDen_pos (j+1-i))).mp
          (hh.trans (hm'.trans hcR))

def totalValid (bounds : Array ℕ) (K : ℕ) : Bool :=
  decide ((∑ j ∈ range 169,value bounds j) ≤ K*scale)

theorem sum_le (grid : List Row) (root : ℕ) (bounds : Array ℕ) (steps : Array Step)
    (hv : valid grid root bounds steps=true) (K : ℕ)
    (ht : totalValid bounds K=true) (X : ℕ → ℝ)
    (hrules : Rules X grid) (h0 : X 0 ≤ (root*scale:ℕ))
    (hX : ∀ j,0 ≤ X j) (m : ℕ) (hm : m ≤ 169) :
    (∑ j ∈ range m,X j) ≤ (K*scale:ℕ) := by
  have hb := replay grid root bounds steps hv X hrules h0
  have hc : (∑ j ∈ range 169,(value bounds j:ℝ)) ≤ (K*scale:ℕ) := by
    have hn : (∑ j ∈ range 169,value bounds j) ≤ K*scale := by
      simpa only [totalValid,decide_eq_true_eq] using ht
    exact_mod_cast hn
  calc
    _ ≤ ∑ j ∈ range 169,X j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i _ _ => hX i)
    _ ≤ ∑ j ∈ range 169,(value bounds j:ℝ) :=
      sum_le_sum (fun j hj => hb j (by have := mem_range.mp hj; omega))
    _ ≤ _ := hc

#print axioms replay
#print axioms sum_le
end CollatzConjecture.Cap169Profile
