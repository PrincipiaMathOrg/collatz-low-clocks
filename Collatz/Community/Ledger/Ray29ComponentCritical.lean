-- Ported verbatim from findings note n-d487020f3c (kelvinleung, SHA-256
-- eb2fd59a240af10c5ad93784e4a232d35dde0d760f3f94618be692c3c5794750);
-- only the two trailing diagnostic print lines are removed.
-- `Connection to Collatz:` the localized critical unit and cycle envelope
-- certify what the all-clock gain criterion infers inside the first failed
-- ray-29 component, serving StepOnS toward noDivergentOrbit and
-- noNontrivialCycle via the ray29 first-failure equivalence.  Unproved
-- links: excluding the divergent and bounded cases in the actual first
-- failed component, and StepOnS itself.
import Mathlib.Tactic

namespace CollatzConjecture.Ray29ComponentCritical

open Function

def step (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2

def Unit (n : ℕ) : Prop := ¬3∣n

def SameFuture (x base : ℕ) : Prop := ∃ i j : ℕ, (step^[i]) x=(step^[j]) base

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (if x%2=0 then 0 else 1)+odds n (step x)

theorem sameFuture_iterate {x base : ℕ} (common : SameFuture x base) (k : ℕ) :
    SameFuture ((step^[k]) x) base := by
  obtain ⟨i,j,meet⟩ := common
  refine ⟨i,k+j,?_⟩
  rw [← iterate_add_apply,Nat.add_comm i k,iterate_add_apply,meet,← iterate_add_apply]

theorem sameFuture_of_iterate {u x base k : ℕ} (hit : (step^[k]) u=x)
    (common : SameFuture x base) : SameFuture u base := by
  obtain ⟨i,j,meet⟩ := common
  exact ⟨i+k,j,by rw [iterate_add_apply,hit,meet]⟩

private theorem step_positive {x : ℕ} (pos : 0<x) : 0<step x := by
  unfold step
  split <;> omega

private theorem step_unit {x : ℕ} (unit : Unit x) : Unit (step x) := by
  unfold Unit step at *
  split <;> omega

theorem iterate_positive {x : ℕ} (pos : 0<x) (k : ℕ) : 0<(step^[k]) x := by
  induction k with
  | zero => exact pos
  | succ k ih => rw [iterate_succ_apply']; exact step_positive ih

theorem iterate_unit {x : ℕ} (unit : Unit x) (k : ℕ) : Unit ((step^[k]) x) := by
  induction k with
  | zero => exact unit
  | succ k ih => rw [iterate_succ_apply']; exact step_unit ih

/-- The ordinary unbounded-orbit limit score has these two properties.
Here they are only required inside the specified common-future component. -/
structure LocalScore (base : ℕ) where
  value : ℕ → ℝ
  lower : ∀ x, 0<x → Unit x → SameFuture x base → (x:ℝ)≤value x
  scales : ∀ x, 0<x → Unit x → SameFuture x base → ∀ k,
    value x = ((2:ℝ)^k / (3:ℝ)^odds k x) * value ((step^[k]) x)

/-- In the specified component the infimum is attained at an odd unit.
Minimality simultaneously forbids a contracting forward or expanding incoming prefix. -/
theorem localized_critical_unit {base : ℕ} (positive : 0<base) (unit : Unit base)
    (score : LocalScore base) :
    ∃ y, y%2=1 ∧ Unit y ∧ SameFuture y base ∧
      (∀ k, 2^k≤3^odds k y) ∧
      ∀ u k, 0<u → Unit u → (step^[k]) u=y → 3^odds k u≤2^k := by
  classical
  have here : SameFuture base base := ⟨0,0,rfl⟩
  obtain ⟨B,hB⟩ := exists_nat_gt (score.value base)
  let members := (Finset.range (B+1)).filter fun x => 0<x ∧ Unit x ∧ SameFuture x base
  have atBase : base∈members := by
    have below : base<B := by exact_mod_cast (score.lower base positive unit here).trans_lt hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),positive,unit,here⟩
  obtain ⟨y,hy,minSmall⟩ := Finset.exists_min_image members score.value ⟨base,atBase⟩
  obtain ⟨_,yPos,yUnit,related⟩ := Finset.mem_filter.mp hy
  have minimum : ∀ x, 0<x → Unit x → SameFuture x base → score.value y≤score.value x := by
    intro x xPos xUnit xRelated
    by_cases size : x≤B
    · exact minSmall x (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),xPos,xUnit,xRelated⟩)
    · have enough : (B:ℝ)≤x := by exact_mod_cast (show B≤x by omega)
      exact (minSmall base atBase).trans (hB.le.trans (enough.trans (score.lower x xPos xUnit xRelated)))
  have positiveScore {u : ℕ} (p : 0<u) (uUnit : Unit u) (uRelated : SameFuture u base) :
      0<score.value u := (by exact_mod_cast p : (0:ℝ)<u).trans_le (score.lower u p uUnit uRelated)
  have forward (k : ℕ) : 2^k≤3^odds k y := by
    let z := (step^[k]) y
    have zPos : 0<z := iterate_positive yPos k
    have zUnit : Unit z := iterate_unit yUnit k
    have zRelated : SameFuture z base := sameFuture_iterate related k
    have m := minimum z zPos zUnit zRelated
    have sz := positiveScore zPos zUnit zRelated
    rw [score.scales y yPos yUnit related k] at m
    change ((2:ℝ)^k / (3:ℝ)^odds k y)*score.value z ≤ score.value z at m
    have ratio := le_of_mul_le_mul_right (show _≤1*score.value z by simpa using m) sz
    exact_mod_cast (div_le_one (by positivity : (0:ℝ)<3^odds k y)).mp ratio
  have yOdd : y%2=1 := by
    by_contra notOdd
    have yEven : y%2=0 := by omega
    have one := forward 1
    norm_num [odds,yEven] at one
  refine ⟨y,yOdd,yUnit,related,forward,?_⟩
  intro u k uPos uUnit hit
  have uRelated := sameFuture_of_iterate hit related
  have m := minimum u uPos uUnit uRelated
  have sy := positiveScore yPos yUnit related
  rw [score.scales u uPos uUnit uRelated k,hit] at m
  have ratio := le_of_mul_le_mul_right (show 1*score.value y≤_ by simpa using m) sy
  exact_mod_cast (one_le_div (by positivity : (0:ℝ)<3^odds k u)).mp ratio

theorem scaled_lower (x k : ℕ) : 3^odds k x*x≤2^k*(step^[k]) x := by
  induction k generalizing x with
  | zero => simp [odds]
  | succ k ih =>
    rw [iterate_succ_apply,odds,pow_add,pow_succ]
    have localStep : 3^(if x%2=0 then 0 else 1)*x≤2*step x := by
      by_cases even : x%2=0
      · simp [even,step]; omega
      · have odd : x%2=1 := by omega
        simp [even,step]; omega
    calc
      _ = 3^odds k (step x)*(3^(if x%2=0 then 0 else 1)*x) := by ring
      _ ≤ 3^odds k (step x)*(2*step x) := Nat.mul_le_mul_left _ localStep
      _ = 2*(3^odds k (step x)*step x) := by ring
      _ ≤ 2*(2^k*(step^[k]) (step x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

private theorem scaled_strict {x k : ℕ} (someOdd : 0<odds k x) :
    3^odds k x*x<2^k*(step^[k]) x := by
  induction k generalizing x with
  | zero => simp [odds] at someOdd
  | succ k ih =>
    rw [iterate_succ_apply,odds,pow_add,pow_succ]
    by_cases even : x%2=0
    · have tail : 0<odds k (step x) := by simpa [odds,even] using someOdd
      have evenEq : 2*step x=x := by unfold step; simp [even]; omega
      calc
        _ = (3^odds k (step x))*(2*step x) := by
          simp only [even,ite_true,pow_zero,one_mul]
          exact congrArg (fun w => (3^odds k (step x))*w) evenEq.symm
        _ = 2*(3^odds k (step x)*step x) := by ring
        _ < 2*(2^k*(step^[k]) (step x)) := Nat.mul_lt_mul_of_pos_left (ih tail) (by decide)
        _ = _ := by ring
    · have first : 3*x<2*step x := by
        have odd : x%2=1 := by omega
        unfold step; simp [even]; omega
      calc
        _ = 3^odds k (step x)*(3*x) := by simp only [even,ite_false,pow_one]; ring
        _ < 3^odds k (step x)*(2*step x) := Nat.mul_lt_mul_of_pos_left first (by positivity)
        _ = 2*(3^odds k (step x)*step x) := by ring
        _ ≤ 2*(2^k*(step^[k]) (step x)) := Nat.mul_le_mul_left _ (scaled_lower _ _)
        _ = _ := by ring

private theorem scaled_upper (x k M : ℕ) (floor : ∀ i<k, M≤(step^[i]) x) :
    2^k*(step^[k]) x*M^odds k x≤(3*M+1)^odds k x*x := by
  induction k generalizing x with
  | zero => simp [odds]
  | succ k ih =>
    have begin : M≤x := floor 0 (by omega)
    have tail : ∀ i<k, M≤(step^[i]) (step x) := by
      intro i hi
      rw [← iterate_succ_apply]
      exact floor (i+1) (by omega)
    rw [iterate_succ_apply,odds,pow_add,pow_add,pow_succ]
    have localStep : 2*step x*M^(if x%2=0 then 0 else 1)≤(3*M+1)^(if x%2=0 then 0 else 1)*x := by
      by_cases even : x%2=0
      · have eq : 2*step x=x := by unfold step; simp [even]; omega
        simpa [even] using eq.le
      · have odd : x%2=1 := by omega
        have eq : 2*step x=3*x+1 := by unfold step; simp [even]; omega
        simp only [even,ite_false,pow_one]
        rw [eq]
        nlinarith
    calc
      _ = (2^k*(step^[k]) (step x)*M^odds k (step x))*(2*M^(if x%2=0 then 0 else 1)) := by ring
      _ ≤ ((3*M+1)^odds k (step x)*step x)*(2*M^(if x%2=0 then 0 else 1)) :=
        Nat.mul_le_mul_right _ (ih (step x) tail)
      _ = (3*M+1)^odds k (step x)*(2*step x*M^(if x%2=0 then 0 else 1)) := by ring
      _ ≤ (3*M+1)^odds k (step x)*((3*M+1)^(if x%2=0 then 0 else 1)*x) :=
        Nat.mul_le_mul_left _ localStep
      _ = _ := by ring

/-- A positive return below which the orbit never falls has a strictly
contracting gain and the indicated upper correction envelope. -/
theorem cycle_envelope {x k M : ℕ} (pos : 0<x) (someOdd : 0<odds k x)
    (returns : (step^[k]) x=x) (floor : ∀ i<k, M≤(step^[i]) x) :
    3^odds k x<2^k ∧ 2^k*M^odds k x≤(3*M+1)^odds k x := by
  have low := scaled_strict someOdd
  have high := scaled_upper x k M floor
  rw [returns] at low high
  refine ⟨Nat.lt_of_mul_lt_mul_right low,?_⟩
  rw [Nat.mul_right_comm] at high
  exact Nat.le_of_mul_le_mul_right high pos

end CollatzConjecture.Ray29ComponentCritical
