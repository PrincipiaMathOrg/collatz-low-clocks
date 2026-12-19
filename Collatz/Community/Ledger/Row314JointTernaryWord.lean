import Collatz.Community.Ledger.Row314JointTernaryCover
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace CollatzConjecture.Row314JointTernaryWord

open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314RepriceLower (DirectImages)
open Row314JointPriceDescent (Attached)
open Row314JointTernaryCover (B side Covers fork)
open Row314SmallerTransfers (Meets)
open private arm value_arm from Collatz.Community.Ledger.Row314JointTernaryCover
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

structure Port where
  form : Form
  high : Bool
  clock : ℕ
  seed : ℕ

/-- The index is the position in the positive selector's nine-port registry. -/
def port (p : Fin 9) : Port :=
  match p.val with
  | 0 => ⟨⟨301156498,254803968⟩,true,20,5653061⟩
  | 1 => ⟨⟨386091154,254803968⟩,true,20,7247384⟩
  | 2 => ⟨⟨136744552594,77309411328⟩,true,33,8460095⟩
  | 3 => ⟨⟨154156157074,77309411328⟩,true,33,9537314⟩
  | 4 => ⟨⟨357017716882,309237645312⟩,true,35,5521982⟩
  | 5 => ⟨⟨1451960903314,1391569403904⟩,false,34,4990541⟩
  | 6 => ⟨⟨1761198548626,1391569403904⟩,false,34,6053423⟩
  | 7 => ⟨⟨2225055016594,1391569403904⟩,false,34,7647746⟩
  | _ => ⟨⟨2379673839250,1391569403904⟩,false,34,8179187⟩

private theorem port_member (p : Fin 9) (j : ℕ) : DirectImages (value (port p).form j) := by
  fin_cases p
  · exact .ray2 j
  · exact .ray3 j
  · exact .ray9 j
  · exact .ray10 j
  · exact .ray15 j
  · exact .ray19 j
  · exact .ray22 j
  · exact .ray26 j
  · exact .ray27 j

private theorem port_prefix (p : Fin 9) (j : ℕ) :
    shortcutStep^[(port p).clock] (side (port p).high (value (port p).form j)) =
      (port p).seed + 3^14*j := by
  let r := port p
  have cert : 0<r.form.constant ∧ 2^r.clock ∣ (arm r.high r.form).slope ∧
      endpoint (arm r.high r.form) r.clock=⟨r.seed,3^14⟩ := by
    fin_cases p <;> decide +kernel
  change shortcutStep^[r.clock] (side r.high (value r.form j))=_
  rw [←value_arm r.high r.form j cert.1,endpoint_value _ _ _ cert.2.1,cert.2.2]
  rfl

private def dest (u : Bool) : Form := if u then ⟨935,6561⟩ else ⟨107,729⟩

private theorem initial (u : Bool) (t : ℕ) :
    shortcutStep^[6] (side u (B t))=value (dest u) t := by
  let f : Form := ⟨82,576⟩
  have cert : 2^6 ∣ (arm u f).slope ∧ endpoint (arm u f) 6=dest u := by
    cases u <;> decide +kernel
  change shortcutStep^[6] (side u (value f t))=_
  rw [←value_arm u f t (by decide),endpoint_value _ _ _ cert.1,cert.2]

private def reindex (f : Form) (a s : ℕ) : Form := ⟨value f a,f.slope*s⟩
private theorem reindexed (f : Form) (a s n : ℕ) :
    value (reindex f a s) n=value f (a+s*n) := by
  unfold reindex value; dsimp only; ring

private theorem halving (k x : ℕ) : shortcutStep^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,show 2^(k+1)*x=2*(2^k*x) by rw [pow_succ]; ring]
    simpa [shortcutStep, show Even (2*(2^k*x)) from ⟨2^k*x, by ring⟩] using ih

private theorem odd_run {e x z : ℕ} (hp : 0<e) (eq : 3*z+1=2^e*x) :
    shortcutStep^[e] z=x := by
  cases e with
  | zero => omega
  | succ k =>
    have h : 3*z+1=2*(2^k*x) := eq.trans (by rw [pow_succ]; ring)
    have ne : ¬Even z := by rintro ⟨w,hw⟩; omega
    have step : shortcutStep z=2^k*x := by
      unfold shortcutStep
      rw [ite_eq_right ne,h,Nat.mul_div_cancel_left _ (by decide)]
    rw [Function.iterate_succ_apply,step,halving]

private def prev (f : Form) (e : ℕ) : Form := ⟨(2^e*f.constant-1)/3, 2^e*f.slope/3⟩
private def exactRun (f : Form) (e : ℕ) : Bool :=
  let g := prev f e
  decide (0<e ∧ 3*g.constant+1=2^e*f.constant ∧ 3*g.slope=2^e*f.slope)

private theorem prev_steps {f : Form} {e : ℕ} (ok : exactRun f e=true) (n : ℕ) :
    shortcutStep^[e] (value (prev f e) n)=value f n := by
  let g := prev f e
  change decide (0<e ∧ 3*g.constant+1=2^e*f.constant ∧ 3*g.slope=2^e*f.slope)=true at ok
  obtain ⟨pos,c,s⟩ := of_decide_eq_true ok
  apply odd_run pos
  change 3*(g.constant+g.slope*n)+1=2^e*(f.constant+f.slope*n)
  calc
    _ = (3*g.constant+1)+(3*g.slope)*n := by ring
    _ = _ := by rw [c,s]; ring

private def liftWord (f : Form) : List ℕ → Option Form
  | [] => some f
  | e :: es => if exactRun f e then liftWord (prev f e) es else none

private theorem word_steps {f g : Form} {es : List ℕ} (ok : liftWord f es=some g) (n : ℕ) :
    shortcutStep^[es.sum] (value g n)=value f n := by
  induction es generalizing f with
  | nil =>
    simp only [liftWord, Option.some.injEq] at ok
    subst g
    rfl
  | cons e es ih =>
    simp only [liftWord] at ok
    split at ok
    next pass =>
      rw [List.sum_cons,Function.iterate_add_apply,ih ok,prev_steps pass]
    next => contradiction

private def finish (g : Form) (tail : ℕ) : Form := ⟨2^tail*g.constant,2^tail*g.slope⟩

private theorem finish_steps (g : Form) (tail n : ℕ) :
    shortcutStep^[tail] (value (finish g tail) n)=value g n := by
  have eq : value (finish g tail) n=2^tail*value g n := by unfold finish value; dsimp only; ring
  rw [eq,halving]

private def offset (p : Port) (y : Form) := (y.constant-p.seed)/3^14
private def stride (y : Form) := y.slope/3^14

private def fits (p : Port) (y : Form) (a s : ℕ) : Bool :=
  let j := offset p y
  let k := stride y
  decide (p.seed+3^14*j=y.constant ∧ 3^14*k=y.slope ∧
    value p.form j < 2^98*B a ∧ p.form.slope*k ≤ 2^98*(576*s))

/-- Parameter reconstruction and the original price check use only the odd-run list. -/
def check (u : Bool) (a s : ℕ) (p : Fin 9) (runs : List ℕ) (tail : ℕ) : Bool :=
  match liftWord (reindex (dest u) a s) runs with
  | none => false
  | some g => fits (port p) (finish g tail) a s

theorem leaf {u : Bool} {a s : ℕ} (p : Fin 9) (runs : List ℕ) (tail : ℕ)
    (ok : check u a s p runs tail=true) : Covers u a s := by
  intro n
  let x := reindex (dest u) a s
  cases hx : liftWord x runs with
  | none => simp [check,←show x=reindex (dest u) a s from rfl,hx] at ok
  | some g =>
    let r := port p
    let y := finish g tail
    let j := offset r y
    let k := stride y
    have good : fits r y a s=true := by
      simpa only [check,←show x=reindex (dest u) a s from rfl,hx] using ok
    change decide (r.seed+3^14*j=y.constant ∧ 3^14*k=y.slope ∧
      value r.form j < 2^98*B a ∧ r.form.slope*k ≤ 2^98*(576*s))=true at good
    obtain ⟨cy,sy,roomA,roomS⟩ := of_decide_eq_true good
    let d := value r.form (j+k*n)
    have eq : r.seed+3^14*(j+k*n)=value y n := by
      unfold value; rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,cy,sy]
    have cost : d<2^98*B (a+s*n) := by
      have z := Nat.add_lt_add_of_lt_of_le roomA (Nat.mul_le_mul_right n roomS)
      calc
        d = value r.form j + (r.form.slope*k)*n := (reindexed r.form j k n).symm
        _ < _ := z
        _ = 2^98*B (a+s*n) := by unfold B; ring
    have hit : Meets (side u (B (a+s*n))) (side r.high d) := by
      refine ⟨6,runs.sum+tail+r.clock,?_⟩
      rw [initial,←reindexed (dest u) a s n]
      change value x n=shortcutStep^[runs.sum+tail+r.clock] (side r.high (value r.form (j+k*n)))
      rw [Function.iterate_add_apply,port_prefix p,eq,Function.iterate_add_apply,finish_steps,
        word_steps hx]
    refine ⟨d,port_member p (j+k*n),cost,?_⟩
    cases hv : r.high with
    | false => exact Or.inl (by simpa only [hv, show side false d = d from rfl] using hit)
    | true => exact Or.inr (by simpa only [hv, show side true d = 9*d-1 from rfl] using hit)

inductive Page where
  | row (port : Fin 9) (runs : List ℕ) (tail : ℕ)
  | node (zero one two : Page)

def audit (u : Bool) (a s : ℕ) : Page → Bool
  | .row p rs t => check u a s p rs t
  | .node z o t => audit u a (3*s) z && (audit u (a+s) (3*s) o && audit u (a+2*s) (3*s) t)

theorem covers {u : Bool} {a s : ℕ} (p : Page) (ok : audit u a s p=true) : Covers u a s := by
  induction p generalizing a s with
  | row i rs t => exact leaf i rs t ok
  | node z o t hz ho ht =>
    simp only [audit,Bool.and_eq_true] at ok
    exact fork (hz ok.1) (ho ok.2.1) (ht ok.2.2)

#print axioms leaf
#print axioms covers
end CollatzConjecture.Row314JointTernaryWord
