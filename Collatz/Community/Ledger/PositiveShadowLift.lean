import Collatz.Community.Ledger.SignedOrbitRatio
namespace CollatzConjecture.PositiveShadowLift
open Function SignedOrbitRatio
set_option maxHeartbeats 1000000

/-- The dyadic coefficient at the end of a specified prefix is the sum of
the positive endpoint and the magnitude of its negative shadow. -/
theorem sum {p n s w : ℕ} (pos : 0<s) (shape : n+s=2^p*w) :
    shortcutStep^[p] n+neg^[p] s=shortcutSlope p n*w := by
  induction p generalizing n s w with
  | zero => simpa [shortcutSlope] using shape
  | succ p ih =>
    rw [pow_succ',Nat.mul_assoc] at shape
    let f:=if Even n then 1 else 3
    have step : shortcutStep n+neg s=2^p*(f*w) := by
      by_cases ev : Even n
      · have es : Even s := by rw [Nat.even_iff] at ev ⊢;omega
        rw [shortcutStep,ite_eq_left ev,neg,ite_eq_left es]
        change n/2+s/2=2^p*((if Even n then 1 else 3)*w)
        rw [ite_eq_left ev,one_mul];rw [Nat.even_iff] at ev es;omega
      have es : ¬Even s := by rw [Nat.even_iff] at ev ⊢;omega
      rw [shortcutStep,ite_eq_right ev,neg,ite_eq_right es]
      change (3*n+1)/2+(3*s-1)/2=2^p*((if Even n then 1 else 3)*w)
      rw [ite_eq_right ev,show 2^p*(3*w)=3*(2^p*w) by ring]
      rw [Nat.even_iff] at ev es;omega
    have ps : 0<neg s := by unfold neg;split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega
    rw [iterate_succ_apply,iterate_succ_apply,ih ps step,shortcutSlope]
    dsimp only [f];ring

theorem lift {p n s w : ℕ} (pos : 0<s) (shape : n+s=2^p*w) (v : ℕ) :
    shortcutStep^[p] (n+2^p*(w*v))+neg^[p] s=(v+1)*(shortcutStep^[p] n+neg^[p] s) := by
  have h:=sum pos shape
  rw [shortcutIterate_add_pow]
  calc
    _ = shortcutStep^[p] n+neg^[p] s+(shortcutSlope p n*w)*v := by ring
    _ = _ := by rw [←h];ring

private def states : List ℕ := [1430,715,1072,536,268,134,67,100,50,25,37,55,82,41,61,91,136,68,34,17]

theorem bounded (p : ℕ) : neg^[p] 1430 ≤ 1430 := by
  have chk : states.all (fun x => decide (x≤1430) && states.contains (neg x))=true := by decide +kernel
  have aux (j d : ℕ) (mem : d∈states) : neg^[j] d≤1430 := by
    have ok:=List.all_eq_true.mp chk d mem
    have step : d≤1430 ∧ neg d∈states := by simpa using ok
    induction j generalizing d with
    | zero => exact step.1
    | succ j ih =>
      rw [iterate_succ_apply]
      exact ih _ step.2 (List.all_eq_true.mp chk _ step.2) (by simpa using List.all_eq_true.mp chk _ step.2)
  exact aux p _ (by decide +kernel)

#print axioms sum
#print axioms lift
#print axioms bounded
end CollatzConjecture.PositiveShadowLift
