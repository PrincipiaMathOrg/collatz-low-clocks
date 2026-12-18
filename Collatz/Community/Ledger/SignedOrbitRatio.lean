import Collatz.Ledger.ShortcutOddCountMoment

namespace CollatzConjecture.SignedOrbitRatio
open Function

/-- Magnitude of one shortcut step on a negative integer. -/
def neg (d : ℕ) := if Even d then d/2 else (3*d-1)/2

private theorem step {n d j : ℕ} (hd : 0<d) (cong : 2^(j+1) ∣ n+d) :
    0<neg d ∧ 2^j ∣ shortcutStep n+neg d ∧ n*neg d≤d*shortcutStep n := by
  obtain ⟨w,eq⟩:=cong
  rw [pow_succ',Nat.mul_assoc] at eq
  by_cases ev : Even n
  · have ed : Even d := by rw [Nat.even_iff] at ev ⊢;omega
    obtain ⟨a,ha⟩:=ev
    obtain ⟨b,hb⟩:=ed
    have out : shortcutStep n=a := by rw [shortcutStep,ite_eq_left ⟨a,ha⟩];omega
    have nd : neg d=b := by rw [neg,ite_eq_left ⟨b,hb⟩];omega
    rw [out,nd]
    refine ⟨by omega,⟨w,by omega⟩,?_⟩
    rw [ha,hb];ring_nf;exact le_rfl
  have nd : n=2*(n/2)+1 := by rw [Nat.even_iff] at ev;omega
  have dd : d=2*(d/2)+1 := by omega
  have ed : ¬Even d := by rw [Nat.even_iff];omega
  let a:=n/2
  let b:=d/2
  have nf : n=2*a+1 := nd
  have df : d=2*b+1 := dd
  have out : shortcutStep n=3*a+2 := by rw [shortcutStep,ite_eq_right ev];omega
  have sg : neg d=3*b+1 := by rw [neg,ite_eq_right ed];omega
  rw [out,sg]
  refine ⟨by omega,⟨3*w,?_⟩,?_⟩
  · rw [show 2^j*(3*w)=3*(2^j*w) by ring];omega
  rw [nf,df];nlinarith

/-- Before the original dyadic precision expires, the ratio of the positive
trajectory to the magnitude of its negative shadow cannot decrease. -/
theorem ratio {n d j : ℕ} (hd : 0<d) (cong : 2^j ∣ n+d) :
    n*neg^[j] d≤d*shortcutStep^[j] n := by
  induction j generalizing n d with
  | zero => change n*d≤d*n;rw [Nat.mul_comm]
  | succ j ih =>
    obtain ⟨he,dv,one⟩:=step hd cong
    have two:=ih he dv
    rw [iterate_succ_apply,iterate_succ_apply]
    apply Nat.le_of_mul_le_mul_right _ he
    calc
      n*neg^[j] (neg d)*neg d = (n*neg d)*neg^[j] (neg d) := by ring
      _ ≤ (d*shortcutStep n)*neg^[j] (neg d) := Nat.mul_le_mul_right _ one
      _ = d*(shortcutStep n*neg^[j] (neg d)) := by ring
      _ ≤ d*(neg d*shortcutStep^[j] (shortcutStep n)) := Nat.mul_le_mul_left _ two
      _ = d*shortcutStep^[j] (shortcutStep n)*neg d := by ring

private theorem closed_floor (S : List ℕ) (z : ℕ)
    (check : S.all (fun x => decide (z≤x) && S.contains (neg x))=true)
    {d : ℕ} (mem : d∈S) (j : ℕ) : z≤neg^[j] d := by
  have cert (x : ℕ) (hx : x∈S) : z≤x ∧ neg x∈S := by
    have ok:=(List.all_eq_true.mp check) x hx
    simpa using ok
  induction j generalizing d with
  | zero => exact (cert d mem).1
  | succ j ih => rw [iterate_succ_apply];exact ih (cert d mem).2

private def fiveStates : List ℕ := [5,7,10,20,40,80,107,143,160,214,286,320,427,509,572,640,763,854,1018,1144,2036,4072,8144,9653,10859,12871,14479,16288,19306,21718]

theorem five {d : ℕ} (h : d=854 ∨ d=12871 ∨ d=5) (j : ℕ) : 5≤neg^[j] d := by
  apply closed_floor fiveStates 5 (by decide +kernel) _ j
  rcases h with rfl|rfl|rfl <;> decide +kernel

private def seventeenStates : List ℕ := [17,25,34,37,41,50,55,61,67,68,82,91,100,134,136,268,536,715,1072,1430]

theorem seventeen {d : ℕ} (h : d=1430 ∨ d=17) (j : ℕ) : 17≤neg^[j] d := by
  apply closed_floor seventeenStates 17 (by decide +kernel) _ j
  rcases h with rfl|rfl <;> decide +kernel

#print axioms ratio
#print axioms five
#print axioms seventeen
end CollatzConjecture.SignedOrbitRatio
