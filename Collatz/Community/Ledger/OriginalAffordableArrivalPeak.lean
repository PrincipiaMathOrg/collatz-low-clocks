import Collatz.Ledger.MixedResiduesMore

/-! # A finite inverse certificate forces a late physical excursion

The two coefficients describe every member of a target progression at once.
A legal inverse doubles them both or takes the unique odd predecessor. A leaf
certifies that every represented value already exceeds the chosen multiple
of its original target. All earlier nodes remain above a third of the target.
-/
namespace CollatzConjecture.OriginalAffordableArrivalPeak

open Function
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 8000

/-- `a+b*t` is the current reverse value over the original target `R+D*t`. -/
def inspect (K R D : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,a,b => decide (K*R<a ∧ K*D ≤ b)
  | n+1,a,b => if K*R<a ∧ K*D ≤ b then true else
      decide (R ≤ 3*a ∧ D ≤ 3*b ∧ b%3=0) && inspect K R D n (2*a) (2*b) &&
      (if (2*a)%3=1 then inspect K R D n ((2*a-1)/3) ((2*b)/3) else true)

private theorem high_value {K R D a b : ℕ} (high : K*R<a ∧ K*D ≤ b) (t : ℕ) :
    K*(R+D*t)<a+b*t := by
  rw [Nat.mul_add,←Nat.mul_assoc K D t]
  exact Nat.add_lt_add_of_lt_of_le high.1 (Nat.mul_le_mul_right t high.2)

private theorem low_value {R D a b : ℕ} (low : R ≤ 3*a ∧ D ≤ 3*b) (t : ℕ) :
    R+D*t ≤ 3*(a+b*t) := by
  rw [Nat.mul_add,←Nat.mul_assoc 3 b t]
  exact Nat.add_le_add low.1 (Nat.mul_le_mul_right t low.2)

private theorem sound {K R D n a b t y j : ℕ} (check : inspect K R D n a b=true)
    (cheap : 3*y<R+D*t) (visit : T^[j] y=a+b*t) :
    ∃ i ≤ j, j ≤ i+n ∧ K*(R+D*t)<T^[i] y := by
  induction n generalizing a b j with
  | zero =>
    have high : K*R<a ∧ K*D ≤ b := by simpa only [inspect,decide_eq_true_eq] using check
    exact ⟨j,le_rfl,by omega,visit ▸ high_value high t⟩
  | succ n ih =>
    rw [inspect] at check
    split at check <;> rename_i flag
    · exact ⟨j,le_rfl,by omega,visit ▸ high_value flag t⟩
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨lo,sc,digits⟩,even⟩,odd⟩:=check
      cases j with
      | zero =>
        change y=a+b*t at visit
        exact (cheap.not_ge (visit ▸ low_value ⟨lo,sc⟩ t)).elim
      | succ j =>
        let x:=T^[j] y
        have stop : T x=a+b*t := by simpa only [iterate_succ_apply'] using visit
        have finish (hit : ∃ i ≤ j, j ≤ i+n ∧ K*(R+D*t)<T^[i] y) :
            ∃ i ≤ j+1, j+1 ≤ i+(n+1) ∧ K*(R+D*t)<T^[i] y := by
          obtain ⟨i,first,late,peak⟩:=hit
          exact ⟨i,by omega,by omega,peak⟩
        by_cases par : Even x
        · have dbl : x=2*T x := by rw [shortcutStep,ite_eq_left par];rw [Nat.even_iff] at par;omega
          have next : x=2*a+(2*b)*t := calc
            _ = 2*T x := dbl
            _ = _ := by rw [stop];ring
          exact finish (ih even next)
        · have dbl : 3*x+1=2*T x := by rw [shortcutStep,ite_eq_right par];rw [Nat.even_iff] at par;omega
          obtain ⟨q,bq⟩:=Nat.dvd_of_mod_eq_zero digits
          have twice : 2*b=3*(2*q) := by rw [bq];ring
          have step : 3*x+1=2*a+3*((2*q)*t) := calc
            _ = 2*T x := dbl
            _ = _ := by rw [stop,bq];ring
          have allowed : (2*a)%3=1 := by omega
          have code : inspect K R D n ((2*a-1)/3) ((2*b)/3)=true := by simpa only [ite_eq_left allowed] using odd
          have value : 2*a=3*((2*a-1)/3)+1 := by omega
          have next : x=(2*a-1)/3+((2*b)/3)*t := by
            rw [twice,Nat.mul_div_cancel_left _ (by decide : 0<3)]
            omega
          exact finish (ih code next)

/-- Every inexpensive ordinary arrival has an actual physical iterate above
`K*X` during its last `n` steps. No clock or parity-count hypothesis appears. -/
theorem of_certificate {K R D n X j y : ℕ} (check : inspect K R D n R D=true)
    (address : ∃ t, X=R+D*t) (cheap : 3*y<X) (visit : T^[j] y=X) :
    ∃ i ≤ j, j ≤ i+n ∧ K*X<T^[i] y := by
  obtain ⟨t,rfl⟩:=address
  exact sound check cheap visit

/-- Moving one step backward can increase a positive value by at most two. -/
theorem reverse_bound (j y : ℕ) : y ≤ 2^j*T^[j] y := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have once : y ≤ 2*T y := by
      unfold shortcutStep;split <;> rename_i par <;> rw [Nat.even_iff] at par <;> omega
    calc
      _ ≤ 2*T y := once
      _ ≤ 2*(2^j*T^[j] (T y)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by rw [iterate_succ_apply,pow_succ',Nat.mul_assoc]

#print axioms of_certificate
end CollatzConjecture.OriginalAffordableArrivalPeak
