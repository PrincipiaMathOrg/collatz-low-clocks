import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Ray40ReverseSlopeFloor
open Function
set_option maxHeartbeats 6000000

private theorem slope_succ (n x : ℕ) :
    shortcutSlope (n+1) x =
      (if Even x then 1 else 3) * shortcutSlope n (shortcutStep x) := rfl

/-- A positive affine part of any shortcut word is at most its actual output. -/
theorem affine_below (n x : ℕ) : shortcutSlope n x*x ≤ 2^n*shortcutStep^[n] x := by
  induction n generalizing x with
  | zero => simp [shortcutSlope]
  | succ n ih =>
    let f : ℕ := if Even x then 1 else 3
    have step : f*x ≤ 2*shortcutStep x := by
      dsimp only [f,shortcutStep]
      simp only [Nat.even_iff]
      split_ifs <;> omega
    rw [slope_succ,iterate_succ_apply shortcutStep n x,pow_succ' (2:ℕ) n]
    change (f*shortcutSlope n (shortcutStep x))*x ≤ (2*2^n)*shortcutStep^[n] (shortcutStep x)
    calc
      _ = shortcutSlope n (shortcutStep x)*(f*x) := by ring
      _ ≤ shortcutSlope n (shortcutStep x)*(2*shortcutStep x) := Nat.mul_le_mul_left _ step
      _ = 2*(shortcutSlope n (shortcutStep x)*shortcutStep x) := by ring
      _ ≤ 2*(2^n*shortcutStep^[n] (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

private theorem one_pairs (m : ℕ) : shortcutStep^[2*m] 1=1 ∧ shortcutSlope (2*m) 1=3^m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    constructor
    · rw [show 2*(m+1)=2*m+2 by ring,iterate_add_apply shortcutStep (2*m) 2,
        show shortcutStep^[2] 1=1 by decide +kernel,ih.1]
    · rw [show 2*(m+1)=2*m+1+1 by ring,slope_succ,
        show shortcutStep 1=2 by decide +kernel,slope_succ,show shortcutStep 2=1 by decide +kernel]
      simp only [ite_eq_right (show ¬Even (1:ℕ) by decide),ite_eq_left (show Even (2:ℕ) by decide),
        one_mul,ih.2,pow_succ' (3:ℕ) m]

/-- A nonempty forward word taking a positive unit base to 1 has inverse
slope at least 4/3. Equality occurs for the two-step word at base 1. -/
theorem four_thirds {n d : ℕ} (np : 0 < n) (unit : d%9=1)
    (hit : shortcutStep^[n] d=1) : 4*shortcutSlope n d ≤ 3*2^n := by
  by_cases base : d=1
  · subst d
    have parity : n%2=0 := by
      by_contra odd
      obtain ⟨m,eq⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
      rw [eq,iterate_succ_apply', (one_pairs m).1,show shortcutStep 1=2 by decide +kernel] at hit
      omega
    obtain ⟨m,eq⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    have positive : 1 ≤ m := by omega
    rw [eq,(one_pairs m).2,pow_mul (2:ℕ) 2 m]
    obtain ⟨s,rfl⟩ : ∃ s, m=s+1 := ⟨m-1,by omega⟩
    rw [pow_succ' (3:ℕ),show (2:ℕ)^2=4 by decide,pow_succ' (4:ℕ)]
    calc
      _ = 12*3^s := by ring
      _ ≤ 12*4^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by ring
  · have size : 10 ≤ d := by omega
    have bound := affine_below n d
    rw [hit,mul_one] at bound
    calc
      _ ≤ (3*d)*shortcutSlope n d := Nat.mul_le_mul_right _ (by omega)
      _ = 3*(shortcutSlope n d*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bound

#print axioms affine_below
#print axioms four_thirds
end CollatzConjecture.Ray40ReverseSlopeFloor

namespace CollatzConjecture.Ray40ReverseSlopeFloor

open Function

private theorem even_double {x : ℕ} (e : Even x) : x = 2 * shortcutStep x := by
  rw [shortcutStep, ite_eq_left e]
  rw [Nat.even_iff] at e
  omega

private theorem odd_triple {x : ℕ} (o : ¬Even x) : 2 * shortcutStep x = 3 * x + 1 := by
  rw [shortcutStep, ite_eq_right o]
  rw [Nat.even_iff] at o
  omega

/-- A high ternary perturbation of a positive endpoint can be removed from
a reverse word while preserving a prescribed ternary factor in its slope. -/
theorem positive_inverse_lift (j r : ℕ) {x a delta : ℕ} (aPos : 0 < a)
    (large : 3^(j+r) ∣ delta) (hit : (shortcutStep^[j]) x = a + delta) :
    ∃ x₀ g : ℕ, 0 < x₀ ∧ 3^r ∣ g ∧ x = x₀ + 2^j*g ∧
      (shortcutStep^[j]) x₀ = a ∧ delta = shortcutSlope j x₀ * g := by
  induction j generalizing r x with
  | zero =>
    have address : x = a + delta := hit
    exact ⟨a, delta, aPos, by simpa only [Nat.zero_add] using large,
      by simpa only [pow_zero,one_mul] using address, rfl,
      by change delta = 1*delta; simp only [one_mul]⟩
  | succ j ih =>
    have nextHit : (shortcutStep^[j]) (shortcutStep x) = a + delta := by
      rw [← iterate_succ_apply shortcutStep]
      exact hit
    have nextDiv : 3^(j+(r+1)) ∣ delta := by
      rw [show j+(r+1)=j+1+r by omega]
      exact large
    obtain ⟨a₀, g, pos, gdiv, addr, rest, offset⟩ :=
      ih (r+1) nextDiv nextHit
    have divAt : 3^r ∣ g := dvd_trans (Nat.pow_dvd_pow 3 (Nat.le_succ _)) gdiv
    by_cases even : Even x
    · have even₀ : Even (2*a₀) := ⟨a₀, by ring⟩
      have step : shortcutStep (2*a₀) = a₀ := by
        rw [shortcutStep, ite_eq_left even₀, Nat.mul_div_cancel_left _ (by decide)]
      refine ⟨2*a₀, g, by omega, divAt, ?_, ?_, ?_⟩
      · rw [even_double even, addr, pow_succ]
        ring
      · rw [iterate_succ_apply,step]
        exact rest
      · rw [slope_succ,ite_eq_left even₀,step,one_mul]
        exact offset
    · obtain ⟨u,sized⟩ := gdiv
      let b := 3^r*u
      have gEq : g = 3*b := by rw [sized,pow_succ']; unfold b; ring
      have nextEquation : 2*a₀ + 3*(2^(j+1)*b) = 3*x + 1 := calc
        _ = 2*(a₀+2^j*g) := by rw [gEq,pow_succ]; ring
        _ = 2*shortcutStep x := congrArg (2*·) addr.symm
        _ = _ := odd_triple even
      let x₀ := (2*a₀-1)/3
      have inverse : 2*a₀ = 3*x₀+1 := by unfold x₀; omega
      have positive₀ : 0 < x₀ := by omega
      have odd₀ : ¬Even x₀ := by rw [Nat.even_iff]; omega
      have step : shortcutStep x₀ = a₀ := by
        rw [shortcutStep, ite_eq_right odd₀, ← inverse, Nat.mul_div_cancel_left _ (by decide)]
      refine ⟨x₀,b,positive₀,⟨u,rfl⟩, ?_, ?_, ?_⟩
      · rw [inverse] at nextEquation
        omega
      · rw [iterate_succ_apply,step]
        exact rest
      · rw [slope_succ,ite_eq_right odd₀,step,offset,gEq]
        ring

/-- An inverse unit reaching the actual lower arm by a nonempty word
has size at least four thirds of the ternary perturbation. -/
theorem positive_unit_inverse_size {j d q : ℕ} (jp : 0 < j)
    (stable : 3^(j+2) ∣ q) (unit : d%9=1) (hit : (shortcutStep^[j]) d = 1+q) :
    4*q ≤ 3*d := by
  obtain ⟨d₀,g,_,div,addr,base,slope⟩ :=
    positive_inverse_lift j 2 (by decide) stable hit
  have finite : 9 ∣ 2^j*g := dvd_mul_of_dvd_right div _
  have same : d ≡ d₀ [MOD 9] := by
    rw [addr]
    simpa only [Nat.add_zero] using (Nat.ModEq.refl d₀).add finite.modEq_zero_nat
  have unit₀ : d₀%9=1 := (show d%9=d₀%9 from same).symm.trans unit
  have low := Nat.mul_le_mul_right g (four_thirds jp unit₀ base)
  calc
    _ = (4*shortcutSlope j d₀)*g := by rw [slope]; ring
    _ ≤ (3*2^j)*g := low
    _ ≤ _ := by rw [addr,Nat.mul_add,Nat.mul_assoc]; exact Nat.le_add_left _ _

/-- Even without the unit condition, a pure inverse of the upper endpoint
is at least three halves of the cofactor under the same ternary stability. -/
theorem positive_inverse_upper_size {j d q : ℕ}
    (stable : 3^(j+2) ∣ q) (hit : (shortcutStep^[j]) d = 2+3*q) :
    3*q ≤ 2*d := by
  have div : 3^(j+2) ∣ 3*q := dvd_mul_of_dvd_right stable _
  obtain ⟨d₀,g,pos,_,addr,base,slope⟩ :=
    positive_inverse_lift j 2 (by decide) div hit
  have poly := affine_below j d₀
  rw [base] at poly
  have mul : shortcutSlope j d₀ ≤ shortcutSlope j d₀ * d₀ :=
    Nat.le_mul_of_pos_right _ pos
  calc
    _ = shortcutSlope j d₀ * g := slope
    _ ≤ (2^j*2)*g := Nat.mul_le_mul_right g (mul.trans poly)
    _ = 2*(2^j*g) := by ring
    _ ≤ _ := by rw [addr,Nat.mul_add]; exact Nat.le_add_left _ _

/-- An affordable-sized charged unit cannot enter the lower endpoint
by a nonempty reverse word, or enter the upper endpoint directly. -/
theorem inverse_endpoint_rigidity {j d q : ℕ}
    (stable : 3^(j+2) ∣ q) (unit : d%9=1)
    (size : 10000000000*d < 10199358519*q) :
    ((shortcutStep^[j]) d = 1+q → j=0 ∧ d=1+q) ∧
      (shortcutStep^[j]) d ≠ 2+3*q := by
  constructor
  · intro hit
    by_cases h : j=0
    · exact ⟨h, by simpa only [h,iterate_zero,id_eq] using hit⟩
    have bound := positive_unit_inverse_size (Nat.pos_of_ne_zero h) stable unit hit
    omega
  · intro hit
    have bound := positive_inverse_upper_size stable hit
    omega

#print axioms positive_inverse_lift
#print axioms positive_unit_inverse_size
#print axioms positive_inverse_upper_size
#print axioms inverse_endpoint_rigidity
end CollatzConjecture.Ray40ReverseSlopeFloor
