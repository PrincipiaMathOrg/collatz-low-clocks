import Collatz.Ledger.PowerHartDrift
import Collatz.Ledger.PowerHartMerge

/-!
# Either there is a definite expected drop or a bounded merger

The cutoff is uniform in the absolute exponents and intercepts of
both arms. The merger theorem is applied only to the relative type.
-/
namespace CollatzConjecture.PowerHart
open PowerPairTransfer (Inv)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 23000000

variable {P : ℕ → Prop} {q : ℕ} (x y : Arm)

def after (q a b : ℕ) : ℝ :=
  (price (x.child a 0) (y.child b 0) q + price (x.child a 1) (y.child b 1) q)/2

theorem after_swap (q a b : ℕ) : after x y q a b=after y x q b a := by
  unfold after
  rw [price_swap (x.child a 0),price_swap (x.child a 1)]

theorem ordinary_cost (h : x.i ≤ y.i) (q : ℕ) :
    after x y q 0 0 ≤ price x y q+weight q+100-3*spread x y := by
  have e (r : ℕ):=mul_le_mul_of_nonneg_left (height_upper x y r) (weight_pos q).le
  unfold after price
  linarith only [e 0,e 1,ordinary_spread x y h 0]

theorem bound_ordinary (q : ℕ) : after x y q 0 0 ≤ price x y q+weight q+100 := by
  rcases le_total x.i y.i with h|h
  · linarith only [ordinary_cost x y h q,spread_nonneg x y]
  rw [after_swap,price_swap x y]
  linarith only [ordinary_cost y x h q,spread_nonneg y x]

theorem distant (h : x.i < y.i) (z : 100 ≤ spread x y) (q : ℕ) :
    after x y q 0 0 ≤ price x y q-1 := by
  have e:=congrArg (fun t : ℝ => weight q*t) (height_change x y 0 (by omega))
  unfold after price
  push_cast at e
  linarith only [e,z,ordinary_spread x y h.le 0]

theorem speed (h : x.i+q+1 ≤ y.i) (p : 0<q) (z : spread x y ≤ 100) :
    after x y q q 0 ≤ price x y q-1 := by
  have e:=congrArg (fun t : ℝ => weight q*t) (height_change x y q h)
  have a : (1:ℝ) ≤ q := by exact_mod_cast p
  have d : weight q ≤ weight q*q := le_mul_of_one_le_right (weight_pos q).le a
  have f (r : ℕ) : spread (x.child q r) (y.child 0 r) ≤ weight q/300+1 := by
    have c:=mul_le_mul_of_nonneg_left z (show 0 ≤ (3:ℝ)^(q+1) by positivity)
    unfold weight
    linarith only [fast_spread x y (by omega) q 0 r,c]
  have w : 30000 ≤ weight q := by
    unfold weight
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold after price
  linarith only [e,d,f 0,f 1,w,spread_nonneg x y]

theorem offset_size (k : ℕ) (h : y.i=x.i+k) :
    |(offset x y k:ℝ)| = 3^k*vol x y := by
  have a : x.i ≤ y.i := by omega
  have l : y.slope=x.slope*3^k := by unfold Arm.slope;rw [h,pow_add]
  have b:=x.slope_pos
  have r : 0 < (3:ℝ)^k := by positivity
  rw [vol,size,min_eq_left (x.slope_mono y a),←mul_assoc,←abs_of_pos (mul_pos r b),
    dist,abs_sub_comm x.origin,←abs_mul]
  unfold offset Arm.origin
  push_cast
  rw [l]
  congr 1
  field_simp
  <;> ring

def box (q : ℕ) : ℝ := 3^q * (weight q+100)^2

theorem boxed (k : ℕ) (h : y.i=x.i+k) (l : k ≤ q)
    (z : spread x y ≤ weight q+100) : |(offset x y k:ℝ)| ≤ box q := by
  rw [offset_size x y k h,←spread_sq,box]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l)
    (pow_le_pow_left₀ (spread_nonneg x y) z _) (by positivity) (by positivity)

def Choice (P : ℕ → Prop) (q L : ℕ) (x y : Arm) : Prop :=
    (∃ a b, Rule P a ∧ Rule P b ∧ after x y q a b ≤ price x y q-1) ∨
    ∃ d, d ≤ L ∧ Hit P x y d

theorem choice_swap {L : ℕ} (v : Choice P q L x y) : Choice P q L y x := by
  rcases v with ⟨a,b,g,u,h⟩|⟨d,l,t,r,e⟩
  · exact .inl ⟨b,a,u,g,by rw [after_swap,price_swap y x];exact h⟩
  exact .inr ⟨d,l,t,r,fun n => (e n).symm⟩

theorem choices (inv : Inv P) (p : 0 < q) (fast : Rule P q) :
    ∃ L, ∀ x y : Arm, Choice P q L x y := by
  obtain ⟨B,b⟩:=exists_nat_gt (box q)
  obtain ⟨L,t⟩:=uniform_duration q B
  have sorted (x y : Arm) (h : x.i ≤ y.i) : Choice P q L x y := by
    by_cases a : x.i+q+1 ≤ y.i
    · rcases le_total 100 (spread x y) with z|z
      · exact .inl ⟨0,0,usual inv,usual inv,distant x y (by omega) z q⟩
      exact .inl ⟨q,0,fast,usual inv,speed x y a p z⟩
    rcases le_total (weight q+100) (spread x y) with z|z
    · exact .inl ⟨0,0,usual inv,usual inv,by
        linarith only [ordinary_cost x y h q,z,weight_pos q]⟩
    let k:=y.i-x.i
    have e : y.i=x.i+k := by omega
    have l : k ≤ q := by omega
    have c : |offset x y k| ≤ (B:ℤ) := by
      have f:=(boxed x y k e l z).trans b.le
      exact_mod_cast f
    exact .inr ⟨_,t k l _ c,serves inv x y e⟩
  refine ⟨L,fun x y => ?_⟩
  rcases le_total x.i y.i with h|h
  · exact sorted x y h
  exact choice_swap y x (sorted y x h)

#print axioms bound_ordinary
#print axioms distant
#print axioms speed
#print axioms boxed
#print axioms choices
end
end CollatzConjecture.PowerHart
