import Collatz.Community.Ledger.CommonPositivePredecessors
import Collatz.Community.Ledger.ForwardFreeHalving
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.Row314AdjacentMersenne
open Function
open OriginalPaidRayResidual (Merged)
open ForwardFreeHalving (iterate_pow_two)

private def first (k v : ℕ) := 2^k*v-1
private def middle (k v : ℕ) := 2^(k+1)*v-1

/-- The upper free link removes one clock and gives the unequal returns of the adjacent pair. -/
theorem returns {B k v : ℕ} (pos : 0<v) (eq : 32*B=3^(k+1)*v+5)
    (phase : (3^(k+1)*v)%4=3) :
    shortcutStep^[k+5] (first k v)=B ∧
    shortcutStep^[k+6] (middle k v)=9*B-1 := by
  obtain ⟨left,right⟩ := CommonPositivePredecessors.returns eq pos
  refine ⟨left,?_⟩
  have middleReturn : shortcutStep^[k+3] (middle k v) = shortcutStep^[2] (3^(k+1)*v-1) := by
    rw [show k+3=2+(k+1) by omega, iterate_add_apply, middle, iterate_pow_two _ _ pos]
  have upperReturn : shortcutStep^[k+4] (2^(k+2)*v-1) = shortcutStep^[2] (3*(3^(k+1)*v)-1) := by
    rw [show k+4=2+(k+2) by omega, iterate_add_apply, iterate_pow_two _ _ pos]
    have coefficient : (3:ℕ)^(k+2)*v=3*(3^(k+1)*v) := by
      rw [show k+2=(k+1)+1 by omega,pow_succ]
      ring
    rw [coefficient]
  have link := middleReturn.trans ((ForwardFreeHalving.two_meet _ phase).trans upperReturn.symm)
  rw [show k+6=3+(k+3) by omega,iterate_add_apply,link,
    ←iterate_add_apply,show 3+(k+4)=k+2+5 by omega]
  exact right

/-- The adjacent clocks at offset one are exactly a common-clock merger of the original comparison. -/
theorem adjacent_iff_merged {B k v : ℕ} (pos : 0<v) (eq : 32*B=3^(k+1)*v+5)
    (phase : (3^(k+1)*v)%4=3) :
    (∃ i, shortcutStep^[i] (first k v) = shortcutStep^[i+1] (middle k v)) ↔ Merged B := by
  obtain ⟨lo,hi⟩ := returns pos eq phase
  unfold Merged
  constructor
  · rintro ⟨i,e⟩
    refine ⟨i,?_⟩
    have shifted := congrArg (shortcutStep^[k+5]) e
    rw [←iterate_add_apply,←iterate_add_apply,
      show k+5+i=i+(k+5) by omega,show k+5+(i+1)=i+(k+6) by omega] at shifted
    rw [iterate_add_apply shortcutStep i (k+5),iterate_add_apply shortcutStep i (k+6),lo,hi] at shifted
    exact shifted
  · rintro ⟨i,e⟩
    refine ⟨i+(k+5),?_⟩
    rw [show i+(k+5)+1=i+(k+6) by omega,
      iterate_add_apply shortcutStep i (k+5),iterate_add_apply shortcutStep i (k+6),lo,hi]
    exact e

private theorem unequal_pow_two {a b i j : ℕ} (ha : a%2=1) (hb : b%2=1)
    (eq : a*2^i=b*2^j) : i=j := by
  have impossible {x y l m : ℕ} (odd : x%2=1) (lt : l < m) (e : x*2^l=y*2^m) : False := by
    have index : m=l+(m-l-1)+1 := by omega
    rw [index, pow_succ, pow_add] at e
    have e' : x*2^l = (y*2^(m-l-1)*2)*2^l := by rw [e]; ring
    have ex : x=y*2^(m-l-1)*2 := Nat.eq_of_mul_eq_mul_right (by positivity) e'
    omega
  exact le_antisymm (Nat.le_of_not_gt (fun lt => impossible hb lt eq.symm))
    (Nat.le_of_not_gt (fun lt => impossible ha lt eq))

/-- Uniform agreement of adjacent ordinary iterates on a whole arithmetic
progression must have clock difference one. -/
theorem uniform_clocks {k a s i j : ℕ} (ap : 0<a) (sp : 0<s)
    (hit : ∀ t, shortcutStep^[i] (first k (a+s*t)) =
      shortcutStep^[j] (middle k (a+s*t))) : j=i+1 := by
  have e0 := hit 0
  simp only [Nat.mul_zero,Nat.add_zero] at e0
  have e1 := hit (2^i*2^j)
  have low : first k (a+s*(2^i*2^j)) = first k a+ 2^i*((2^k*s)*2^j) := by
    unfold first
    have h : 0<(2:ℕ)^k*a := by positivity
    have h' : 2^k*(a+s*(2^i*2^j)) = 2^k*a+2^i*((2^k*s)*2^j) := by ring
    omega
  have upper : middle k (a+s*(2^i*2^j)) = middle k a + 2^j*((2^k*s)*2^(i+1)) := by
    unfold middle
    have h : 0<(2:ℕ)^(k+1)*a := by positivity
    have h' : 2^(k+1)*(a+s*(2^i*2^j)) = 2^(k+1)*a+2^j*((2^k*s)*2^(i+1)) := by
      simp only [pow_succ]
      ring
    omega
  rw [low,upper,shortcutIterate_add_pow,shortcutIterate_add_pow,e0,Nat.add_left_cancel_iff] at e1
  have e2 : shortcutSlope i (first k a)*2^j*(2^k*s) =
      shortcutSlope j (middle k a)*2^(i+1)*(2^k*s) := by
    rw [show shortcutSlope i (first k a)*2^j*(2^k*s) =
      shortcutSlope i (first k a)*((2^k*s)*2^j) by ring, e1]
    ring
  have e3 := Nat.eq_of_mul_eq_mul_right (by positivity : 0<(2:ℕ)^k*s) e2
  apply unequal_pow_two _ _ e3
  all_goals simp [shortcutSlope_eq_three_pow, Nat.pow_mod]

/-- Ternary depth one is available on every row-314 cofactor, including both
remaining families. A uniform fixed-clock link is an existing Paid merger. -/
theorem row314_old_paid {a s i j : ℕ} (sp : 0<s)
    (hit : ∀ t, shortcutStep^[i] (first 1 (291+1024*(a+s*t))) =
      shortcutStep^[j] (middle 1 (291+1024*(a+s*t)))) :
    ∀ (W : ℕ → ℕ) t, Row314CommonRank.Paid W (a+s*t) := by
  have clocks : j=i+1 := by
    apply uniform_clocks (k:=1) (a:=291+1024*a) (s:=1024*s) (by omega) (by omega)
    intro t
    have same : 291+1024*a+(1024*s)*t = 291+1024*(a+s*t) := by ring
    rw [same]
    exact hit t
  subst j
  intro W t
  let b := 82+288*(a+s*t)
  let v := 291+1024*(a+s*t)
  have eq : 32*b=3^(1+1)*v+5 := by dsimp [b,v]; omega
  have phase : (3^(1+1)*v)%4=3 := by dsimp [v]; omega
  have merged := (adjacent_iff_merged (by dsimp [v]; omega) eq phase).mp ⟨i,hit t⟩
  left
  simpa only [b, Row314CommonRank.parent] using merged

#print axioms returns
#print axioms adjacent_iff_merged
#print axioms uniform_clocks
#print axioms row314_old_paid
end CollatzConjecture.Row314AdjacentMersenne
