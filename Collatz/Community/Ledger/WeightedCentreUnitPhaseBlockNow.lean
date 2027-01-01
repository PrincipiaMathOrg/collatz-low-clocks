import Collatz.Community.Ledger.WeightedCentreCommonUnitPrefixNow

namespace CollatzConjecture.WeightedCentreUnitPhaseBlockNow
open Function TriplingNineStackedThree BoundedActualInversePrefixNow
open WeightedCentreCommonUnitPrefixNow
set_option maxHeartbeats 5000000

def base (ix x : ℕ) : ℕ := (2^ix*x-1)/3
def out (K ix x : ℕ) : ℕ := 2^(K-ix)*base ix x

/-- An inverse one-odd word is legal on the entire input mod-three
cylinder. Unit-output status uses the next digit, but integrality,
positivity and the actual contact do not require that digit. -/
theorem whole_mod_three (K ix x r : ℕ) (hi : 0 < ix) (hK : ix ≤ K)
    (hx : 0<x) (hm : x%3=r%3) (hr : (2^ix*r)%3=1) :
    0<out K ix x ∧ shortcutStep^[K] (out K ix x)=x ∧
      3*out K ix x+2^(K-ix)=2^K*x := by
  have hz : (2^ix*x)%3=1 := by
    rw [Nat.mul_mod (2^ix) x 3,hm,←Nat.mul_mod]
    exact hr
  have h2 : (2:ℕ)≤2^ix := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hi
  have hh : 2≤2^ix*x := by
    calc
      2≤2^ix := h2
      _=2^ix*1 := by ring
      _≤2^ix*x := Nat.mul_le_mul_left _ (by omega)
  have hb : 3*base ix x+1=2^ix*x := by unfold base;omega
  have hp : 0<base ix x := by omega
  unfold out
  refine ⟨by positivity,?_,?_⟩
  · rw [show K=ix+(K-ix) by omega,iterate_add_apply]
    have he : ix+(K-ix)-ix=K-ix := by omega
    rw [he,shortcutIterate_two_pow_mul]
    exact inverse_block _ _ _ hi hb
  · calc
      _=2^(K-ix)*(3*base ix x+1) := by ring
      _=2^(K-ix)*(2^ix*x) := by rw [hb]
      _=2^K*x := by rw [←mul_assoc,←pow_add,show K-ix+ix=K by omega]

/-- The cleared balance itself fixes the legal inverse-odd input
digit; cancel the even padding modulo three. -/
theorem index_residue (K ix x X : ℕ) (hiK : ix ≤ K)
    (hb : 3*X+2^(K-ix)=2^K*x) :
    (2^ix*x)%3=1 := by
  have hpow : (2:ℕ)^(K-ix)%3≠0 := by
    simpa only [mul_one] using even_pad_unit (K-ix) 1 (by decide)
  have hm : (2^(K-ix)*(2^ix*x))%3=2^(K-ix)%3 := by
    rw [←mul_assoc,←pow_add,show K-ix+ix=K by omega,←hb]
    omega
  rw [Nat.mul_mod] at hm
  have hcases : (2:ℕ)^(K-ix)%3=1 ∨ (2:ℕ)^(K-ix)%3=2 := by omega
  rcases hcases with h|h <;> rw [h] at hm <;> omega

/-- The one odd is counted literally, including the two even pads.
This distinguishes an actual one-odd word from an arbitrary contact. -/
theorem one_count_of_balance (K ix x u : ℕ) (hi : 0 < ix) (hiK : ix ≤ K)
    (hb : 3*u+1=2^ix*x) :
    shortcutOddCount K (2^(K-ix)*u)=1 := by
  let e := ix-1
  have he : ix=e+1 := by dsimp [e];omega
  have hb' : 3*u+1=2*(2^e*x) := by
    rw [he,pow_succ] at hb
    nlinarith only [hb]
  have hu : u%2=1 := by omega
  have hs : shortcutStep u=2^e*x := shortcutStep_eq_iff.mpr (Or.inr ⟨hu,hb'⟩)
  have hon : shortcutOddCount ix u=1 := by
    rw [he,shortcutOddCount_succ_mod,hs,shortcutOddCount_two_pow_mul,hu]
  calc
    _=shortcutOddCount ((K-ix)+ix) (2^(K-ix)*u) := by rw [show K-ix+ix=K by omega]
    _=shortcutOddCount (K-ix) (2^(K-ix)*u)+
        shortcutOddCount ix (shortcutStep^[K-ix] (2^(K-ix)*u)) := shortcutOddCount_iterate_add _ _ _
    _=1 := by rw [shortcutOddCount_two_pow_mul,shortcutIterate_two_pow_mul,hon,zero_add]

theorem whole_mod_three_count (K ix x r : ℕ) (hi : 0 < ix) (hK : ix ≤ K)
    (hx : 0<x) (hm : x%3=r%3) (hr : (2^ix*r)%3=1) :
    shortcutOddCount K (out K ix x)=1 := by
  have hz : (2^ix*x)%3=1 := by
    rw [Nat.mul_mod (2^ix) x 3,hm,←Nat.mul_mod]
    exact hr
  have hb : 3*base ix x+1=2^ix*x := by unfold base;omega
  exact one_count_of_balance K ix x (base ix x) hi hK hb

/-- General common-clock literal lift, with a fixed output residue
on a mod-nine lookahead cylinder. -/
theorem lift_nine (K ix x r : ℕ) (hi : 0 < ix) (hK : ix ≤ K)
    (hx : x%9=r) (hr : 0<base ix r) (hu : base ix r%3≠0)
    (hb : 3*base ix r+1=2^ix*r) :
    0<out K ix x ∧ (out K ix x)%3≠0 ∧
      shortcutStep^[K] (out K ix x)=x ∧
      3*out K ix x+2^(K-ix)=2^K*x ∧
      (out K ix x)%3=(out K ix r)%3 := by
  let u := base ix r+3*(2^ix*(x/9))
  have hdec : x=r+9*(x/9) := by omega
  have hbal : 3*u+1=2^ix*x := by
    dsimp [u]
    calc
      _=(3*base ix r+1)+9*(2^ix*(x/9)) := by ring
      _=2^ix*(r+9*(x/9)) := by rw [hb];ring
      _=_ := by rw [←hdec]
  have hpos : 0<u := by dsimp [u];omega
  have hunit : u%3≠0 := by dsimp [u];omega
  have he : base ix x=u := by unfold base;omega
  obtain ⟨hX,hXu,hT,hB⟩ := pad_block ix K x u hi hK hpos hunit hbal
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [out,he] using hX
  · simpa only [out,he] using hXu
  · simpa only [out,he] using hT
  · simpa only [out,he] using hB
  · have e : out K ix x=out K ix r+3*(2^(K-ix)*(2^ix*(x/9))) := by
      unfold out
      rw [he]
      dsimp [u]
      ring
    rw [e]
    omega

#print axioms whole_mod_three
#print axioms index_residue
#print axioms one_count_of_balance
#print axioms whole_mod_three_count
#print axioms lift_nine
end CollatzConjecture.WeightedCentreUnitPhaseBlockNow
