import Collatz.Community.Ledger.WeightedCentreWholeAffineRawCashNow
import Collatz.Community.Ledger.WeightedCentreRawScheduleNow

namespace CollatzConjecture.WeightedCentreAffineRawScheduleNow
open WeightedCentreRawScheduleNow (Cash cash_mono cash_exists)
open WeightedCentreWholeAffineRawCashNow (Budget coeff)
open WeightedCentreFixedTerminalAffineNow
set_option maxHeartbeats 6000000

/-- Strict slope order is another ordinary cash test in the upper
repetition. The separate floor 41 makes the eventual integer
slope separation larger than every possible fixed terminal debt. -/
def StrictOrder (CL CU a b c d n u : ℕ) : Prop :=
  CU*c^u*b^n<CL*a^n*d^u

private theorem strict_lower_antitone (CL CU a b c d n m u : ℕ)
    (ha : 0<a) (hab : a≤b) (hnm : n ≤ m)
    (h : StrictOrder CL CU a b c d m u) :
    StrictOrder CL CU a b c d n u := by
  let k := m-n
  have hm : m=n+k := by dsimp [k];omega
  unfold StrictOrder at h ⊢
  rw [hm,pow_add,pow_add] at h
  have hpow : a^k≤b^k := by gcongr
  have hh : (CU*c^u*b^n)*a^k<(CL*a^n*d^u)*a^k := calc
    _ ≤ (CU*c^u*b^n)*b^k := Nat.mul_le_mul_left _ hpow
    _ = CU*c^u*(b^n*b^k) := by ring
    _ < CL*(a^n*a^k)*d^u := h
    _ = _ := by ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right (a^k) bad)) hh

/-- Exact coordinatewise least schedule in the strict leading-slope
test and specified natural floor; no real log approximations. -/
theorem least_strict (AL PL AU PU CL CU a b c d k l floor : ℕ)
    (ha : 0<a) (hc : 0<c) (hab : a≤b) (hcd : c≤d)
    (hPL : 0<PL) (hPU : 0<PU) (hCL : 0<CL)
    (doublingL : 2*a^k≤b^k) (doublingU : 2*c^l≤d^l) :
    ∃ n u : ℕ, floor≤n ∧ floor≤u ∧ Cash AL PL a b n ∧ Cash AU PU c d u ∧
      StrictOrder CL CU a b c d n u ∧
      ∀ n' u' : ℕ, floor≤n' → floor≤u' → Cash AL PL a b n' →
        Cash AU PU c d u' → StrictOrder CL CU a b c d n' u' → n≤n' ∧ u≤u' := by
  classical
  have hnex : ∃ n, floor≤n ∧ Cash AL PL a b n := by
    refine ⟨max floor (k*AL),le_max_left _ _,?_⟩
    exact cash_mono AL PL a b _ _ ha hab (le_max_right _ _)
      (cash_exists AL PL a b k ha hPL doublingL)
  let n := Nat.find hnex
  have hn : floor≤n ∧ Cash AL PL a b n := Nat.find_spec hnex
  have hp : 0<CL*a^n := by positivity
  have huo := cash_exists (CU*b^n) (CL*a^n) c d l hc hp doublingU
  have huc := cash_exists AU PU c d l hc hPU doublingU
  have huex : ∃ u, floor≤u ∧ Cash AU PU c d u ∧ StrictOrder CL CU a b c d n u := by
    let u := max floor (max (l*AU) (l*(CU*b^n)))
    have hu0 : floor≤u := le_max_left _ _
    have hu1 : l*AU≤u := (le_max_left _ _).trans (le_max_right _ _)
    have hu2 : l*(CU*b^n)≤u := (le_max_right _ _).trans (le_max_right _ _)
    have ho := cash_mono (CU*b^n) (CL*a^n) c d _ _ hc hcd hu2 huo
    unfold Cash at ho
    refine ⟨u,hu0,cash_mono AU PU c d _ _ hc hcd hu1 huc,?_⟩
    unfold StrictOrder
    calc
      _ = (CU*b^n)*c^u := by ring
      _ < (CL*a^n)*d^u := ho
  let u := Nat.find huex
  have hu := Nat.find_spec huex
  refine ⟨n,u,hn.1,hu.1,hn.2,hu.2.1,hu.2.2,?_⟩
  intro n' u' hn' hu' hcl hcu ho
  have hnle : n≤n' := Nat.find_min' hnex ⟨hn',hcl⟩
  have ho' := strict_lower_antitone CL CU a b c d n n' u' ha hab hnle ho
  exact ⟨hnle,Nat.find_min' huex ⟨hu',hcu,ho'⟩⟩

/-- All eight fixed affine debts have ample constant-term headroom
at the actual requested label-payment shrink. -/
theorem headroom (rho off p J d D : ℕ) (hrho : 0<rho) (hoff : off≤9)
    (hp : p≤12) (hJ : 20≤J) (hd : 101≤d) (hD : 0<D) :
    off*3^p≤rho*2^(d+J)*D := by
  have h3 : 3^p≤(3:ℕ)^12 := Nat.pow_le_pow_right (by decide) hp
  have h2 : (2:ℕ)^121≤2^(d+J) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 9*3^12 := Nat.mul_le_mul hoff h3
    _ ≤ 2^121 := by decide
    _ ≤ 2^(d+J) := h2
    _ ≤ rho*2^(d+J) := by simpa only [one_mul] using Nat.mul_le_mul_right (2^(d+J)) (by omega : 1≤rho)
    _ ≤ _ := by simpa only [mul_one] using Nat.mul_le_mul_left (rho*2^(d+J)) (by omega : 1≤D)

/-- A strict slope gap between two multiples of 2^41 outweighs
the entire possible difference of their positive terminal debts. -/
theorem boundary_of_gap (ML MU DL DU : ℕ)
    (hl : 2^41∣ML) (hu : 2^41∣MU)
    (hs : MU<ML) (hD : DL<2^33) :
    MU+DL<ML+DU := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨u,hu⟩ := hu
  norm_num at hl hu hD
  omega

private theorem scaled_cash (rho ell R p J d M e : ℕ) (he : e≤R)
    (h : rho*2^(d+J)*M<ell*3^(p+e)) :
    rho*2^(d+J)*(M*3^(R-e))<ell*3^R*3^p := by
  have hh := Nat.mul_lt_mul_of_pos_right h (by positivity : 0<(3:ℕ)^(R-e))
  calc
    _ = (rho*2^(d+J)*M)*3^(R-e) := by ring
    _ < (ell*3^(p+e))*3^(R-e) := hh
    _ = ell*(3^e*3^(R-e))*3^p := by rw [pow_add];ring
    _ = _ := by rw [←pow_add,show e+(R-e)=R by omega]

private theorem scaled_order (ML MU R eL eU : ℕ)
    (hL : eL≤R) (hU : eU≤R)
    (h : MU*3^eL<ML*3^eU) :
    MU*3^(R-eU)<ML*3^(R-eL) := by
  have hh : (MU*3^(R-eU))*3^(eL+eU)<(ML*3^(R-eL))*3^(eL+eU) := calc
    _ = (MU*3^eL)*3^R := by
      rw [pow_add]
      calc
        _ = (MU*3^eL)*(3^(R-eU)*3^eU) := by ring
        _ = _ := by rw [←pow_add,show R-eU+eU=R by omega]
    _ < (ML*3^eU)*3^R := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = _ := by
      rw [pow_add]
      calc
        _ = (ML*3^eU)*(3^(R-eL)*3^eL) := by rw [←pow_add,show R-eL+eL=R by omega]
        _ = _ := by ring
  by_contra! bad
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) hh

/-- Factor the common raw depth out of both cash inequalities
and strict order. The reduced tests plus a 2^41 divisibility
certificate suffice for the exact whole-cylinder Budget. -/
theorem budget_of_reduced (three r b c : Bool)
    (rho ell off R p J dL dU AL AU eL eU : ℕ)
    (hrho : 0<rho) (hoff : off≤9) (hp : p≤12) (hJ : 20≤J)
    (hdL : 101≤dL) (hdU : 101≤dU) (heL : eL≤R) (heU : eU≤R)
    (divL : 2^41∣AL) (divU : 2^41∣AU)
    (cashL : rho*2^(dL+J)*coeff three r b AL<ell*3^(p+eL))
    (cashU : rho*2^(dU+J)*coeff three r c AU<ell*3^(p+eU))
    (order : coeff three r c AU*3^eL<coeff three r b AL*3^eU) :
    Budget three r b c rho ell off R p J dL dU (AL*3^(R-eL)) (AU*3^(R-eU)) := by
  have hL := scaled_cash rho ell R p J dL _ eL heL cashL
  have hU := scaled_cash rho ell R p J dU _ eU heU cashU
  have ho := scaled_order _ _ R eL eU heL heU order
  have eqL : coeff three r b (AL*3^(R-eL))=coeff three r b AL*3^(R-eL) := by unfold coeff;ring
  have eqU : coeff three r c (AU*3^(R-eU))=coeff three r c AU*3^(R-eU) := by unfold coeff;ring
  rw [←eqL] at hL
  rw [←eqU] at hU
  rw [←eqL,←eqU] at ho
  have dLpos := (debt_bounds three r b).1
  have dUpos := (debt_bounds three r c).1
  have hd := (debt_bounds three r b).2
  have hdl : 2^41∣coeff three r b (AL*3^(R-eL)) := by
    obtain ⟨v,hv⟩ := divL
    refine ⟨576*mult three r b*v*3^(R-eL),?_⟩
    unfold coeff
    rw [hv];ring
  have hdu : 2^41∣coeff three r c (AU*3^(R-eU)) := by
    obtain ⟨v,hv⟩ := divU
    refine ⟨576*mult three r c*v*3^(R-eU),?_⟩
    unfold coeff
    rw [hv];ring
  refine ⟨hL,hU,headroom rho off p J dL _ hrho hoff hp hJ hdL dLpos,
    headroom rho off p J dU _ hrho hoff hp hJ hdU dUpos,ho.le,?_⟩
  exact boundary_of_gap _ _ _ _ hdl hdu ho hd

#print axioms least_strict
#print axioms headroom
#print axioms boundary_of_gap
#print axioms budget_of_reduced
end CollatzConjecture.WeightedCentreAffineRawScheduleNow
