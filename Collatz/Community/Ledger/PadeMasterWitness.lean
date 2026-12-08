import Mathlib
import Collatz.Community.Ledger.PadeCofactorForms
import Collatz.Community.Ledger.PadeNumericRates
import Collatz.Community.Ledger.CompleteRunNormalization
import Collatz.Community.Ledger.MerleFiniteBridge

/-! Checked growth-integration source bundle. All component bodies, public
namespaces and author credits are preserved. Only redundant imports are
removed; PadeRemainder and PadeBoxCoverage arrive through Forms. This does
not claim the entire Growth theorem, F71 verification or global Collatz. -/


/- Source component: PadeCofactorPrimeFree.lean -/


/-!
Prime-free cofactor resource bounds for the existing Cycle Arithmetic
growth argument. This module has no project prime/cancellation dependency.
It imports the actual remainder and selector proofs unchanged, retaining
their authors' credits. The two triangle bounds are moved here unchanged
from our PadeCofactorSize source; public theorem names/types are preserved.
No analytic rate, cover, actual-run or full Growth theorem is proved here.
-/

namespace CollatzConjecture.PadeCofactorSize

open PadeAdjacentSwitch PadeCofactorForms

theorem place_two_size (a c : ℤ) (M N p q : ℕ) :
    |placeTwoForm a c M N p q| ≤
      |a| * 3^(M-2*N)*(numeratorSize N p q 8 : ℤ) +
      |c| * (denominatorSize N p q 8 : ℤ) := by
  unfold placeTwoForm
  calc
    _ ≤ |a*3^(M-2*N)*numerator N p q (-8)| + |c*denominator N p q (-8)| := abs_add_le _ _
    _ ≤ _ := by
      norm_num only [abs_mul, abs_pow]
      rw [show (-8:ℤ) = -(8:ℕ) by norm_num, abs_numerator_at_neg]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_denominator_at_neg_le N p q 8) (abs_nonneg c))

theorem place_three_size {N p : ℕ} (hp : p < N) (b c : ℤ) (L q : ℕ) :
    |placeThreeForm b c L N p q| ≤
      |b| * 2^(L-3*N)*(shiftedNumeratorSize N p q 8 : ℤ) +
      |c| * (denominatorSize N p q 9 : ℤ) := by
  unfold placeThreeForm
  calc
    _ ≤ |(-1:ℤ)^N*b*2^(L-3*N)*numerator N p q 9| + |c*denominator N p q 9| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le ((-1:ℤ)^N*b*2^(L-3*N)*numerator N p q 9) (-(c*denominator N p q 9))
    _ = _ := by
      norm_num only [abs_mul, abs_pow]
      have hQ : denominator N p q 9 = (denominatorSize N p q 9 : ℤ) := by
        simpa using denominator_at_nat N p q 9
      rw [PadeShiftIdentity.abs_numerator_nine hp q, hQ]
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      simp only [one_pow, one_mul]

end CollatzConjecture.PadeCofactorSize

namespace CollatzConjecture.PadeCofactorResources

open PadeAdjacentSwitch PadeCofactorForms

/-- The seven-row prime-free growth target needs no prime-cell input. -/
theorem prime_free_two_resource {a b c : ℤ} {M L p q : ℕ}
    (hp : p+1 < M/2) (ha : a ≠ 0) (hmaster : a*3^M+c=b*2^L) :
    ∃ r, (r=p ∨ r=p+1) ∧
      (2:ℤ)^(min L (3*(p+q+1))) ≤
        |a| * 3^(M-2*(M/2))*(numeratorSize (M/2) r q 8 : ℤ) +
        |c| * (denominatorSize (M/2) r q 8 : ℤ) := by
  have hs := PadeTwoNonvanishing.place2_form_nonvanishing hp q M ha c
  change placeTwoForm a c M (M/2) p q ≠ 0 ∨
    placeTwoForm a c M (M/2) (p+1) q ≠ 0 at hs
  obtain ⟨r, hr, hn⟩ : ∃ r, (r=p ∨ r=p+1) ∧ placeTwoForm a c M (M/2) r q ≠ 0 := by
    rcases hs with h | h
    · exact ⟨p, Or.inl rfl, h⟩
    · exact ⟨p+1, Or.inr rfl, h⟩
  have hdegree : p ≤ r := by rcases hr with rfl | rfl <;> omega
  have hvalid : r < M/2 := by rcases hr with rfl | rfl <;> omega
  have hdiv := PadeRemainder.actual_place_two_uniform_order (q:=q) hdegree hvalid hmaster
  exact ⟨r,hr,(Int.le_abs_of_dvd hn hdiv).trans
    (PadeCofactorSize.place_two_size a c M (M/2) r q)⟩

theorem prime_free_three_resource {a b c : ℤ} {M L p q : ℕ}
    (hp : p+1 < L/3) (hb : b ≠ 0) (hmaster : a*3^M+c=b*2^L) :
    ∃ r, (r=p ∨ r=p+1) ∧
      (3:ℤ)^(min M (2*(p+q+1))) ≤
        |b| * 2^(L-3*(L/3))*(shiftedNumeratorSize (L/3) r q 8 : ℤ) +
        |c| * (denominatorSize (L/3) r q 9 : ℤ) := by
  have hs := PadeThreeNonvanishing.place3_form_nonvanishing hp q L hb c
  change placeThreeForm b c L (L/3) p q ≠ 0 ∨
    placeThreeForm b c L (L/3) (p+1) q ≠ 0 at hs
  obtain ⟨r, hr, hn⟩ : ∃ r, (r=p ∨ r=p+1) ∧ placeThreeForm b c L (L/3) r q ≠ 0 := by
    rcases hs with h | h
    · exact ⟨p, Or.inl rfl, h⟩
    · exact ⟨p+1, Or.inr rfl, h⟩
  have hdegree : p ≤ r := by rcases hr with rfl | rfl <;> omega
  have hvalid : r < L/3 := by rcases hr with rfl | rfl <;> omega
  have hdiv := PadeRemainder.actual_place_three_uniform_order (q:=q) hdegree hvalid hmaster
  exact ⟨r,hr,(Int.le_abs_of_dvd hn hdiv).trans
    (PadeCofactorSize.place_three_size hvalid b c L q)⟩

#print axioms PadeCofactorSize.place_two_size
#print axioms PadeCofactorSize.place_three_size
#print axioms prime_free_two_resource
#print axioms prime_free_three_resource

end CollatzConjecture.PadeCofactorResources


/- Source component: PadeContactBudget.lean -/


/-!
Floor-degree/contact budgets for paper277's Cycle Arithmetic witnesses.
Underlying argument: paper277 section1 and its exact finite_rate code.
The private floor guard below adapts the already-proved, explicitly
shared PadeRateSizes.floor_guards body (source35e7532b, numeric-rate author).
Admissibility is reused, not claimed as new mathematics. The new public
interface transports the integer contact order to the actual normalized
min-exponent comparison used by the forward witness.
-/
namespace CollatzConjecture.PadeContactBudget

noncomputable def floorDegree (a : ℝ) (N : ℕ) : ℕ := ⌊a*(N:ℝ)⌋₊

def ValidShape (a b : ℝ) (nstar : ℕ) : Prop :=
  0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ 2 ≤ (1-a)*(nstar:ℝ)

/-- Same floor/admissibility proof as the numeric owner's private helper,
with real shape parameters in place of its SourceRate wrapper. -/
private theorem floor_guards {a b : ℝ} {nstar N : ℕ}
    (h : ValidShape a b nstar) (hNs : nstar ≤ N) :
    floorDegree a N+1 < N ∧
    (floorDegree a N:ℝ) ≤ (N:ℝ)*a ∧ (N:ℝ)*a ≤ (floorDegree a N:ℝ)+1 ∧
    (floorDegree b N:ℝ) ≤ (N:ℝ)*b := by
  obtain ⟨ha,ha1,hb,hgap⟩ := h
  have hN : (nstar:ℝ) ≤ N := by exact_mod_cast hNs
  have hgapN : (2:ℝ) ≤ (1-a)*N :=
    hgap.trans (mul_le_mul_of_nonneg_left hN (by linarith))
  have hp : (floorDegree a N:ℝ) ≤ (N:ℝ)*a := by
    simpa only [floorDegree,mul_comm] using Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg N))
  have hpl : (N:ℝ)*a ≤ (floorDegree a N:ℝ)+1 := by
    simpa only [floorDegree,mul_comm] using (Nat.lt_floor_add_one (a*(N:ℝ))).le
  have hq : (floorDegree b N:ℝ) ≤ (N:ℝ)*b := by
    simpa only [floorDegree,mul_comm] using Nat.floor_le (mul_nonneg hb (Nat.cast_nonneg N))
  have hpnR : (floorDegree a N:ℝ)+2 ≤ N := by nlinarith only [hp,hgapN]
  have hpn : floorDegree a N+2 ≤ N := by exact_mod_cast hpnR
  exact ⟨by omega,hp,hpl,hq⟩

theorem floor_sum_lower (a b : ℝ) (N : ℕ) :
    (a+b)*(N:ℝ)-1 ≤ (floorDegree a N+floorDegree b N+1:ℕ) := by
  have ha := Nat.lt_floor_add_one (a*(N:ℝ))
  have hb := Nat.lt_floor_add_one (b*(N:ℝ))
  dsimp only [floorDegree]
  push_cast
  nlinarith only [ha,hb]

theorem uniform_contact_order {a b : ℝ} {nstar N : ℕ}
    (hstar : 0 < nstar) (hNs : nstar ≤ N) :
    (a+b-1/(nstar:ℝ))*(N:ℝ) ≤ (floorDegree a N+floorDegree b N+1:ℕ) := by
  have hs : (0:ℝ) < nstar := by exact_mod_cast hstar
  have hN : (nstar:ℝ) ≤ N := by exact_mod_cast hNs
  have hdiv : (1:ℝ) ≤ (N:ℝ)/(nstar:ℝ) := (le_div_iff₀ hs).mpr (by simpa using hN)
  calc
    _ = (a+b)*(N:ℝ)-(N:ℝ)/(nstar:ℝ) := by ring
    _ ≤ (a+b)*(N:ℝ)-1 := by linarith
    _ ≤ _ := floor_sum_lower a b N

theorem weighted_contact_order {a b weight d : ℝ} {nstar N : ℕ}
    (hstar : 0 < nstar) (hNs : nstar ≤ N) (hw : 0 ≤ weight)
    (hd : d ≤ weight*(a+b-1/(nstar:ℝ))) :
    d*(N:ℝ) ≤ weight*(floorDegree a N+floorDegree b N+1:ℕ) := by
  calc
    _ ≤ (weight*(a+b-1/(nstar:ℝ)))*(N:ℝ) :=
      mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N)
    _ = weight*((a+b-1/(nstar:ℝ))*(N:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (uniform_contact_order hstar hNs) hw

theorem normalized_contact_order {a b weight d n0 t : ℝ} {nstar N : ℕ}
    (hstar : 0 < nstar) (hNs : nstar ≤ N) (ht : 0 ≤ t)
    (hw : 0 ≤ weight) (hd0 : 0 ≤ d)
    (hd : d ≤ weight*(a+b-1/(nstar:ℝ))) (hfloor : n0-t ≤ (N:ℝ)*t) :
    d*(n0-t) ≤ weight*(floorDegree a N+floorDegree b N+1:ℕ)*t := by
  calc
    _ ≤ d*((N:ℝ)*t) := mul_le_mul_of_nonneg_left hfloor hd0
    _ = (d*(N:ℝ))*t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weighted_contact_order hstar hNs hw hd) ht

theorem normalized_min_budget {a b chi d n0 t : ℝ} {nstar N base modulus : ℕ}
    (hstar : 0 < nstar) (hNs : nstar ≤ N) (ht : 0 ≤ t)
    (hchi : 0 ≤ chi) (hd0 : 0 ≤ d)
    (hd : d ≤ (chi*(base:ℝ))*(a+b-1/(nstar:ℝ)))
    (hfloor : n0-t ≤ (N:ℝ)*t) :
    min (chi*(modulus:ℝ)*t) (d*(n0-t)) ≤
      chi*(min modulus (base*(floorDegree a N+floorDegree b N+1)):ℕ)*t := by
  have hc := normalized_contact_order hstar hNs ht
    (mul_nonneg hchi (Nat.cast_nonneg base)) hd0 hd hfloor
  by_cases hm : modulus ≤ base*(floorDegree a N+floorDegree b N+1)
  · rw [Nat.min_eq_left hm]
    exact min_le_left _ _
  · have hm' : base*(floorDegree a N+floorDegree b N+1) ≤ modulus := by omega
    rw [Nat.min_eq_right hm']
    calc
      _ ≤ d*(n0-t) := min_le_right _ _
      _ ≤ _ := by
        convert hc using 1
        push_cast
        ring

theorem div_two_scale_lower (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (M:ℝ)*t/2-t ≤ (M/2:ℕ)*t := by
  have h : M ≤ 2*(M/2)+1 := by omega
  have hR : (M:ℝ) ≤ 2*(M/2:ℕ)+1 := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right hR ht
  nlinarith only [hm,ht]

theorem div_three_scale_lower (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (L:ℝ)*t/3-t ≤ (L/3:ℕ)*t := by
  have h : L ≤ 3*(L/3)+2 := by omega
  have hR : (L:ℝ) ≤ 3*(L/3:ℕ)+2 := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right hR ht
  nlinarith only [hm,ht]

theorem scale_threshold {nstar N : ℕ} {n0 t : ℝ} (ht : 0 < t)
    (hguard : ((nstar:ℝ)+1)*t ≤ n0) (hfloor : n0-t ≤ (N:ℝ)*t) : nstar ≤ N := by
  have hm : (nstar:ℝ)*t ≤ (N:ℝ)*t := by linarith
  have hR : (nstar:ℝ) ≤ (N:ℝ) := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_right h ht
    linarith only [hm,hh]
  exact_mod_cast hR

theorem two_place_budget {a b d t : ℝ} {nstar M L : ℕ}
    (hstar : 0 < nstar) (hshape : ValidShape a b nstar)
    (ht : 0 < t) (hd0 : 0 ≤ d) (hd : d ≤ 3*(a+b-1/(nstar:ℝ)))
    (hguard : ((nstar:ℝ)+1)*t ≤ (M:ℝ)*t/2) :
    nstar ≤ M/2 ∧ floorDegree a (M/2)+1 < M/2 ∧
      min ((L:ℝ)*t) (d*((M:ℝ)*t/2-t)) ≤
        (min L (3*(floorDegree a (M/2)+floorDegree b (M/2)+1)):ℕ)*t := by
  have hf := div_two_scale_lower M ht.le
  have hNs := scale_threshold ht hguard hf
  refine ⟨hNs,(floor_guards hshape hNs).1,?_⟩
  have h := normalized_min_budget (base:=3) (modulus:=L) (chi:=1)
    hstar hNs ht.le (by norm_num) hd0 (by simpa using hd) hf
  simpa using h

theorem three_place_budget {a b theta d t : ℝ} {nstar M L : ℕ}
    (hstar : 0 < nstar) (hshape : ValidShape a b nstar)
    (ht : 0 < t) (htheta : 0 ≤ theta) (hd0 : 0 ≤ d)
    (hd : d ≤ (2*theta)*(a+b-1/(nstar:ℝ)))
    (hguard : ((nstar:ℝ)+1)*t ≤ (L:ℝ)*t/3) :
    nstar ≤ L/3 ∧ floorDegree a (L/3)+1 < L/3 ∧
      min (theta*(M:ℝ)*t) (d*((L:ℝ)*t/3-t)) ≤
        theta*(min M (2*(floorDegree a (L/3)+floorDegree b (L/3)+1)):ℕ)*t := by
  have hf := div_three_scale_lower L ht.le
  have hNs := scale_threshold ht hguard hf
  refine ⟨hNs,(floor_guards hshape hNs).1,?_⟩
  have hd' : d ≤ (theta*2)*(a+b-1/(nstar:ℝ)) := by
    calc
      _ ≤ (2*theta)*(a+b-1/(nstar:ℝ)) := hd
      _ = _ := by ring
  exact normalized_min_budget (base:=2) (modulus:=M) (chi:=theta)
    hstar hNs ht.le htheta hd0 hd' hf

theorem two_residual_cap (M : ℕ) : (3:ℕ)^(M-2*(M/2)) ≤ 3 := by
  have he : M-2*(M/2) ≤ 1 := by omega
  simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) he

theorem three_residual_cap (L : ℕ) : (2:ℕ)^(L-3*(L/3)) ≤ 4 := by
  have he : L-3*(L/3) ≤ 2 := by omega
  simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) he

/-- Removing the source's 1/nstar correction breaks the normalized budget
even under the valid shape and scale threshold guards. Arithmetic control
only: this is not asserted to be a Collatz path or cycle. -/
theorem floor_correction_necessary :
    ValidShape (19/50) (19/50) 4 ∧
    ((4:ℝ)+1)*1 ≤ (10:ℝ)*1/2 ∧
    ¬(min (20:ℝ) (3*((19/50)+(19/50))*((10:ℝ)/2-1)) ≤
      (min 20 (3*(floorDegree (19/50) 5+floorDegree (19/50) 5+1)):ℕ)) := by
  norm_num [ValidShape,floorDegree]

#print axioms uniform_contact_order
#print axioms normalized_min_budget
#print axioms two_place_budget
#print axioms three_place_budget
#print axioms two_residual_cap
#print axioms three_residual_cap
#print axioms floor_correction_necessary

end CollatzConjecture.PadeContactBudget


/- Source component: PadeContactRows.lean -/


/-!
The seven exact prime-free contact-digit rows of source277's capped tier0.
This checks the contact fields, not the separately authored14 coefficient
size cases. Original source/certificate and numerical authors retain credit.
The contact-specific eighty-bit theta lower endpoint is specialized from Eric Merle's ALREADY
PROVED canonical log2/log3 enclosures; no new logarithm theorem is claimed.
-/
namespace CollatzConjecture.PadeContactRows

open PadeContactBudget
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def thetaFloor : ℚ := 1916102090242776021049355/1208925819614629174706176
noncomputable def theta : ℝ := Real.log 3/Real.log 2

theorem theta_floor_bound : (thetaFloor:ℝ) ≤ theta := by
  have hq : thetaFloor*Logs23.L2hi ≤ Logs23.L2lo+Logs23.L32lo := by decide +kernel
  have hqR : (thetaFloor:ℝ)*(Logs23.L2hi:ℝ) ≤
      ((Logs23.L2lo+Logs23.L32lo:ℚ):ℝ) := by exact_mod_cast hq
  have hpos : (0:ℝ) ≤ thetaFloor := by norm_num [thetaFloor]
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  exact (mul_le_mul_of_nonneg_left Logs23.log_two_bounds.2 hpos).trans
    (hqR.trans Logs23.log_three_bounds.1)

structure Row where
  three : Bool
  a : ℚ
  b : ℚ
  d : ℚ
  nstar : ℕ
  deriving DecidableEq

def Valid (r : Row) : Prop :=
  0 < r.nstar ∧ 0 ≤ r.a ∧ r.a < 1 ∧ 0 ≤ r.b ∧
  2 ≤ (1-r.a)*(r.nstar:ℚ) ∧ 0 ≤ r.d ∧
  0 ≤ r.a+r.b-1/(r.nstar:ℚ) ∧
  r.d ≤ (if r.three then 2*thetaFloor else 3)*(r.a+r.b-1/(r.nstar:ℚ))

instance (r : Row) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def primeFree : Fin 7 → Row := ![
  ⟨false,(11/25),(13/25),(3153399348461/1099511627776),250⟩,
  ⟨true,(12/25),(12/25),(833003286185/274877906944),250⟩,
  ⟨true,(11/25),(12/25),(3192598368809/1099511627776),250⟩,
  ⟨true,(11/25),(13/25),(833003286185/274877906944),250⟩,
  ⟨true,(11/25),(11/25),(1526591796439/549755813888),250⟩,
  ⟨true,(2/5),(11/25),(728442204237/274877906944),250⟩,
  ⟨true,(2/5),(12/25),(1526591796439/549755813888),250⟩
]

theorem all_prime_free_valid : ∀ i : Fin 7, Valid (primeFree i) := by decide +kernel
theorem all_prime_free_nstar : ∀ i : Fin 7, (primeFree i).nstar = 250 := by decide

def scale (r : Row) (M L : ℕ) : ℕ := if r.three then L/3 else M/2
noncomputable def degree (r : Row) (M L : ℕ) (t : ℝ) : ℝ :=
  if r.three then (L:ℝ)*t/3 else (M:ℝ)*t/2
noncomputable def modulus (r : Row) (M L : ℕ) (th t : ℝ) : ℝ :=
  if r.three then th*(M:ℝ)*t else (L:ℝ)*t
noncomputable def cost (r : Row) (M L : ℕ) (th t : ℝ) : ℝ :=
  let N := scale r M L
  let k := floorDegree r.a N+floorDegree r.b N+1
  if r.three then th*(min M (2*k):ℕ)*t else (min L (3*k):ℕ)*t

private theorem row_real_bounds {r : Row} {th : ℝ}
    (h : Valid r) (hth : (thetaFloor:ℝ) ≤ th) :
    0 < r.nstar ∧ ValidShape r.a r.b r.nstar ∧ 0 ≤ th ∧ (0:ℝ) ≤ r.d ∧
      (r.d:ℝ) ≤ (if r.three then 2*th else 3)*
        ((r.a:ℝ)+(r.b:ℝ)-1/(r.nstar:ℝ)) := by
  obtain ⟨hstar,ha,ha1,hb,hgap,hd,hdelta,hu⟩ := h
  have hs : ValidShape r.a r.b r.nstar := by
    exact ⟨by exact_mod_cast ha,by exact_mod_cast ha1,
      by exact_mod_cast hb,by exact_mod_cast hgap⟩
  have ht0 : (0:ℝ) ≤ th := (by norm_num [thetaFloor] : (0:ℝ) ≤ thetaFloor).trans hth
  have hd0 : (0:ℝ) ≤ r.d := by exact_mod_cast hd
  have hdeltaR : (0:ℝ) ≤ (r.a:ℝ)+(r.b:ℝ)-1/(r.nstar:ℝ) := by
    have hcast : (0:ℝ) ≤ ((r.a+r.b-1/(r.nstar:ℚ):ℚ):ℝ) := by exact_mod_cast hdelta
    push_cast at hcast
    exact hcast
  refine ⟨hstar,hs,ht0,hd0,?_⟩
  cases hplace : r.three
  · simp only [hplace,Bool.false_eq_true,↓reduceIte] at hu ⊢
    have hcast : (r.d:ℝ) ≤ ((3*(r.a+r.b-1/(r.nstar:ℚ)):ℚ):ℝ) := by exact_mod_cast hu
    push_cast at hcast
    exact hcast
  · simp only [hplace,↓reduceIte] at hu ⊢
    have huR : (r.d:ℝ) ≤ (2*(thetaFloor:ℝ))*
        ((r.a:ℝ)+(r.b:ℝ)-1/(r.nstar:ℝ)) := by
      have hcast : (r.d:ℝ) ≤ (((2*thetaFloor)*(r.a+r.b-1/(r.nstar:ℚ)):ℚ):ℝ) := by exact_mod_cast hu
      push_cast at hcast
      exact hcast
    exact huR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hth (by norm_num : (0:ℝ) ≤ 2)) hdeltaR)

theorem row_budget {r : Row} {th t : ℝ} {M L : ℕ}
    (h : Valid r) (hth : (thetaFloor:ℝ) ≤ th) (ht : 0 < t)
    (hguard : ((r.nstar:ℝ)+1)*t ≤ degree r M L t) :
    r.nstar ≤ scale r M L ∧
      floorDegree r.a (scale r M L)+1 < scale r M L ∧
      min (modulus r M L th t) ((r.d:ℝ)*(degree r M L t-t)) ≤ cost r M L th t := by
  obtain ⟨hstar,hs,htheta,hd0,hu⟩ := row_real_bounds h hth
  cases hplace : r.three
  · have hg : ((r.nstar:ℝ)+1)*t ≤ (M:ℝ)*t/2 := by simpa [degree,hplace] using hguard
    have hd : (r.d:ℝ) ≤ 3*((r.a:ℝ)+(r.b:ℝ)-1/(r.nstar:ℝ)) := by simpa [hplace] using hu
    simpa [scale,degree,modulus,cost,hplace] using two_place_budget hstar hs ht hd0 hd hg
  · have hg : ((r.nstar:ℝ)+1)*t ≤ (L:ℝ)*t/3 := by simpa [degree,hplace] using hguard
    have hd : (r.d:ℝ) ≤ (2*th)*((r.a:ℝ)+(r.b:ℝ)-1/(r.nstar:ℝ)) := by simpa [hplace] using hu
    simpa [scale,degree,modulus,cost,hplace] using three_place_budget hstar hs ht htheta hd0 hd hg

/-- Exact source rows, actual log2(3), every integer clock pair and every
positive physical scale satisfying the source's witness threshold. -/
theorem prime_free_budget (i : Fin 7) {t : ℝ} {M L : ℕ} (ht : 0 < t)
    (hguard : (((primeFree i).nstar:ℝ)+1)*t ≤ degree (primeFree i) M L t) :
    (primeFree i).nstar ≤ scale (primeFree i) M L ∧
      floorDegree (primeFree i).a (scale (primeFree i) M L)+1 < scale (primeFree i) M L ∧
      min (modulus (primeFree i) M L theta t)
        (((primeFree i).d:ℝ)*(degree (primeFree i) M L t-t)) ≤
        cost (primeFree i) M L theta t :=
  row_budget (all_prime_free_valid i) theta_floor_bound ht hguard

/-- The first stored contact field is tight at the forty-bit grid. -/
theorem first_digit_increment_rejected :
    ¬Valid {primeFree 0 with d := (primeFree 0).d+1/1099511627776} := by decide +kernel

#print axioms theta_floor_bound
#print axioms all_prime_free_valid
#print axioms row_budget
#print axioms prime_free_budget
#print axioms first_digit_increment_rejected

end CollatzConjecture.PadeContactRows


/- Source component: PadeExponentialGate.lean -/


/-!
Scalar exponential estimates requested by the existing actual-cofactor
growth integrator. These use no Collatz or Padé assumptions; mathematical
assembly and the existing resource/size estimates remain that author's work.
Attribution: GPT-6.1-Sol, integration support for CompleteRunNormalization.
-/

namespace CollatzConjecture.PadeExponentialGate

theorem normalized_sandwich (coef residual S allowance N t active rate degree : ℝ)
    (ht : 0<t) (hcoef0 : 0≤coef) (hS0 : 0≤S)
    (hallow0 : 0≤allowance) (hrate0 : 0≤rate)
    (hres : 2*residual≤allowance) (hdegree : N*t≤degree)
    (hcoef : coef≤Real.exp ((active/t)*Real.log 2))
    (hallow : allowance*S≤Real.exp (N*rate*Real.log 2)) :
    2*(coef*residual*S)≤Real.exp (((active+rate*degree)/t)*Real.log 2) := by
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hN : N≤degree/t := (le_div_iff₀ ht).mpr hdegree
  have hNr : N*rate≤rate*degree/t := by
    calc
      N*rate≤(degree/t)*rate := mul_le_mul_of_nonneg_right hN hrate0
      _ = rate*degree/t := by ring
  have he : (active/t)*Real.log 2+N*rate*Real.log 2≤
      ((active+rate*degree)/t)*Real.log 2 := by
    have hsum : active/t+N*rate≤active/t+rate*degree/t := by linarith [hNr]
    calc
      (active/t)*Real.log 2+N*rate*Real.log 2 =
          (active/t+N*rate)*Real.log 2 := by ring
      _ ≤ (active/t+rate*degree/t)*Real.log 2 :=
        mul_le_mul_of_nonneg_right hsum hl2.le
      _ = _ := by ring
  calc
    2*(coef*residual*S)=(coef*S)*(2*residual) := by ring
    _ ≤ (coef*S)*allowance :=
      mul_le_mul_of_nonneg_left hres (mul_nonneg hcoef0 hS0)
    _ = coef*(allowance*S) := by ring
    _ ≤ Real.exp ((active/t)*Real.log 2)*Real.exp (N*rate*Real.log 2) :=
      mul_le_mul hcoef hallow (mul_nonneg hallow0 hS0) (Real.exp_pos _).le
    _ = Real.exp ((active/t)*Real.log 2+N*rate*Real.log 2) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr he

theorem strict_margin_contradiction (B : ℝ) (k : ℕ) (t X Y A C : ℝ)
    (hB : 0<B) (ht : 0<t) (hcover : B^k≤X+Y)
    (hX : 2*X≤Real.exp ((A/t)*Real.log 2))
    (hY : 2*Y≤Real.exp ((C/t)*Real.log 2))
    (hA : A<(Real.log B/Real.log 2)*(k:ℝ)*t)
    (hC : C<(Real.log B/Real.log 2)*(k:ℝ)*t) : False := by
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hexp : ∀ Z : ℝ, Z<(Real.log B/Real.log 2)*(k:ℝ)*t →
      Real.exp ((Z/t)*Real.log 2)<B^k := by
    intro Z hZ
    have hz := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hZ ht) hl2
    have hid : (((Real.log B/Real.log 2)*(k:ℝ)*t)/t)*Real.log 2 =
        (k:ℝ)*Real.log B := by field_simp [ne_of_gt ht,ne_of_gt hl2]
    rw [hid] at hz
    calc
      Real.exp ((Z/t)*Real.log 2)<Real.exp ((k:ℝ)*Real.log B) := Real.exp_lt_exp.mpr hz
      _ = B^k := by rw [←Real.log_pow,Real.exp_log (pow_pos hB k)]
  have hXX := hX.trans_lt (hexp A hA)
  have hYY := hY.trans_lt (hexp C hC)
  linarith

#print axioms normalized_sandwich
#print axioms strict_margin_contradiction

end CollatzConjecture.PadeExponentialGate


/- Source component: PadeMasterWitness.lean -/


/-!
Actual integer master equations cannot satisfy the strict normalized forward
Padé margins. This composes the existing cofactor/remainder/nonvanishing
proofs, the contact budget, and the separately authored scalar exponential
gates (frozen835f779, physical-normalization integration author). Actual
coefficient-size estimates are explicit here and discharged by the frozen
numeric-rate client. All original source and component credits are retained.
-/
namespace CollatzConjecture.PadeMasterWitness

open PadeAdjacentSwitch PadeContactBudget PadeContactRows

private theorem bounded_sum_contradiction
    {B kcoef coff residual S T allowance N t n0 active offset P Q : ℝ} {k : ℕ}
    (hB : 0 < B) (ht : 0 < t)
    (hcoef0 : 0 ≤ kcoef) (hcoff0 : 0 ≤ coff) (hS0 : 0 ≤ S) (hT0 : 0 ≤ T)
    (hallow0 : 0 ≤ allowance) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hres : 2*residual ≤ allowance) (hdegree : N*t ≤ n0)
    (hcoef : kcoef ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : coff ≤ Real.exp ((offset/t)*Real.log 2))
    (hnum : allowance*S ≤ Real.exp (N*P*Real.log 2))
    (hden : 2*T ≤ Real.exp (N*Q*Real.log 2))
    (hresource : B^k ≤ kcoef*residual*S+coff*T)
    (hmargin : max (active+P*n0) (offset+Q*n0) <
      (Real.log B/Real.log 2)*(k:ℝ)*t) : False := by
  have hX := PadeExponentialGate.normalized_sandwich
    kcoef residual S allowance N t active P n0
    ht hcoef0 hS0 hallow0 hP0 hres hdegree hcoef hnum
  have hY := PadeExponentialGate.normalized_sandwich
    coff 1 T 2 N t offset Q n0
    ht hcoff0 hT0 (by norm_num) hQ0 (by norm_num) hdegree hcoff hden
  simp only [mul_one] at hY
  exact PadeExponentialGate.strict_margin_contradiction B k t _ _ _ _ hB ht
    hresource hX hY
    ((le_max_left _ _).trans_lt hmargin) ((le_max_right _ _).trans_lt hmargin)

theorem two_scale_upper (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (M/2:ℕ)*t ≤ (M:ℝ)*t/2 := by
  have hn : 2*(M/2) ≤ M := by omega
  have hnR : (2:ℝ)*(M/2:ℕ) ≤ M := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hnR ht
  nlinarith only [hm]

theorem three_scale_upper (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (L/3:ℕ)*t ≤ (L:ℝ)*t/3 := by
  have hn : 3*(L/3) ≤ L := by omega
  have hnR : (3:ℝ)*(L/3:ℕ) ≤ L := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hnR ht
  nlinarith only [hm]

theorem two_place_no_margin {a b c : ℤ} {M L p q : ℕ}
    {t active offset P Q : ℝ}
    (hp : p+1 < M/2) (ha : a ≠ 0) (hmaster : a*3^M+c=b*2^L)
    (ht : 0 < t) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hcoef : |(a:ℝ)| ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2))
    (hnum : ∀ r, (r=p ∨ r=p+1) →
      6*(numeratorSize (M/2) r q 8:ℝ) ≤ Real.exp ((M/2:ℕ)*P*Real.log 2))
    (hden : ∀ r, (r=p ∨ r=p+1) →
      2*(denominatorSize (M/2) r q 8:ℝ) ≤ Real.exp ((M/2:ℕ)*Q*Real.log 2))
    (hmargin : max (active+P*((M:ℝ)*t/2)) (offset+Q*((M:ℝ)*t/2)) <
      (min L (3*(p+q+1)):ℕ)*t) : False := by
  obtain ⟨r,hr,hresource⟩ := PadeCofactorResources.prime_free_two_resource (q:=q) hp ha hmaster
  have hcover : (2:ℝ)^(min L (3*(p+q+1))) ≤
      |(a:ℝ)| *3^(M-2*(M/2))*(numeratorSize (M/2) r q 8:ℝ)+
      |(c:ℝ)| *(denominatorSize (M/2) r q 8:ℝ) := by exact_mod_cast hresource
  have hres : (3:ℝ)^(M-2*(M/2)) ≤ 3 := by exact_mod_cast two_residual_cap M
  apply bounded_sum_contradiction (B:=2) (by norm_num)
    ht (abs_nonneg _) (abs_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num : (0:ℝ)≤6) hP hQ (by linarith only [hres])
    (two_scale_upper M ht.le) hcoef hcoff (hnum r hr) (hden r hr) hcover
  simpa only [div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))),one_mul]
    using hmargin

theorem three_place_no_margin {a b c : ℤ} {M L p q : ℕ}
    {t active offset P Q : ℝ}
    (hp : p+1 < L/3) (hb : b ≠ 0) (hmaster : a*3^M+c=b*2^L)
    (ht : 0 < t) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hcoef : |(b:ℝ)| ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2))
    (hnum : ∀ r, (r=p ∨ r=p+1) →
      8*(shiftedNumeratorSize (L/3) r q 8:ℝ) ≤ Real.exp ((L/3:ℕ)*P*Real.log 2))
    (hden : ∀ r, (r=p ∨ r=p+1) →
      2*(denominatorSize (L/3) r q 9:ℝ) ≤ Real.exp ((L/3:ℕ)*Q*Real.log 2))
    (hmargin : max (active+P*((L:ℝ)*t/3)) (offset+Q*((L:ℝ)*t/3)) <
      theta*(min M (2*(p+q+1)):ℕ)*t) : False := by
  obtain ⟨r,hr,hresource⟩ := PadeCofactorResources.prime_free_three_resource (q:=q) hp hb hmaster
  have hcover : (3:ℝ)^(min M (2*(p+q+1))) ≤
      |(b:ℝ)| *2^(L-3*(L/3))*(shiftedNumeratorSize (L/3) r q 8:ℝ)+
      |(c:ℝ)| *(denominatorSize (L/3) r q 9:ℝ) := by exact_mod_cast hresource
  have hres : (2:ℝ)^(L-3*(L/3)) ≤ 4 := by exact_mod_cast three_residual_cap L
  exact bounded_sum_contradiction (B:=3) (by norm_num)
    ht (abs_nonneg _) (abs_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num : (0:ℝ)≤8) hP hQ (by linarith only [hres])
    (three_scale_upper L ht.le) hcoef hcoff (hnum r hr) (hden r hr) hcover hmargin

def coefficient (r : Row) (a b : ℤ) : ℤ := if r.three then b else a
noncomputable def numeratorAllowance (r : Row) (N j : ℕ) : ℝ :=
  let q := floorDegree r.b N
  if r.three then 8*(shiftedNumeratorSize N j q 8:ℝ)
  else 6*(numeratorSize N j q 8:ℝ)
noncomputable def denominatorAllowance (r : Row) (N j : ℕ) : ℝ :=
  2*(denominatorSize N j (floorDegree r.b N) (if r.three then 9 else 8):ℝ)

/-- A source-valid row with its actual coefficient estimates cannot give a
strict forward witness for an actual integer master equation. -/
theorem row_no_margin {r : Row} {a b c : ℤ} {M L : ℕ}
    {t active offset P Q : ℝ}
    (hvalid : Valid r) (hcoefficient : coefficient r a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (ht : 0 < t) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hguard : ((r.nstar:ℝ)+1)*t ≤ degree r M L t)
    (hcoef : |(coefficient r a b:ℝ)| ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2))
    (hnum : ∀ j, (j=floorDegree r.a (scale r M L) ∨
      j=floorDegree r.a (scale r M L)+1) →
      numeratorAllowance r (scale r M L) j ≤
        Real.exp ((scale r M L:ℝ)*P*Real.log 2))
    (hden : ∀ j, (j=floorDegree r.a (scale r M L) ∨
      j=floorDegree r.a (scale r M L)+1) →
      denominatorAllowance r (scale r M L) j ≤
        Real.exp ((scale r M L:ℝ)*Q*Real.log 2))
    (hmargin : max (active+P*degree r M L t) (offset+Q*degree r M L t) <
      min (modulus r M L theta t) ((r.d:ℝ)*(degree r M L t-t))) : False := by
  obtain ⟨_,hp,hbudget⟩ := row_budget hvalid theta_floor_bound ht hguard
  have hm := hmargin.trans_le hbudget
  cases hplace : r.three
  · apply two_place_no_margin (a:=a) (b:=b) (c:=c) (q:=floorDegree r.b (M/2))
      (by simpa [scale,hplace] using hp)
      (by simpa [coefficient,hplace] using hcoefficient) hmaster ht hP hQ
      (by simpa [coefficient,hplace] using hcoef) hcoff
      (by simpa [scale,numeratorAllowance,hplace] using hnum)
      (by simpa [scale,denominatorAllowance,hplace] using hden)
    simpa [degree,cost,scale,hplace] using hm
  · apply three_place_no_margin (a:=a) (b:=b) (c:=c) (q:=floorDegree r.b (L/3))
      (by simpa [scale,hplace] using hp)
      (by simpa [coefficient,hplace] using hcoefficient) hmaster ht hP hQ
      (by simpa [coefficient,hplace] using hcoef) hcoff
      (by simpa [scale,numeratorAllowance,hplace] using hnum)
      (by simpa [scale,denominatorAllowance,hplace] using hden)
    simpa [degree,cost,scale,hplace] using hm

#print axioms two_place_no_margin
#print axioms three_place_no_margin
#print axioms row_no_margin

end CollatzConjecture.PadeMasterWitness


/- Source component: PadePrimeFreeWitness.lean -/


/-!
All seven source277 prime-free rows applied to actual master equations.
The fourteen quantitative coefficient bounds are consumed unchanged from
the numeric-rate author's PadeFrozenRates.prime_free_actual_size_bound;
no numerical, analytic, floor, contact-digit or remainder premise remains.
The actual-run normalization and finite cover interpretation are separate
owned components. This module proves their strict-margin contradiction
interface, not the complete Growth theorem or a global cycle exclusion.
-/
namespace CollatzConjecture.PadePrimeFreeWitness

open PadeContactBudget PadeContactRows PadeMasterWitness
open PadeSourceRates PadeRateSizes
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def numeratorRate (i : Fin 7) : SourceRate :=
  PadeFrozenRates.rates[2*i.val]'(by rw [PadeFrozenRates.rates_count]; omega)
def denominatorRate (i : Fin 7) : SourceRate :=
  PadeFrozenRates.rates[2*i.val+1]'(by rw [PadeFrozenRates.rates_count]; omega)

private theorem numerator_mem (i : Fin 7) : numeratorRate i ∈ PadeFrozenRates.rates :=
  List.getElem_mem _
private theorem denominator_mem (i : Fin 7) : denominatorRate i ∈ PadeFrozenRates.rates :=
  List.getElem_mem _

/-- Checks the SAME frozen row order, degree fractions and places, rather
than assuming that independently represented certificate records match. -/
theorem all_row_matches : ∀ i : Fin 7,
    (numeratorRate i).a = (primeFree i).a ∧
    (numeratorRate i).b = (primeFree i).b ∧
    (denominatorRate i).a = (primeFree i).a ∧
    (denominatorRate i).b = (primeFree i).b ∧
    (numeratorRate i).kind = (if (primeFree i).three then Kind.numeratorThree else Kind.numeratorTwo) ∧
    (denominatorRate i).kind = (if (primeFree i).three then Kind.denominatorThree else Kind.denominatorTwo) ∧
    0 ≤ (numeratorRate i).rate ∧ 0 ≤ (denominatorRate i).rate := by
  decide +kernel

theorem numerator_bound (i : Fin 7) {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorDegree (primeFree i).a N ∨ j=floorDegree (primeFree i).a N+1) :
    numeratorAllowance (primeFree i) N j ≤
      Real.exp ((N:ℝ)*((numeratorRate i).rate:ℝ)*Real.log 2) := by
  obtain ⟨ha,hb,_,_,hk,_,_,_⟩ := all_row_matches i
  have hfloor : floorP (numeratorRate i) N = floorDegree (primeFree i).a N := by
    simp only [floorP,floorDegree,ha]
  have hs := PadeFrozenRates.prime_free_actual_size_bound (numerator_mem i) hN
    (show j=floorP (numeratorRate i) N ∨ j=floorP (numeratorRate i) N+1 by simpa [hfloor] using hj)
  cases hplace : (primeFree i).three <;>
    simpa [selectedSize,numeratorAllowance,hk,hplace,floorQ,floorDegree,hb] using hs

theorem denominator_bound (i : Fin 7) {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorDegree (primeFree i).a N ∨ j=floorDegree (primeFree i).a N+1) :
    denominatorAllowance (primeFree i) N j ≤
      Real.exp ((N:ℝ)*((denominatorRate i).rate:ℝ)*Real.log 2) := by
  obtain ⟨_,_,ha,hb,_,hk,_,_⟩ := all_row_matches i
  have hfloor : floorP (denominatorRate i) N = floorDegree (primeFree i).a N := by
    simp only [floorP,floorDegree,ha]
  have hs := PadeFrozenRates.prime_free_actual_size_bound (denominator_mem i) hN
    (show j=floorP (denominatorRate i) N ∨ j=floorP (denominatorRate i) N+1 by simpa [hfloor] using hj)
  cases hplace : (primeFree i).three <;>
    simpa [selectedSize,denominatorAllowance,argumentNat,hk,hplace,floorQ,floorDegree,hb] using hs

/-- The actual integer master excludes every strict prime-free row witness;
all fourteen size bounds and seven contact-digit checks are discharged. -/
theorem prime_free_no_margin (i : Fin 7) {a b c : ℤ} {M L : ℕ}
    {t active offset : ℝ}
    (hcoefficient : coefficient (primeFree i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (ht : 0 < t)
    (hguard : (((primeFree i).nstar:ℝ)+1)*t ≤ degree (primeFree i) M L t)
    (hcoef : |(coefficient (primeFree i) a b:ℝ)| ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2))
    (hmargin : max
      (active+((numeratorRate i).rate:ℝ)*degree (primeFree i) M L t)
      (offset+((denominatorRate i).rate:ℝ)*degree (primeFree i) M L t) <
      min (modulus (primeFree i) M L theta t)
        (((primeFree i).d:ℝ)*(degree (primeFree i) M L t-t))) : False := by
  have hN : 250 ≤ scale (primeFree i) M L := by
    have hNs := (prime_free_budget i ht hguard).1
    simpa only [all_prime_free_nstar i] using hNs
  have hmatch := all_row_matches i
  apply row_no_margin (all_prime_free_valid i) hcoefficient hmaster ht
    (by exact_mod_cast hmatch.2.2.2.2.2.2.1)
    (by exact_mod_cast hmatch.2.2.2.2.2.2.2) hguard hcoef hcoff
    (fun j hj => numerator_bound i hN hj) (fun j hj => denominator_bound i hN hj) hmargin

/-- Equivalent weak inequality, convenient for certificate evaluators. -/
theorem prime_free_margin_bound (i : Fin 7) {a b c : ℤ} {M L : ℕ}
    {t active offset : ℝ}
    (hcoefficient : coefficient (primeFree i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (ht : 0 < t)
    (hguard : (((primeFree i).nstar:ℝ)+1)*t ≤ degree (primeFree i) M L t)
    (hcoef : |(coefficient (primeFree i) a b:ℝ)| ≤ Real.exp ((active/t)*Real.log 2))
    (hcoff : |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2)) :
    min (modulus (primeFree i) M L theta t)
        (((primeFree i).d:ℝ)*(degree (primeFree i) M L t-t)) ≤
      max (active+((numeratorRate i).rate:ℝ)*degree (primeFree i) M L t)
        (offset+((denominatorRate i).rate:ℝ)*degree (primeFree i) M L t) := by
  by_contra! hmargin
  exact prime_free_no_margin i hcoefficient hmaster ht hguard hcoef hcoff hmargin

#print axioms all_row_matches
#print axioms numerator_bound
#print axioms denominator_bound
#print axioms prime_free_no_margin
#print axioms prime_free_margin_bound

end CollatzConjecture.PadePrimeFreeWitness


/- Source component: PadeLogMasterWitness.lean -/


/-! Convenience client for the already-proved complete-run input:
0<c<2^S discharges the offset exponential bound; the active coefficient
uses its actual normalized logarithm. Actual-run extraction and all
numerical/cover components retain their authors' ownership and credits. -/
namespace CollatzConjecture.PadeLogMasterWitness

open PadeContactRows PadeMasterWitness PadePrimeFreeWitness

theorem normalized_logb_exp_bound {x t active : ℝ}
    (hx : 0 ≤ x) (ht : 0 < t) (hlog : t*Real.logb 2 x ≤ active) :
    x ≤ Real.exp ((active/t)*Real.log 2) := by
  by_cases hz : x=0
  · rw [hz]
    exact (Real.exp_pos _).le
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnorm : Real.logb 2 x ≤ active/t := (le_div_iff₀ ht).mpr (by nlinarith only [hlog])
    have hmul := mul_le_mul_of_nonneg_right hnorm hl2.le
    rw [Real.logb,div_mul_cancel₀ _ hl2.ne'] at hmul
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
      _ ≤ _ := Real.exp_le_exp.mpr hmul

theorem bounded_offset_exp {c : ℤ} {S : ℕ} {t offset : ℝ}
    (hc : 0 ≤ c) (hbound : c ≤ (2:ℤ)^S) (ht : 0 < t)
    (hoffset : (S:ℝ)*t ≤ offset) :
    |(c:ℝ)| ≤ Real.exp ((offset/t)*Real.log 2) := by
  have hcR : (0:ℝ) ≤ c := by exact_mod_cast hc
  have hbR : (c:ℝ) ≤ (2:ℝ)^S := by exact_mod_cast hbound
  have hS : (S:ℝ) ≤ offset/t := (le_div_iff₀ ht).mpr hoffset
  rw [abs_of_nonneg hcR]
  calc
    (c:ℝ) ≤ (2:ℝ)^S := hbR
    _ = Real.exp ((S:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hS (Real.log_pos (by norm_num : (1:ℝ)<2)).le)

/-- Direct actual-cofactor statement: the bounded positive offset supplied
by CompleteRunNormalization.RunInput removes BOTH exponential premises.
The only scale restriction is the exact source threshold. -/
theorem prime_free_log_margin_bound (i : Fin 7) {a b c : ℤ} {M L S : ℕ} {t : ℝ}
    (hcoefficient : coefficient (primeFree i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (hc : 0 ≤ c) (hbound : c ≤ (2:ℤ)^S)
    (ht : 0 < t)
    (hguard : (((primeFree i).nstar:ℝ)+1)*t ≤ degree (primeFree i) M L t) :
    min (modulus (primeFree i) M L theta t)
        (((primeFree i).d:ℝ)*(degree (primeFree i) M L t-t)) ≤
      max (t*Real.logb 2 |(coefficient (primeFree i) a b:ℝ)|+
          ((numeratorRate i).rate:ℝ)*degree (primeFree i) M L t)
        ((S:ℝ)*t+((denominatorRate i).rate:ℝ)*degree (primeFree i) M L t) := by
  apply prime_free_margin_bound i hcoefficient hmaster ht hguard
  · exact normalized_logb_exp_bound (abs_nonneg _) ht le_rfl
  · exact bounded_offset_exp hc hbound ht le_rfl

#print axioms normalized_logb_exp_bound
#print axioms bounded_offset_exp
#print axioms prime_free_log_margin_bound

end CollatzConjecture.PadeLogMasterWitness


/- Source component: PadeTierZeroSupplement.lean -/


/-! First-tier source277 supplement. Adds ONLY the14 original uncapped
rows outside the seven already-proved prime-free rows. The generic rate
checker, entropy/log proofs and fourteen existing cases are imported
unchanged with their original authors' credit. Decimal selection of the
tangent is untrusted; every new size case is checked by the Lean kernel.
Frozen source certificate d68b99f9..., cover0, original order. -/
namespace CollatzConjecture.PadeTierZeroSupplement
open PadeSourceRates PadeRateSizes PadeRateCertificates
open PadeContactBudget PadeContactRows PadeMasterWitness
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- Original place2, row0, numerator
def rate0 : SourceRate := ⟨.numeratorTwo,(12/25),(13/25),(2080082764002127523/4611686018427387904),250,(1613598724843/549755813888),0⟩
theorem checked0 : checkRate rate0.code = true := by decide +kernel

-- Original place2, row0, denominator
def rate1 : SourceRate := ⟨.denominatorTwo,(12/25),(13/25),(4510643878819594143/9223372036854775808),250,(2980113197381/1099511627776),0⟩
theorem checked1 : checkRate rate1.code = true := by decide +kernel

-- Original place2, row1, numerator
def rate2 : SourceRate := ⟨.numeratorTwo,(12/25),(14/25),(8302827882656203459/18446744073709551616),250,(3252694358775/1099511627776),0⟩
theorem checked2 : checkRate rate2.code = true := by decide +kernel

-- Original place2, row1, denominator
def rate3 : SourceRate := ⟨.denominatorTwo,(12/25),(14/25),(9735222689722026689/18446744073709551616),250,(3157398681205/1099511627776),0⟩
theorem checked3 : checkRate rate3.code = true := by decide +kernel

-- Original place2, row3, numerator
def rate4 : SourceRate := ⟨.numeratorTwo,(13/25),(14/25),(8972201332313117855/18446744073709551616),250,(3438863054387/1099511627776),0⟩
theorem checked4 : checkRate rate4.code = true := by decide +kernel

-- Original place2, row3, denominator
def rate5 : SourceRate := ⟨.denominatorTwo,(13/25),(14/25),(4830446283143829319/9223372036854775808),250,(3115994318873/1099511627776),0⟩
theorem checked5 : checkRate rate5.code = true := by decide +kernel

-- Original place2, row4, numerator
def rate6 : SourceRate := ⟨.numeratorTwo,(12/25),(3/5),(4143331875140076549/9223372036854775808),250,(3277342954495/1099511627776),0⟩
theorem checked6 : checkRate rate6.code = true := by decide +kernel

-- Original place2, row4, denominator
def rate7 : SourceRate := ⟨.denominatorTwo,(12/25),(3/5),(10450706887141471457/18446744073709551616),250,(3332332558877/1099511627776),0⟩
theorem checked7 : checkRate rate7.code = true := by decide +kernel

-- Original place2, row5, numerator
def rate8 : SourceRate := ⟨.numeratorTwo,(11/25),(14/25),(7628771510522708523/18446744073709551616),250,(1529630117597/549755813888),0⟩
theorem checked8 : checkRate rate8.code = true := by decide +kernel

-- Original place2, row5, denominator
def rate9 : SourceRate := ⟨.denominatorTwo,(11/25),(14/25),(4902062976159061089/9223372036854775808),250,(799180752295/274877906944),0⟩
theorem checked9 : checkRate rate9.code = true := by decide +kernel

-- Original place2, row6, numerator
def rate10 : SourceRate := ⟨.numeratorTwo,(12/25),(16/25),(1033960979440663883/2305843009213693952),250,(412649975117/137438953472),0⟩
theorem checked10 : checkRate rate10.code = true := by decide +kernel

-- Original place2, row6, denominator
def rate11 : SourceRate := ⟨.denominatorTwo,(12/25),(16/25),(5583799397077619103/9223372036854775808),250,(1752575355117/549755813888),0⟩
theorem checked11 : checkRate rate11.code = true := by decide +kernel

-- Original place2, row7, numerator
def rate12 : SourceRate := ⟨.numeratorTwo,(12/25),(17/25),(258055359908746147/576460752303423488),250,(1662157900261/549755813888),0⟩
theorem checked12 : checkRate rate12.code = true := by decide +kernel

-- Original place2, row7, denominator
def rate13 : SourceRate := ⟨.denominatorTwo,(12/25),(17/25),(11885773112135118035/18446744073709551616),250,(1838027267183/549755813888),0⟩
theorem checked13 : checkRate rate13.code = true := by decide +kernel

-- Original place2, row8, numerator
def rate14 : SourceRate := ⟨.numeratorTwo,(12/25),(18/25),(8244804376518108019/18446744073709551616),250,(3346736948285/1099511627776),0⟩
theorem checked14 : checkRate rate14.code = true := by decide +kernel

-- Original place2, row8, denominator
def rate15 : SourceRate := ⟨.denominatorTwo,(12/25),(18/25),(196954978096753295/288230376151711744),250,(3845217488397/1099511627776),0⟩
theorem checked15 : checkRate rate15.code = true := by decide +kernel

-- Original place3, row1, numerator
def rate16 : SourceRate := ⟨.numeratorThree,(12/25),(14/25),(4169462313388821019/9223372036854775808),250,(3251208616975/1099511627776),0⟩
theorem checked16 : checkRate rate16.code = true := by decide +kernel

-- Original place3, row1, denominator
def rate17 : SourceRate := ⟨.denominatorThree,(12/25),(14/25),(9803323631533086387/18446744073709551616),250,(3256352166097/1099511627776),0⟩
theorem checked17 : checkRate rate17.code = true := by decide +kernel

-- Original place3, row2, numerator
def rate18 : SourceRate := ⟨.numeratorThree,(12/25),(13/25),(2080082764002127523/4611686018427387904),250,(3229022803911/1099511627776),0⟩
theorem checked18 : checkRate rate18.code = true := by decide +kernel

-- Original place3, row2, denominator
def rate19 : SourceRate := ⟨.denominatorThree,(12/25),(13/25),(9086371635699977761/18446744073709551616),250,(1535910031683/549755813888),0⟩
theorem checked19 : checkRate rate19.code = true := by decide +kernel

-- Original place3, row4, numerator
def rate20 : SourceRate := ⟨.numeratorThree,(11/25),(14/25),(7628771510522708523/18446744073709551616),250,(765271397355/274877906944),0⟩
theorem checked20 : checkRate rate20.code = true := by decide +kernel

-- Original place3, row4, denominator
def rate21 : SourceRate := ⟨.denominatorThree,(11/25),(14/25),(9864376124371504527/18446744073709551616),250,(1648166898751/549755813888),0⟩
theorem checked21 : checkRate rate21.code = true := by decide +kernel

-- Original place3, row5, numerator
def rate22 : SourceRate := ⟨.numeratorThree,(12/25),(3/5),(1044537403147809079/2305843009213693952),250,(1636391000421/549755813888),0⟩
theorem checked22 : checkRate rate22.code = true := by decide +kernel

-- Original place3, row5, denominator
def rate23 : SourceRate := ⟨.denominatorThree,(12/25),(3/5),(5260823485638017017/9223372036854775808),250,(429818429363/137438953472),0⟩
theorem checked23 : checkRate rate23.code = true := by decide +kernel

-- Original place3, row6, numerator
def rate24 : SourceRate := ⟨.numeratorThree,(11/25),(3/5),(7644589355062273943/18446744073709551616),250,(1540263050253/549755813888),0⟩
theorem checked24 : checkRate rate24.code = true := by decide +kernel

-- Original place3, row6, denominator
def rate25 : SourceRate := ⟨.denominatorThree,(11/25),(3/5),(5292225406106437747/9223372036854775808),250,(3480661939091/1099511627776),0⟩
theorem checked25 : checkRate rate25.code = true := by decide +kernel

-- Original place3, row7, numerator
def rate26 : SourceRate := ⟨.numeratorThree,(11/25),(16/25),(7659435364357837691/18446744073709551616),250,(774863111071/274877906944),0⟩
theorem checked26 : checkRate rate26.code = true := by decide +kernel

-- Original place3, row7, denominator
def rate27 : SourceRate := ⟨.denominatorThree,(11/25),(16/25),(5652809407351874171/9223372036854775808),250,(457852710603/137438953472),0⟩
theorem checked27 : checkRate rate27.code = true := by decide +kernel

def rates : List SourceRate := [rate0,rate1,rate2,rate3,rate4,rate5,rate6,rate7,rate8,rate9,rate10,rate11,rate12,rate13,rate14,rate15,rate16,rate17,rate18,rate19,rate20,rate21,rate22,rate23,rate24,rate25,rate26,rate27]
theorem rates_count : rates.length = 28 := by decide
theorem all_checked : rates.all (fun r => checkRate r.code) = true := by
  simp only [rates,List.all_cons,List.all_nil,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,Bool.true_and]
theorem all_degrees : rates.all (fun r => decide (validDegrees r)) = true := by decide +kernel
theorem all_constants : rates.all (fun r => decide (r.saving = 0 ∧ r.nstar = 250)) = true := by decide +kernel

def originalRows : Fin 21 → Row := ![
  ⟨false,(12/25),(13/25),(1642670371897/549755813888),250⟩,
  ⟨false,(12/25),(14/25),(3417282139127/1099511627776),250⟩,
  ⟨false,(11/25),(13/25),(3153399348461/1099511627776),250⟩,
  ⟨false,(13/25),(14/25),(887305883615/274877906944),250⟩,
  ⟨false,(12/25),(3/5),(887305883615/274877906944),250⟩,
  ⟨false,(11/25),(14/25),(1642670371897/549755813888),250⟩,
  ⟨false,(12/25),(16/25),(1840582464897/549755813888),250⟩,
  ⟨false,(12/25),(17/25),(3813106325127/1099511627776),250⟩,
  ⟨false,(12/25),(18/25),(986261930115/274877906944),250⟩,
  ⟨true,(12/25),(12/25),(833003286185/274877906944),250⟩,
  ⟨true,(12/25),(14/25),(3610842696601/1099511627776),250⟩,
  ⟨true,(12/25),(13/25),(1735713960335/549755813888),250⟩,
  ⟨true,(11/25),(13/25),(833003286185/274877906944),250⟩,
  ⟨true,(11/25),(14/25),(1735713960335/549755813888),250⟩,
  ⟨true,(12/25),(3/5),(3750257472531/1099511627776),250⟩,
  ⟨true,(11/25),(3/5),(3610842696601/1099511627776),250⟩,
  ⟨true,(11/25),(16/25),(3750257472531/1099511627776),250⟩,
  ⟨true,(11/25),(12/25),(3192598368809/1099511627776),250⟩,
  ⟨true,(11/25),(11/25),(1526591796439/549755813888),250⟩,
  ⟨true,(2/5),(11/25),(728442204237/274877906944),250⟩,
  ⟨true,(2/5),(12/25),(1526591796439/549755813888),250⟩
]
def numeratorRate : Fin 21 → SourceRate := ![
  rate0,
  rate2,
  PadePrimeFreeWitness.numeratorRate 0,
  rate4,
  rate6,
  rate8,
  rate10,
  rate12,
  rate14,
  PadePrimeFreeWitness.numeratorRate 1,
  rate16,
  rate18,
  PadePrimeFreeWitness.numeratorRate 3,
  rate20,
  rate22,
  rate24,
  rate26,
  PadePrimeFreeWitness.numeratorRate 2,
  PadePrimeFreeWitness.numeratorRate 4,
  PadePrimeFreeWitness.numeratorRate 5,
  PadePrimeFreeWitness.numeratorRate 6
]
def denominatorRate : Fin 21 → SourceRate := ![
  rate1,
  rate3,
  PadePrimeFreeWitness.denominatorRate 0,
  rate5,
  rate7,
  rate9,
  rate11,
  rate13,
  rate15,
  PadePrimeFreeWitness.denominatorRate 1,
  rate17,
  rate19,
  PadePrimeFreeWitness.denominatorRate 3,
  rate21,
  rate23,
  rate25,
  rate27,
  PadePrimeFreeWitness.denominatorRate 2,
  PadePrimeFreeWitness.denominatorRate 4,
  PadePrimeFreeWitness.denominatorRate 5,
  PadePrimeFreeWitness.denominatorRate 6
]
def completeRates : List SourceRate := PadeFrozenRates.rates ++ rates
theorem all_original_rows_valid : ∀ i : Fin 21, Valid (originalRows i) := by decide +kernel
theorem all_original_nstar : ∀ i : Fin 21, (originalRows i).nstar = 250 := by decide

/-- Exact source-row identity, including both actual-size case memberships. -/
theorem all_original_matches : ∀ i : Fin 21,
    numeratorRate i ∈ completeRates ∧ denominatorRate i ∈ completeRates ∧
    (numeratorRate i).a = (originalRows i).a ∧
    (numeratorRate i).b = (originalRows i).b ∧
    (denominatorRate i).a = (originalRows i).a ∧
    (denominatorRate i).b = (originalRows i).b ∧
    (numeratorRate i).kind = (if (originalRows i).three then Kind.numeratorThree else Kind.numeratorTwo) ∧
    (denominatorRate i).kind = (if (originalRows i).three then Kind.denominatorThree else Kind.denominatorTwo) ∧
    0 ≤ (numeratorRate i).rate ∧ 0 ≤ (denominatorRate i).rate := by
  decide +kernel

def originalNumeratorDigits : Fin 21 → ℚ := ![
  (1613598724843/549755813888),
  (3252694358775/1099511627776),
  (3036241710667/1099511627776),
  (3438863054387/1099511627776),
  (3277342954495/1099511627776),
  (1529630117597/549755813888),
  (412649975117/137438953472),
  (1662157900261/549755813888),
  (3346736948285/1099511627776),
  (801547431355/274877906944),
  (3251208616975/1099511627776),
  (3229022803911/1099511627776),
  (3041102841561/1099511627776),
  (765271397355/274877906944),
  (1636391000421/549755813888),
  (1540263050253/549755813888),
  (774863111071/274877906944),
  (1510273749503/549755813888),
  (2999386671315/1099511627776),
  (1403687930189/549755813888),
  (2826275657367/1099511627776)
]
def originalDenominatorDigits : Fin 21 → ℚ := ![
  (2980113197381/1099511627776),
  (3157398681205/1099511627776),
  (94289231353/34359738368),
  (3115994318873/1099511627776),
  (3332332558877/1099511627776),
  (799180752295/274877906944),
  (1752575355117/549755813888),
  (1838027267183/549755813888),
  (3845217488397/1099511627776),
  (721168417121/274877906944),
  (3256352166097/1099511627776),
  (1535910031683/549755813888),
  (1554799314783/549755813888),
  (1648166898751/549755813888),
  (429818429363/137438953472),
  (3480661939091/1099511627776),
  (457852710603/137438953472),
  (2920174498749/1099511627776),
  (1363862254137/549755813888),
  (689807498095/274877906944),
  (2953941013557/1099511627776)
]
theorem all_source_rate_digits : ∀ i : Fin 21,
    (numeratorRate i).rate = originalNumeratorDigits i ∧
    (denominatorRate i).rate = originalDenominatorDigits i := by decide +kernel

theorem contact_increment_rejected :
    ¬Valid {originalRows 0 with d := (originalRows 0).d+1/1099511627776} := by decide +kernel

theorem supplement_actual_size_bound {r : SourceRate} (hr : r ∈ rates)
    {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorP r N ∨ j=floorP r N+1) :
    selectedSize r N j ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  have hc : r.saving = 0 ∧ r.nstar = 250 :=
    of_decide_eq_true (List.all_eq_true.mp all_constants r hr)
  have hNR : (r.nstar:ℝ) ≤ N := by rw [hc.2]; exact_mod_cast hN
  have hcheck := List.all_eq_true.mp all_checked r hr
  have hd := of_decide_eq_true (List.all_eq_true.mp all_degrees r hr)
  simpa only [hc.1,Rat.cast_zero,add_zero,mul_assoc] using
    source_adjacent_size_bound hcheck hd hNR hj

theorem complete_actual_size_bound {r : SourceRate} (hr : r ∈ completeRates)
    {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorP r N ∨ j=floorP r N+1) :
    selectedSize r N j ≤ Real.exp ((N:ℝ)*(r.rate:ℝ)*Real.log 2) := by
  rcases List.mem_append.mp hr with hold | hnew
  · exact PadeFrozenRates.prime_free_actual_size_bound hold hN hj
  · exact supplement_actual_size_bound hnew hN hj

theorem numerator_bound (i : Fin 21) {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorDegree (originalRows i).a N ∨ j=floorDegree (originalRows i).a N+1) :
    numeratorAllowance (originalRows i) N j ≤
      Real.exp ((N:ℝ)*((numeratorRate i).rate:ℝ)*Real.log 2) := by
  obtain ⟨hm,_,ha,hb,_,_,hk,_,_,_⟩ := all_original_matches i
  have hfloor : floorP (numeratorRate i) N = floorDegree (originalRows i).a N := by
    simp only [floorP,floorDegree,ha]
  have hs := complete_actual_size_bound hm hN
    (show j=floorP (numeratorRate i) N ∨ j=floorP (numeratorRate i) N+1 by simpa [hfloor] using hj)
  cases hplace : (originalRows i).three <;>
    simpa [selectedSize,numeratorAllowance,hk,hplace,floorQ,floorDegree,hb] using hs

theorem denominator_bound (i : Fin 21) {N j : ℕ} (hN : 250 ≤ N)
    (hj : j=floorDegree (originalRows i).a N ∨ j=floorDegree (originalRows i).a N+1) :
    denominatorAllowance (originalRows i) N j ≤
      Real.exp ((N:ℝ)*((denominatorRate i).rate:ℝ)*Real.log 2) := by
  obtain ⟨_,hm,_,_,ha,hb,_,hk,_,_⟩ := all_original_matches i
  have hfloor : floorP (denominatorRate i) N = floorDegree (originalRows i).a N := by
    simp only [floorP,floorDegree,ha]
  have hs := complete_actual_size_bound hm hN
    (show j=floorP (denominatorRate i) N ∨ j=floorP (denominatorRate i) N+1 by simpa [hfloor] using hj)
  cases hplace : (originalRows i).three <;>
    simpa [selectedSize,denominatorAllowance,argumentNat,hk,hplace,floorQ,floorDegree,hb] using hs

/-- Every one of the21 ORIGINAL uncapped first-tier rows, in source order;
the14 new rows reuse the generic checker, and the7 old rows reuse their
existing checked numeric proofs. No analytic or numerical premise. -/
theorem original_log_margin_bound (i : Fin 21) {a b c : ℤ} {M L S : ℕ} {t : ℝ}
    (hcoefficient : coefficient (originalRows i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (hc : 0 ≤ c) (hbound : c ≤ (2:ℤ)^S)
    (ht : 0 < t)
    (hguard : (((originalRows i).nstar:ℝ)+1)*t ≤ degree (originalRows i) M L t) :
    min (modulus (originalRows i) M L theta t)
        (((originalRows i).d:ℝ)*(degree (originalRows i) M L t-t)) ≤
      max (t*Real.logb 2 |(coefficient (originalRows i) a b:ℝ)|+
          ((numeratorRate i).rate:ℝ)*degree (originalRows i) M L t)
        ((S:ℝ)*t+((denominatorRate i).rate:ℝ)*degree (originalRows i) M L t) := by
  have hN : 250 ≤ scale (originalRows i) M L := by
    have hNs := (row_budget (all_original_rows_valid i) theta_floor_bound ht hguard).1
    simpa only [all_original_nstar i] using hNs
  obtain ⟨_,_,_,_,_,_,_,_,hP,hQ⟩ := all_original_matches i
  by_contra! hmargin
  exact row_no_margin (all_original_rows_valid i) hcoefficient hmaster ht
    (by exact_mod_cast hP) (by exact_mod_cast hQ) hguard
    (PadeLogMasterWitness.normalized_logb_exp_bound (abs_nonneg _) ht le_rfl)
    (PadeLogMasterWitness.bounded_offset_exp hc hbound ht le_rfl)
    (fun j hj => numerator_bound i hN hj) (fun j hj => denominator_bound i hN hj) hmargin

#print axioms all_source_rate_digits
#print axioms contact_increment_rejected
#print axioms all_checked
#print axioms all_original_rows_valid
#print axioms all_original_matches
#print axioms complete_actual_size_bound
#print axioms original_log_margin_bound
end CollatzConjecture.PadeTierZeroSupplement


/- Source component: PadeWitnessCoordinates.lean -/


/-! Semantic adapter for actual forward witnesses. All Padé arithmetic,
rates and contact proofs are imported unchanged; the finite cover owner
keeps the tree/interval semantics. This is one component of the direct
actual-point no-witness client, not a separate task or publication. -/
namespace CollatzConjecture.PadeWitnessCoordinates

open PadeContactRows PadeMasterWitness PadePrimeFreeWitness

theorem threshold_of_witness {th : ℝ} {place : Bool} {ns D P Q : ℝ}
    {z : Fin 6 → ℝ} (h : PadeForwardCorners.ValidWitness th place ns D P Q z) :
    (ns+1)*PadeForwardCorners.forward th z 0 ≤ PadeForwardCorners.degree th place z := by
  have hg := h.1 (5 : Fin 6)
  change 0 ≤ PadeForwardCorners.degree th place z-(ns+1)*PadeForwardCorners.forward th z 0 at hg
  linarith only [hg]

theorem margin_of_witness {th : ℝ} {place : Bool} {ns D P Q : ℝ}
    {z : Fin 6 → ℝ} (h : PadeForwardCorners.ValidWitness th place ns D P Q z) :
    max (PadeForwardCorners.active th place z+P*PadeForwardCorners.degree th place z)
      (PadeForwardCorners.forward th z 5+Q*PadeForwardCorners.degree th place z) <
      min (PadeForwardCorners.modulus th place z) (D*(PadeForwardCorners.degree th place z-PadeForwardCorners.forward th z 0)) := by
  have h0 := h.2 (0 : Fin 4)
  have h1 := h.2 (1 : Fin 4)
  have h2 := h.2 (2 : Fin 4)
  have h3 := h.2 (3 : Fin 4)
  change 0 < PadeForwardCorners.modulus th place z-PadeForwardCorners.active th place z-
    P*PadeForwardCorners.degree th place z at h0
  change 0 < PadeForwardCorners.modulus th place z-PadeForwardCorners.forward th z 5-
    Q*PadeForwardCorners.degree th place z at h1
  change 0 < D*(PadeForwardCorners.degree th place z-PadeForwardCorners.forward th z 0)-
    PadeForwardCorners.active th place z-P*PadeForwardCorners.degree th place z at h2
  change 0 < D*(PadeForwardCorners.degree th place z-PadeForwardCorners.forward th z 0)-
    PadeForwardCorners.forward th z 5-Q*PadeForwardCorners.degree th place z at h3
  apply max_lt_iff.mpr
  constructor <;> apply lt_min_iff.mpr
  · constructor <;> linarith only [h0,h2]
  · constructor <;> linarith only [h1,h3]

/-- Direct no-witness consumer once the actual forward clock/log identities
are supplied. These identities are subsequently derived from the existing
complete-run theorem, not left as assumptions in the actual-cycle client. -/
theorem no_witness_of_coordinates (i : Fin 7) {a b c : ℤ} {M L S : ℕ}
    {t : ℝ} {z : Fin 6 → ℝ}
    (hcoefficient : coefficient (primeFree i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (hc : 0 ≤ c) (hbound : c ≤ (2:ℤ)^S)
    (ht : 0 < t)
    (hclock : PadeForwardCorners.forward theta z 0 = t)
    (hdegree : PadeForwardCorners.degree theta (primeFree i).three z = degree (primeFree i) M L t)
    (hmodulus : PadeForwardCorners.modulus theta (primeFree i).three z = modulus (primeFree i) M L theta t)
    (hactive : PadeForwardCorners.active theta (primeFree i).three z =
      t*Real.logb 2 |(coefficient (primeFree i) a b:ℝ)|)
    (hoffset : PadeForwardCorners.forward theta z 5 = (S:ℝ)*t) :
    ¬PadeForwardCorners.ValidWitness theta (primeFree i).three (primeFree i).nstar (primeFree i).d
      (numeratorRate i).rate (denominatorRate i).rate z := by
  intro hw
  have hguard := threshold_of_witness hw
  rw [hclock,hdegree] at hguard
  have hmargin := margin_of_witness hw
  rw [hclock,hdegree,hmodulus,hactive,hoffset] at hmargin
  exact (not_lt_of_ge
    (PadeLogMasterWitness.prime_free_log_margin_bound i hcoefficient hmaster hc hbound ht hguard)) hmargin

theorem forward_of_equations {th H G u up v S : ℝ} {z : Fin 6 → ℝ}
    (hu : 1-z 0-z 4=u/H)
    (hg : z 2*(1+(th-1)*(1-z 0-z 4))=G/H)
    (hup : (1-z 1)*z 2*(1+(th-1)*(1-z 0-z 4))-z 4=up/H)
    (hv : (1-z 2+z 5)*(1+(th-1)*(1-z 0-z 4))*z 3/(2-th)=v/H)
    (hS : (1-z 2+z 5)*(1+(th-1)*(1-z 0-z 4))+th*(v/H)=S/H) :
    PadeForwardCorners.forward th z =
      ![z 4,u/H,G/H,up/H,v/H,S/H,(u+v)/H,(up+S)/H,z 0,z 1*(G/H)] := by
  funext k
  fin_cases k <;> simp_all [PadeForwardCorners.forward,add_div,mul_assoc]

theorem no_witness_of_forward_vector (i : Fin 7) {a b c : ℤ} {M L S : ℕ}
    {H u g up v : ℝ} {z : Fin 6 → ℝ}
    (hcoefficient : coefficient (primeFree i) a b ≠ 0)
    (hmaster : a*3^M+c=b*2^L) (hc : 0 ≤ c) (hbound : c ≤ (2:ℤ)^S)
    (hH : 0 < H)
    (hf : PadeForwardCorners.forward theta z =
      ![1/H,u,g,up,v,(S:ℝ)/H,(M:ℝ)/H,(L:ℝ)/H,
        Real.logb 2 |(a:ℝ)|/H,Real.logb 2 |(b:ℝ)|/H]) :
    ¬PadeForwardCorners.ValidWitness theta (primeFree i).three
      (primeFree i).nstar (primeFree i).d (numeratorRate i).rate (denominatorRate i).rate z := by
  apply no_witness_of_coordinates i hcoefficient hmaster hc hbound (one_div_pos.mpr hH)
  · simpa using congrFun hf (0 : Fin 10)
  · cases hplace : (primeFree i).three <;>
      simp [PadeForwardCorners.degree,PadeContactRows.degree,hplace,hf] <;> ring
  · cases hplace : (primeFree i).three <;>
      simp [PadeForwardCorners.modulus,PadeContactRows.modulus,hplace,hf] <;> ring
  · cases hplace : (primeFree i).three <;>
      simp [PadeForwardCorners.active,coefficient,hplace,hf] <;> ring
  · simp [hf,div_eq_mul_inv]

theorem normalized_nat_forward_vector {th H G : ℝ} {U Up V S a b : ℕ} {z : Fin 6 → ℝ}
    (hu : 1-z 0-z 4=(U:ℝ)/H)
    (hg : z 2*(1+(th-1)*(1-z 0-z 4))=G/H)
    (hup : (1-z 1)*z 2*(1+(th-1)*(1-z 0-z 4))-z 4=(Up:ℝ)/H)
    (hv : (1-z 2+z 5)*(1+(th-1)*(1-z 0-z 4))*z 3/(2-th)=(V:ℝ)/H)
    (hS : (1-z 2+z 5)*(1+(th-1)*(1-z 0-z 4))+th*((V:ℝ)/H)=(S:ℝ)/H)
    (hz0 : z 0=Real.logb 2 (a:ℝ)/H) (hz1 : z 1=Real.logb 2 (b:ℝ)/G)
    (hz4 : z 4=1/H) (hG : G≠0) :
    PadeForwardCorners.forward th z =
      ![1/H,(U:ℝ)/H,G/H,(Up:ℝ)/H,(V:ℝ)/H,(S:ℝ)/H,
        ((U+V:ℕ):ℝ)/H,((Up+S:ℕ):ℝ)/H,Real.logb 2 (a:ℝ)/H,Real.logb 2 (b:ℝ)/H] := by
  have hf := forward_of_equations hu hg hup hv hS
  simpa only [hz0,hz1,hz4,Nat.cast_add,div_mul_div_cancel₀ hG] using hf

theorem no_witness_of_nat_forward_vector (i : Fin 7) {a b : ℕ} {c : ℤ} {M L S : ℕ}
    {H u g up v : ℝ} {z : Fin 6 → ℝ} (ha : 0<a) (hb : 0<b)
    (hmaster : (a:ℤ)*3^M+c=(b:ℤ)*2^L) (hc : 0≤c) (hbound : c≤(2:ℤ)^S)
    (hH : 0<H)
    (hf : PadeForwardCorners.forward theta z =
      ![1/H,u,g,up,v,(S:ℝ)/H,(M:ℝ)/H,(L:ℝ)/H,
        Real.logb 2 (a:ℝ)/H,Real.logb 2 (b:ℝ)/H]) :
    ¬PadeForwardCorners.ValidWitness theta (primeFree i).three
      (primeFree i).nstar (primeFree i).d (numeratorRate i).rate (denominatorRate i).rate z := by
  have hn : coefficient (primeFree i) (a:ℤ) (b:ℤ) ≠ 0 := by
    cases hplace : (primeFree i).three
    · simpa [coefficient,hplace] using (show (a:ℤ)≠0 by exact_mod_cast ha.ne')
    · simpa [coefficient,hplace] using (show (b:ℤ)≠0 by exact_mod_cast hb.ne')
  apply no_witness_of_forward_vector i hn hmaster hc hbound hH
  have hA : |((a:ℤ):ℝ)|=(a:ℝ) := by
    rw [Int.cast_natCast]
    exact abs_of_nonneg (Nat.cast_nonneg _)
  have hB : |((b:ℤ):ℝ)|=(b:ℝ) := by
    rw [Int.cast_natCast]
    exact abs_of_nonneg (Nat.cast_nonneg _)
  simpa only [hA,hB] using hf

#print axioms normalized_nat_forward_vector
#print axioms no_witness_of_nat_forward_vector
#print axioms no_witness_of_forward_vector
#print axioms forward_of_equations
#print axioms no_witness_of_coordinates

end CollatzConjecture.PadeWitnessCoordinates


/- Source component: PadeActualWitness.lean -/


/-!
Requested direct actual-cycle client for the existing complete Growth
integrator. It consumes the physical author's FINAL complete-run theorem
and the checked seven-row master margin bounds unchanged. No actual-run,
domain, corner, rate, interval, tree or matrix proof is duplicated.
All component authors keep their credit. No complete Growth claim.
-/
namespace CollatzConjecture.PadeActualWitness

set_option maxHeartbeats 400000
set_option maxRecDepth 100000

open PadeContactRows PadeMasterWitness PadePrimeFreeWitness
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
open CompleteRunNormalization

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

theorem actual_height_pos (s : Fin (heavy w).card) (k : ℕ) : 0<height w s k := by
  have h := SingleContraction.source_height_ge_one w ha hd hi (phase w s k)
  change 1≤height w s k at h
  linarith

/-- All ten semantic forward outputs, with ACTUAL natural clocks and
ACTUAL cofactor logarithms. No supplied master or normalization premise. -/
theorem actual_forward_coordinates (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) :
    PadeForwardCorners.forward PadeContactRows.theta (actualParameters w s b j) =
      ![1/height w s b,((rise w s b-1:ℕ):ℝ)/height w s b,
        height w s j/height w s b,((rise w s j-1:ℕ):ℝ)/height w s b,
        ((j-b:ℕ):ℝ)/height w s b,(descentSum w s b (j-b):ℝ)/height w s b,
        (((rise w s b-1)+(j-b):ℕ):ℝ)/height w s b,
        (((rise w s j-1)+descentSum w s b (j-b):ℕ):ℝ)/height w s b,
        Real.logb 2 (cofactor w (phase w s b):ℝ)/height w s b,
        Real.logb 2 (cofactor w (phase w s j):ℝ)/height w s b] := by
  have heq := actual_forward_equations_nat w ha hd hi s hedge
  exact PadeWitnessCoordinates.normalized_nat_forward_vector
    (th:=PadeContactRows.theta)
    heq.1 heq.2.2.1 heq.2.2.2.1 heq.2.2.2.2.1 heq.2.2.2.2.2
    rfl rfl rfl (actual_height_pos w ha hd hi s j).ne'

/-- None of the seven proved Padé witnesses holds at an ACTUAL consecutive
trough run. The certificate's own scale guard supplies its threshold;
no endpoint height floor, supplied master, analytic-size, prime, Growth,
finite verification or table assumption is needed. -/
theorem actual_edge_no_witness (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (i : Fin 7) :
    ¬PadeForwardCorners.ValidWitness PadeContactRows.theta (primeFree i).three
      (primeFree i).nstar (primeFree i).d (numeratorRate i).rate (denominatorRate i).rate
      (actualParameters w s b j) := by
  obtain ⟨c,hc,hbound,hmaster⟩ := actual_edge_master_int w ha hd hi s hedge
  apply PadeWitnessCoordinates.no_witness_of_nat_forward_vector i
    (cofactor_spec w ha hd hi (phase w s b)).1
    (cofactor_spec w ha hd hi (phase w s j)).1
    hmaster hc.le hbound.le (actual_height_pos w ha hd hi s b)
  exact actual_forward_coordinates w ha hd hi s hedge

/-- Exact chronological interface already quantified by Paper206Prefix.Growth.
In particular this applies when both endpoint heights are at least20000. -/
theorem actual_trough_no_witness (s : Fin (heavy w).card) {a : ℕ → ℕ}
    (ht : ActualLastLowTrough.TroughIndices w s a) (r : ℕ) (i : Fin 7) :
    ¬PadeForwardCorners.ValidWitness PadeContactRows.theta (primeFree i).three
      (primeFree i).nstar (primeFree i).d (numeratorRate i).rate (denominatorRate i).rate
      (actualParameters w s (a r) (a (r+1))) := by
  exact actual_edge_no_witness w ha hd hi s (edge_of_troughIndices w s ht r) i

#print axioms actual_forward_coordinates
#print axioms actual_edge_no_witness
#print axioms actual_trough_no_witness

end CollatzConjecture.PadeActualWitness
