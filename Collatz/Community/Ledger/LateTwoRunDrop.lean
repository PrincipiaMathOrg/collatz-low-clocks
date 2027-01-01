import Collatz.Community.Ledger.Q5InversePrefix

/-! A symbolic two-run source that first falls at a prescribed late clock.
Only the balances at the three block boundaries are required. -/
namespace CollatzConjecture.LateTwoRunDrop
open Function ProtectedRunReturnAlgebra BalancedAlternatingDonors Q5InversePrefix
set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem halves (c m : ℕ) : shortcutStep^[c] (2^c*m) = m := by
  induction c with
  | zero => simp
  | succ c ih =>
    have he : Even (2^(c+1)*m) := by
      rw [show 2^(c+1)*m=2*(2^c*m) by rw [pow_succ]; ring,Nat.even_iff]
      omega
    have hs := two_mul_step (2^(c+1)*m)
    rw [ite_eq_left he,pow_succ] at hs
    have hstep : shortcutStep (2^(c+1)*m) = 2^c*m := by
      rw [pow_succ]
      rw [show 2^c*2*m=2*(2^c*m) by ring] at hs ⊢
      omega
    rw [iterate_succ_apply,hstep,ih]

private theorem climb (a i u : ℕ) (hi : i ≤ a) (hu : 0 < u) :
    2^a*u-1 ≤ shortcutStep^[i] (2^a*u-1) := by
  have he : 2^a*u=2^i*(2^(a-i)*u) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  rw [he, all_odd_prefix i _ (by positivity)]
  exact Nat.sub_le_sub_right
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) i)) _

/-- The terminal falling step is the first strict decrease below n.
This is a claim about descent, not about the earliest possible merger. -/
theorem first_drop (n m a b c u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hn : n+1=2^a*u) (hmid : 3^a*u+1=2^(b+1)*v)
    (hend : 3^b*v=2^c*m+1) (hy : n < 2^b*v)
    (hm : 0 < m) (hl : m < n) (h2 : n ≤ 2*m) :
    shortcutStep^[c+(b+(a+1))] n=m ∧
      (∀ i < c+(b+(a+1)), n ≤ shortcutStep^[i] n) ∧ MeetsSmaller n := by
  have hstart : shortcutStep^[a] n=3^a*u-1 := by
    rw [show n=2^a*u-1 by omega,all_odd_prefix a u hu]
  have hmid' : 3^a*u+1=2*(2^b*v) := by rw [hmid,pow_succ]; ring
  have hfirst : shortcutStep^[a+1] n=2^b*v-1 := by
    have he : 3^a*u-1=2^1*(2^b*v-1) := by norm_num; omega
    rw [show a+1=1+a by omega,iterate_add_apply,hstart,he,halves]
  have hsecond : shortcutStep^[b+(a+1)] n=2^c*m := by
    rw [iterate_add_apply,hfirst,all_odd_prefix b v hv,hend]
    omega
  have ht : shortcutStep^[c+(b+(a+1))] n=m := by
    rw [iterate_add_apply,hsecond,halves]
  refine ⟨ht,?_,via_target n m _ 0 hm hl ht.symm⟩
  intro i hi
  by_cases h : i ≤ a
  · rw [show n=2^a*u-1 by omega]
    exact climb a i u h hu
  by_cases g : i ≤ b+(a+1)
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, i=j+(a+1) := ⟨i-(a+1),by omega⟩
    rw [hj,iterate_add_apply,hfirst]
    exact le_trans (show n ≤ 2^b*v-1 by omega) (climb b j v (by omega) hv)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i=j+(b+(a+1)) := ⟨i-(b+(a+1)),by omega⟩
  have hc : 1 ≤ c-j := by omega
  have he : 2^c*m=2^j*(2^(c-j)*m) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : j ≤ c)]
  rw [hj,iterate_add_apply,hsecond,he,halves]
  have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hc
  exact le_trans h2 (Nat.mul_le_mul_right m (by simpa using hle))

def Drop72 (n m : ℕ) : Prop :=
  shortcutStep^[72] n=m ∧ (∀ i < 72, n ≤ shortcutStep^[i] n) ∧ MeetsSmaller n

/-- Six binary classes. Each gives a first descent at time 72 for
every natural cofactor. The scope audit against the earlier 71-step
filters additionally fixes the source residue modulo 3^14. -/
theorem six_late_families (t : ℕ) :
    Drop72 (919431268235874009087+2^72*t) (575196247136410590197+3^45*t) ∧
    Drop72 (2148674779076573790207+2^72*t) (1344211048654957115723+3^45*t) ∧
    Drop72 (1255184266813681696767+2^72*t) (785243339745411282032+3^45*t) ∧
    Drop72 (1543271846937295323135+2^72*t) (965470944198821651786+3^45*t) ∧
    Drop72 (2235474473661918871551+2^72*t) (1398512941904544429404+3^45*t) ∧
    Drop72 (1978956383314289623039+2^72*t) (1238035211825103050618+3^45*t) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold Drop72
    apply first_drop _ _ 17 28 26 (7014703889739029+36028797018963968*t) (1687332994709969+8666449635704832*t)
      <;> norm_num <;> omega
  · unfold Drop72
    apply first_drop _ _ 18 27 26 (8196543804460807+18014398509481984*t) (11829692903288179+25999348907114496*t)
      <;> norm_num <;> omega
  · unfold Drop72
    apply first_drop _ _ 21 24 26 (598518498808709+2251799813685248*t) (186583843710077729+701982420492091392*t)
      <;> norm_num <;> omega
  · unfold Drop72
    apply first_drop _ _ 23 22 26 (183972340457117+562949953421312*t) (2064674013480674345+6317841784428822528*t)
      <;> norm_num <;> omega
  · unfold Drop72
    apply first_drop _ _ 31 14 26 (1040973921149+2199023255552*t) (19622250284396987121353+41451359947637504606208*t)
      <;> norm_num <;> omega
  · unfold Drop72
    apply first_drop _ _ 33 12 26 (230380844245+549755813888*t) (156335579410662768604433+373062239528737541455872*t)
      <;> norm_num <;> omega

#print axioms first_drop
#print axioms six_late_families
end CollatzConjecture.LateTwoRunDrop
