import Collatz.Ledger.HLScopeClusters
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# A 2-adic unit root in the conjugacy class of the positive real root

For r*d>2U every complex root has |z|^U < 2^d. The integer constant
of a monic factor would violate this bound if every 2-adic root of
that factor had |z|^U ≤ 2^(-d).
-/

namespace CollatzConjecture.HLScopeConjugate

open Polynomial IsUltrametricDist
open HLScopeTwoRoot (F two)

variable {u r d j : ℕ}

def Eqn (u r d j : ℕ) {K : Type} [Field K] (z : K) :=
  z^(u+r*j)+2^j*z^u=2^(d+j)

theorem arch {z : ℂ} (h : Eqn u r d j z) (pj : 0<j)
    (big : 2*u < r*d) : ‖z‖^u < 2^d := by
  by_contra! low
  have pos : 0<‖z‖^u := lt_of_lt_of_le (by positivity) low
  have b : (2:ℝ)^2 < ‖z‖^r := by
    apply lt_of_pow_lt_pow_left₀ (by positivity) (n:=u)
    rw [← pow_mul,← pow_mul,Nat.mul_comm r,pow_mul ‖z‖]
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) big).trans_le
      (by rw [Nat.mul_comm r d,pow_mul]; exact pow_le_pow_left₀ (by positivity) low _)
  have v : (2:ℝ)^j*2 < ‖z‖^(r*j) := by
    rw [← pow_succ,pow_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤2*j by omega)).trans_lt
      (by rw [pow_mul]; exact pow_lt_pow_left₀ b (by positivity) pj.ne')
  have t := norm_sub_le ((2:ℂ)^(d+j)) (2^j*z^u)
  rw [← eq_sub_of_add_eq h,norm_pow,norm_mul,norm_pow,norm_pow,
    pow_add ‖z‖,pow_add ‖(2:ℂ)‖] at t
  norm_num at t
  nlinarith only [t,mul_le_mul_of_nonneg_right low (by positivity : (0:ℝ) ≤ 2^j),
    mul_lt_mul_of_pos_left v pos]

theorem local_bound {z : F} (h : Eqn u r d j z) (pr : 0<r) (pj : 0<j)
    : HLScopeTwoRoot.Unit r z ∨ ‖z‖^u ≤ (1/2)^d := by
  rcases lt_trichotomy (‖z‖^r) (1/2) with l|eq|g
  · right
    have t : ‖z^(r*j)‖ < ‖(2:F)^j‖ := by
      rw [norm_pow,pow_mul,norm_pow,two]
      exact pow_lt_pow_left₀ l (by positivity) pj.ne'
    have q : z^u*(z^(r*j)+2^j)=2^(d+j) := by
      unfold Eqn at h
      rw [pow_add] at h
      rw [mul_add,mul_comm (z^u) (2^j)]
      exact h
    have v := congrArg norm q
    rw [norm_mul,norm_add_eq_max_of_norm_ne_norm t.ne,max_eq_right t.le,
      norm_pow,norm_pow,norm_pow,two,pow_add] at v
    exact le_of_eq (mul_right_cancel₀ (by positivity) v)
  · left
    refine ⟨fun q => by rw [q,norm_zero,zero_pow pr.ne'] at eq; norm_num at eq,?_,eq⟩
    by_contra! ge
    have := one_le_pow₀ ge (n:=r)
    linarith
  right
  by_contra! out
  have t : ‖(2:F)^j‖ < ‖z^(r*j)‖ := by
    rw [norm_pow,norm_pow,two,pow_mul]
    exact pow_lt_pow_left₀ g (by positivity) pj.ne'
  have q : z^u*(z^(r*j)+2^j)=2^(d+j) := by
    unfold Eqn at h
    rw [pow_add] at h
    rw [mul_add,mul_comm (z^u) (2^j)]
    exact h
  have v := congrArg norm q
  rw [norm_mul,norm_add_eq_max_of_norm_ne_norm t.ne',max_eq_left t.le] at v
  rw [norm_pow,norm_pow,two] at t
  rw [norm_pow,norm_pow,norm_pow,two,pow_add] at v
  exact ((mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<(1/2)^d)).trans_le
    (mul_le_mul_of_nonneg_right out.le (by positivity))).ne v.symm

private theorem integer {k : ℤ} {n : ℕ}
    (h : ‖(k:F)‖^u ≤ (1/2)^n) (nz : k ≠ 0) :
    (2:ℝ)^n ≤ ‖(k:ℂ)‖^u := by
  have t := PadicAlgCl.norm_extends 2 ((k^u:ℤ) : ℚ_[2])
  rw [map_intCast,Int.cast_pow,norm_pow] at t
  have p : ((2:ℤ)^n) ∣ k^u := by
    apply (Padic.norm_int_le_pow_iff_dvd (p:=2) _ _).mp
    rw [← t,zpow_neg,zpow_natCast]
    norm_num
    simpa [one_div] using h
  have l := Int.natAbs_le_of_dvd_ne_zero p (pow_ne_zero _ nz)
  rw [Int.natAbs_pow,Int.natAbs_pow] at l
  rw [Complex.norm_intCast,← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast l


private theorem roots (K : Type) [NormedField K] [CharZero K] [IsAlgClosed K]
    {P : ℤ[X]} (m : P.Monic) :
    ∃ s : Multiset K, s.card=P.natDegree ∧ ‖s.prod‖=‖(P.coeff 0 : K)‖ ∧
      ∀ x ∈ s, aeval x P=0 := by
  let Q := P.map (algebraMap ℤ K)
  have qm : Q.Monic := m.map _
  have spl := IsAlgClosed.splits Q
  refine ⟨Q.roots,spl.natDegree_eq_card_roots.symm.trans (m.natDegree_map _),?_,?_⟩
  · have t := congrArg norm (spl.coeff_zero_eq_prod_roots_of_monic qm)
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at t
    rw [← t]
    simp [Q]
  intro z a
  exact (eval_map_algebraMap _ _).symm.trans ((mem_roots qm.ne_zero).mp a)

private theorem strict (s : Multiset ℂ) (t : 0<s.card)
    (b : ∀ z ∈ s, ‖z‖^u<(2:ℝ)^d) : ‖s.prod‖^u < 2^(d*s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp at t
  | cons x s ih =>
    have h := b x (Multiset.mem_cons_self _ _)
    have y : ‖s.prod‖^u ≤ (2:ℝ)^(d*s.card) := by
      rcases Nat.eq_zero_or_pos s.card with a|a
      · rw [Multiset.card_eq_zero.mp a]
        simp
      exact (ih a (fun _ v => b _ (Multiset.mem_cons_of_mem v))).le
    rw [Multiset.prod_cons,Multiset.card_cons,norm_mul,mul_pow,Nat.mul_succ,
      pow_add,mul_comm ((2:ℝ)^(d*s.card))]
    exact (mul_le_mul_of_nonneg_left y (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right h (by positivity))

private theorem weak (s : Multiset F) (b : ∀ z ∈ s, ‖z‖^u≤(1/2)^d) :
    ‖s.prod‖^u ≤ (1/2)^(d*s.card) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have h := b x (Multiset.mem_cons_self _ _)
    have y := ih (fun _ v => b _ (Multiset.mem_cons_of_mem v))
    rw [Multiset.prod_cons,Multiset.card_cons,norm_mul,mul_pow,Nat.mul_succ,
      pow_add,mul_comm (((1:ℝ)/2)^(d*s.card))]
    exact mul_le_mul h y (by positivity) (by positivity)

theorem unit_factor {P : ℤ[X]} (m : P.Monic) (n : 0<P.natDegree)
    (pu : 0<u) (pr : 0<r) (pj : 0<j) (big : 2*u<r*d)
    (hc : ∀ z : ℂ, aeval z P=0 → Eqn u r d j z)
    (hf : ∀ z : F, aeval z P=0 → Eqn u r d j z) :
    ∃ z : F, aeval z P=0 ∧ HLScopeTwoRoot.Unit r z := by
  by_contra! bad
  have nz : P.coeff 0≠0 := by
    intro zero
    have h := hc 0 (by rw [← eval_map_algebraMap,← coeff_zero_eq_eval_zero,coeff_map,zero,map_zero])
    unfold Eqn at h
    rw [zero_pow (Nat.add_pos_left pu _).ne',zero_pow pu.ne',mul_zero,add_zero] at h
    exact (pow_ne_zero _ two_ne_zero) h.symm
  obtain ⟨s,k,w,h⟩ := roots ℂ m
  have t := strict s (by omega) (fun z l => arch (hc z (h z l)) pj big)
  rw [k,w] at t
  obtain ⟨v,a,b,c⟩ := roots F m
  have y := weak v (fun z l => (local_bound (hf z (c z l)) pr pj).resolve_left (bad z (c z l)))
  rw [a,b] at y
  exact (not_lt_of_ge (integer y nz)) t


noncomputable def equation (u r d j : ℕ) : ℤ[X] :=
  X^(u+r*j)+(C (2^j)*X^u-C (2^(d+j)))

theorem equation_monic (pr : 0<r) (pj : 0<j) (u d : ℕ) : (equation u r d j).Monic := by
  have p := Nat.mul_pos pr pj
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_sub_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
    exact_mod_cast (show u<u+r*j by omega)
  apply lt_of_le_of_lt degree_C_le
  exact_mod_cast (show 0<u+r*j by omega)

theorem equation_eval {K : Type} [Field K] [CharZero K] (x : K) :
    aeval x (equation u r d j)=0 ↔ Eqn u r d j x := by
  simp [equation,Eqn,← add_sub_assoc,map_ofNat,sub_eq_zero]

def Positive (z : F) := ∃ w : ℝ, 1<w ∧ ∀ P : ℤ[X], aeval z P=0 → aeval w P=0

theorem conjugate (pu : 0<u) (pr : 0<r) (pj : 0<j) (big : 2*u<r*d)
    {y : ℝ} (gt : 1<y) (h : Eqn u r d j y) :
    ∃ z : F, Eqn u r d j z ∧ HLScopeTwoRoot.Unit r z ∧ Positive z := by
  have q := (equation_eval y).mpr h
  have a : IsIntegral ℤ y := ⟨_,equation_monic pr pj u d,q⟩
  have b := minpoly.isIntegrallyClosed_dvd a q
  have lift {K : Type} [Field K] [CharZero K] (z : K) (e : aeval z (minpoly ℤ y)=0) :
      Eqn u r d j z :=
    (equation_eval z).mp (aeval_eq_zero_of_dvd_aeval_eq_zero b e)
  obtain ⟨z,t,v⟩ := unit_factor (minpoly.monic a) (minpoly.natDegree_pos a) pu pr pj big lift lift
  have az : IsIntegral ℤ z := ⟨_,minpoly.monic a,t⟩
  have eq : minpoly ℤ z=minpoly ℤ y :=
    eq_of_monic_of_associated (minpoly.monic az) (minpoly.monic a)
      ((minpoly.irreducible az).associated_of_dvd (minpoly.irreducible a)
        (minpoly.isIntegrallyClosed_dvd az t))
  refine ⟨z,lift _ t,v,y,gt,fun P e => ?_⟩
  have d := minpoly.isIntegrallyClosed_dvd az e
  rw [eq] at d
  exact aeval_eq_zero_of_dvd_aeval_eq_zero d (minpoly.aeval _ _)

#print axioms conjugate
#print axioms unit_factor
#print axioms arch
#print axioms local_bound


end CollatzConjecture.HLScopeConjugate
