import Collatz.Ledger.HLScopeWideDecode
import Mathlib.NumberTheory.Padics.Complex

/-!
# A unit root for reflected jumps

Scale by an r-th root of 2. In the resulting monic polynomial the
value at 1 has norm less than one, so some root has distance less
than one to 1. This proves the required unit property directly.
-/

namespace CollatzConjecture.HLScopeTwoRoot

open Polynomial IsUltrametricDist

abbrev F := PadicAlgCl 2
variable {r u d j c : ℕ} {z p : F}

theorem two : ‖(2:F)‖ = 1/2 := by
  have h := PadicAlgCl.norm_extends 2 (2:ℚ_[2])
  rw [map_ofNat] at h
  exact h.trans (by simpa using Padic.norm_p (p:=2))

theorem minus (x y : F) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max x (-y)

theorem norm_left {x y : F} (h : ‖x-y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  by_contra no
  have n : ‖x‖≠‖-y‖ := by rwa [norm_neg,ne_comm]
  rw [sub_eq_add_neg,norm_add_eq_max_of_norm_ne_norm n] at h
  exact (not_lt_of_ge (le_max_left _ _)) h

private theorem factor (r : Multiset F)
    (h : ‖(r.map fun x => 1-x).prod‖ < 1) : ∃ x ∈ r, ‖1-x‖ < 1 := by
  induction r using Multiset.induction_on with
  | empty => simp at h
  | cons x r ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul] at h
    rcases lt_or_ge ‖1-x‖ 1 with t|t
    · exact ⟨x,Multiset.mem_cons_self _ _,t⟩
    obtain ⟨w,m,b⟩ := ih ((le_mul_of_one_le_left (norm_nonneg _) t).trans_lt h)
    exact ⟨w,Multiset.mem_cons.mpr (Or.inr m),b⟩

private theorem unit {h : ℕ} {A : F} (ph : 0 < h) (small : ‖A‖ < 1) (u : ℕ) :
    ∃ t : F, ‖t‖=1 ∧ t^(u+h)+t^u=A := by
  let P : F[X] := X^(u+h)+(X^u-C A)
  have mp : P.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · rw [degree_X_pow]
      exact_mod_cast (show u<u+h by omega)
    apply lt_of_le_of_lt degree_C_le
    exact_mod_cast (show 0<u+h by omega)
  have sm : ‖P.eval 1‖ < 1 := by
    have eq : P.eval 1=(2:F)-A := by simp [P]; ring
    rw [eq]
    exact (minus _ _).trans_lt (max_lt (by rw [two]; norm_num) small)
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic mp] at sm
  obtain ⟨t,m,p⟩ := factor _ sm
  have norm := norm_left (show ‖1-t‖ < ‖(1:F)‖ by rwa [norm_one])
  have v : P.eval t=0 := (mem_roots mp.ne_zero).mp m
  simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_C] at v
  exact ⟨t,norm.trans (norm_one),by linear_combination v⟩

noncomputable def rate (r : ℕ) (z : F) := 2/z^r

def Root (r u d j : ℕ) (z : F) := z^(u+r*j)+2^j*z^u=2^(d+j)

structure Unit (r : ℕ) (z : F) : Prop where
  nz : z≠0
  sm : ‖z‖ < 1
  eq : ‖z‖^r=1/2

theorem Unit.rate (h : Unit r z) : ‖rate r z‖=1 := by
  rw [HLScopeTwoRoot.rate,norm_div,norm_pow,two,h.eq]
  norm_num

theorem entry (pr : 0 < r) (pc : 0 < c) (pj : 0 < j) (eq : u+c=r*d) :
    ∃ z, Root r u d j z ∧ Unit r z ∧ (c=r → rate r z=1) := by
  obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq (2:F) pr
  have nz : a≠0 := by
    intro t
    rw [t,zero_pow pr.ne'] at e
    exact two_ne_zero e.symm
  have q : ‖a‖^r=1/2 := by rw [← norm_pow,e,two]
  have sm : ‖a‖<1 := by
    by_contra! bad
    have v := one_le_pow₀ bad (n:=r)
    linarith
  obtain ⟨t,b,v,l⟩ : ∃ t : F, ‖t‖=1 ∧ t^(u+r*j)+t^u=a^c ∧ (c=r → t=1) := by
    by_cases r0 : c=r
    · exact ⟨1,norm_one,by rw [r0,e,one_pow,one_pow]; norm_num,fun _ => rfl⟩
    obtain ⟨t,h,k⟩ := unit (Nat.mul_pos pr pj) (A:=a^c)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) sm pc.ne') u
    exact ⟨t,h,k,fun t => (r0 t).elim⟩
  have norm : ‖a*t‖=‖a‖ := by rw [norm_mul,b,mul_one]
  refine ⟨a*t,?_,⟨mul_ne_zero nz (norm_pos_iff.mp (by rw [b]; norm_num)),
    norm.trans_lt sm,by rw [norm,q]⟩,fun h => ?_⟩
  · unfold Root
    have d0 : (2:F)^d=a^u*a^c := by rw [←pow_add,eq,pow_mul,e]
    rw [mul_pow,mul_pow,pow_add a u (r*j),pow_mul,e,pow_add (2:F) d j,d0,← v]
    ring
  rw [l h,mul_one,rate,e,div_self two_ne_zero]

theorem Root.norm (q : Root r u d j z) (h : Unit r z) (eq : u+c=r*d) :
    ‖1+rate r z^j‖=‖z‖^c := by
  have nz := h.nz
  have v : 1+rate r z^j=rate r z^(d+j)*z^c := by
    unfold Root at q
    have e : r*(d+j)=(u+r*j)+c := by rw [Nat.mul_add,← eq]; omega
    unfold rate
    rw [div_pow,div_pow,← pow_mul,← pow_mul,e,pow_add z (u+r*j) c,pow_add z u (r*j)]
    rw [pow_add z u (r*j)] at q
    field_simp
    linear_combination q
  rw [v,norm_mul,norm_pow,h.rate,one_pow,one_mul,norm_pow]

theorem powers (h : ‖p‖=1) (k : ℕ) : ‖p^k-1‖ ≤ ‖p-1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',show p*p^k-1=p*(p^k-1)+(p-1) by ring]
    apply le_trans (norm_add_le_max _ _)
    rw [norm_mul,h,one_mul]
    exact max_le ih le_rfl

private theorem free {a : F} (na : a ≠ 1) (small : ‖a-1‖ < 1/2)
    (unit : ‖a‖=1) {k : ℕ} (pk : 0 < k) : a^k≠1 := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    have sum : ‖a+1‖=1/2 := by
      have t : ‖(2:F)-(a+1)‖<‖(2:F)‖ := by
        rw [two,show (2:F)-(a+1)=-(a-1) by ring,norm_neg]
        exact small
      exact (norm_left t).trans two
    have sq : ‖a^2-1‖=‖a-1‖*(1/2) := by
      rw [show a^2-1=(a-1)*(a+1) by ring,norm_mul,sum]
    have pos := norm_pos_iff.mpr (sub_ne_zero.mpr na)
    have less : ‖a^2-1‖ < ‖a-1‖ := by rw [sq]; linarith
    have b : ‖a^2‖=1 := by rw [norm_pow,unit,one_pow]
    rcases Nat.even_or_odd k with ⟨m,t⟩|⟨m,t⟩
    · have n : a^2≠1 := by
        intro e
        rw [e,sub_self,norm_zero] at sq
        linarith
      rw [show k=2*m by omega,pow_mul]
      exact ih m (by omega) n (less.trans small) b (by omega)
    intro e
    rw [show k=2*m+1 by omega,pow_succ,pow_mul] at e
    have l := (powers b m).trans_lt less
    have v : ‖1-a‖ < ‖a-1‖ := by
      have y : 1-a=((a^2)^m-1)*a := by rw [sub_mul,e,one_mul]
      rw [y,norm_mul,unit,mul_one]
      exact l
    rw [norm_sub_rev] at v
    exact lt_irrefl _ v

theorem Unit.inverse (h : Unit r z) {a b : ℕ} (lt : a < b) : ‖z‖^b < ‖z‖^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [pow_add]
  exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr h.nz) _)
    (pow_lt_one₀ (norm_nonneg _) h.sm (by omega))

theorem Root.all (q : Root r u d j z) (h : Unit r z) (eq : u+c=r*d)
    (big : r < c) {k : ℕ} (pk : 0 < k) : rate r z^k ≠ 1 := by
  let p := rate r z
  have v : ‖1+p^j‖=‖z‖^c := q.norm h eq
  have t : ‖1+p^j‖<1/2 := by
    rw [v,← h.eq]
    exact h.inverse big
  have b : -(p^j)≠1 := by
    intro no
    have e : 1+p^j=0 := by rw [← no,neg_add_cancel]
    rw [e,norm_zero] at v
    exact (pow_pos (norm_pos_iff.mpr h.nz) c).ne v
  have g : ‖-(p^j)-1‖<1/2 := by rw [show -(p^j)-1=-(1+p^j) by ring,norm_neg]; exact t
  have o : ‖-(p^j)‖=1 := by rw [norm_neg,norm_pow,show ‖p‖=1 from h.rate,one_pow]
  intro no
  apply free b g o (show 0<2*k by omega)
  rw [pow_mul,neg_sq,← pow_mul,← pow_mul,show j*(2*k)=k*(j*2) by ring,pow_mul]
  change p^k = 1 at no
  rw [no,one_pow]

theorem Root.own (q : Root r u d j z) (h : Unit r z) (eq : u+c=r*d)
    (ne : c≠r) : rate r z^j ≠ 1 := by
  intro no
  have v := q.norm h eq
  rw [no,one_add_one_eq_two,two,← h.eq] at v
  rcases lt_or_gt_of_ne ne with l|l
  · exact (h.inverse l).ne v
  exact (h.inverse l).ne v.symm

#print axioms Root.all
#print axioms Root.own
#print axioms entry
#print axioms Root.norm

end CollatzConjecture.HLScopeTwoRoot
