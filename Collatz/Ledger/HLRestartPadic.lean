import Collatz.Ledger.HLRestartCenter
import Collatz.Ledger.HLRestartDyadic

/-!
# Divisibility at flat interiors passes to signed restarts

If powers of the date sequence are aperiodic modulo a prime l,
a primitive denominator in a signed schedule is coprime to l.
In particular arbitrary powers of l dividing all sufficiently
deep centered marks divide the corresponding output marks.
-/

namespace CollatzConjecture.HLRestartPadic

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice
open HLRestartCenter (Clears)
open HLRestartSpike (Ones)
open HLRestartFlats (Interior)
open HLResidue Finset

variable {x e f y w : Seq} {p q : Terms} {D d k i n : ℕ}

private def coeff : Terms → ℕ → ℤ
  | [],_ => 0
  | (k,a)::p,j => (if j=k then (a:ℤ) else 0) + coeff p j

private theorem eval (h : Fits p d) (u : Seq) (i : ℕ) :
    (dot p u i:ℤ) = ∑ j ∈ range (d+1), coeff p j*(u (i+j):ℤ) := by
  induction p with
  | nil => simp [dot,coeff]
  | cons a p ih =>
    obtain ⟨k,a⟩ := a
    have hd : k ≤ d := h (k,a) (by simp)
    have ht : Fits p d := fun t m => h t (List.mem_cons_of_mem _ m)
    simp only [dot,coeff,Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,ih ht]
    simp [ite_mul,hd]

variable {l : ℕ} [Fact l.Prime]

/-- Pull the prime part of the denominator out of both equations
of a signed schedule, including the equation of the marks. -/
private theorem primitive (h : Free (fun i => (2:ZMod l)^(date e i)))
    (two : (2:ZMod l) ≠ 0) (pos : 0<D) (c : ℕ → ℤ) (u v : Seq)
    (eq : ∀ i, (∑ j ∈ range (d+1), c j*(2:ℤ)^(date e (i+j))) = (D:ℤ)*2^w i)
    (val : ∀ i, (∑ j ∈ range (d+1), c j*(u (i+j):ℤ)) = (D:ℤ)*(v i:ℤ)) :
    ∃ (R : ℕ) (b : ℕ → ℤ), l.Coprime R ∧
       ∀ i, (∑ j ∈ range (d+1), b j*(u (i+j):ℤ)) = (R:ℤ)*(v i:ℤ) := by
  induction D using Nat.strong_induction_on generalizing c with
  | ind D ih =>
    have field (i : ℕ) : (∑ j ∈ range (d+1), (c j:ZMod l)*2^(date e (i+j))) =
        (D:ZMod l)*2^w i := by
      have a := congrArg (fun z : ℤ => (z : ZMod l)) (eq i)
      push_cast at a
      exact a
    by_cases nz : ∃ j ≤ d, (c j:ZMod l) ≠ 0
    · refine ⟨D,c,(Fact.out : l.Prime).coprime_iff_not_dvd.mpr ?_,val⟩
      intro bad
      have a := filtered h (fun j => (c j:ZMod l)) nz
      have z : (D:ZMod l)=0 := by
        have h : ((D:ℤ):ZMod l)=0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (by exact_mod_cast bad)
        simpa using h
      apply Nat.zero_ne_one (a 0 1 ?_)
      intro j
      dsimp only
      rw [field,field,z,zero_mul,zero_mul]
    push Not at nz
    have z : (D:ZMod l)=0 := by
      have a := field 0
      have b : (∑ j ∈ range (d+1), (c j:ZMod l)*2^(date e (0+j))) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [nz j (by have := mem_range.mp hj; omega),zero_mul]
      exact (mul_eq_zero.mp (a.symm.trans b)).resolve_right (pow_ne_zero _ two)
    have div : l ∣ D := by
      have zz : ((D:ℤ):ZMod l) = 0 := by simpa using z
      have di := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp zz
      exact_mod_cast di
    obtain ⟨k,hk⟩ := div
    have pr := (Fact.out : l.Prime)
    have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ pos : 0 < l*k)
    have kl : k < D := by
      rw [hk]
      exact lt_mul_of_one_lt_left kp pr.one_lt
    apply ih k kl kp (fun j => c j/(l:ℤ))
    all_goals
      intro i
      apply mul_left_cancel₀ (by exact_mod_cast pr.ne_zero : (l:ℤ) ≠ 0)
      rw [Finset.mul_sum,← mul_assoc,← Nat.cast_mul,← hk]
      first | rw [← eq i] | rw [← val i]
      apply sum_congr rfl
      intro j hj
      have b : (l:ℤ) ∣ c j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
        (nz j (by have := mem_range.mp hj; omega))
      rw [← mul_assoc,Int.mul_ediv_cancel' b]

variable (two : (2:ZMod l) ≠ 0)
include two

theorem coprime : l.Coprime 2 := by
  apply (Fact.out : l.Prime).coprime_iff_not_dvd.mpr
  intro h
  apply two
  have z : ((2:ℤ):ZMod l)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr (by exact_mod_cast h)
  simpa using z

/-- A common affine congruence at the window of a signed schedule
survives at the restart, even if the written denominator is divisible
by the prime and even when the modulus is a higher prime power. -/
theorem window (a : Admissible x e p q d D w) (h : Aperiodic l e)
    {r t : ℕ} (hit : ∀ j ≤ d, l^k ∣ r*x (i+j)+t) :
    l^k ∣ r*value x e p q D w i+t := by
  let c j := coeff p j - coeff q j
  let u j := 2^date e j*(r*x j+t)
  let v j := 2^w j*(r*value x e p q D w j+t)
  have eq (n : ℕ) : (∑ j ∈ range (d+1), c j*(2:ℤ)^date e (n+j)) = (D:ℤ)*2^w n := by
    have m := eval a.fitsP (power e) n
    have b := eval a.fitsQ (power e) n
    rw [a.dates] at m
    simp only [power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at m b
    simp only [c,sub_mul,sum_sub_distrib,← m,← b]
    ring
  have val (n : ℕ) : (∑ j ∈ range (d+1), c j*(u (n+j):ℤ)) = (D:ℤ)*(v n:ℤ) := by
    have sc : (∑ j ∈ range (d+1), c j*((2:ℤ)^date e (n+j)*x (n+j))) =
        (D:ℤ)*2^w n*value x e p q D w n := by
      have m := eval a.fitsP (scaled x e) n
      have b := eval a.fitsQ (scaled x e) n
      rw [a.balance,←a.exact_value] at m
      simp only [scaled,power,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at m b
      simp only [c,sub_mul,sum_sub_distrib,← m,← b]
      ring
    have form (j : ℕ) : c j*(u (n+j):ℤ) =
        (r:ℤ)*(c j*((2:ℤ)^date e (n+j)*x (n+j)))+
        (t:ℤ)*(c j*(2:ℤ)^date e (n+j)) := by
      unfold u
      push_cast
      ring
    simp only [form,sum_add_distrib,←Finset.mul_sum,sc,eq,v]
    push_cast
    ring
  obtain ⟨R,b,co,g⟩ := primitive h two a.den_pos c u v eq val
  have div : ((l^k:ℕ):ℤ) ∣ (R:ℤ)*(v i:ℤ) := by
    rw [←g]
    apply Finset.dvd_sum
    intro j hj
    apply dvd_mul_of_dvd_right
    have z : l^k ∣ u (i+j) := dvd_mul_of_dvd_right
      (hit j (by have := mem_range.mp hj; omega)) _
    exact_mod_cast z
  have m : l^k ∣ R*v i := by exact_mod_cast div
  exact ((coprime two).pow_left k |>.pow_right (w i)).dvd_of_dvd_mul_left
    ((co.pow_left k).dvd_of_dvd_mul_left m)

omit two [Fact l.Prime] in
theorem flat (hx : Marks x e) (t : Ones e i n) :
    2^n*(x (i+n)+1)=3^n*(x i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y := ih (fun j l u => t j l (by omega))
    have z := hx.step (i+n)
    rw [t _ (by omega) (by omega),pow_one] at z
    rw [pow_succ,pow_succ',←Nat.add_assoc,mul_assoc,
      show 2*(x (i+n+1)+1)=3*(x (i+n)+1) by omega,←mul_assoc,
      mul_comm _ (3:ℕ),mul_assoc,y,mul_assoc]

theorem transfer (three : l.Coprime 3) (s : Schedule x e p q d D w)
    (u : HasUnboundedOrbit (x 0)) (b : Bounded e) (h : Aperiodic l e)
    (c : Clears x e 1 (l^k)) :
    Clears (value x e p q D w) (fun i => w (i+1)-w i) 1 (l^k) := by
  obtain ⟨B,dr⟩ := HLScopeAdaptive.drift_signed s b
  obtain ⟨m,c⟩ := c
  let f := fun i => w (i+1)-w i
  let y := value x e p q D w
  have a := s.admissible (HLScopeCommon.pos_shift s.marks 0) u
  let N := (2*B+1)*(2*m+d)
  refine ⟨N,fun i fi => ?_⟩
  have ff : Ones f i N := fun j v z => fi.2 j (by omega) z
  obtain ⟨j,lo,hi,q⟩ := HLRestartSpike.quiet s.marks dr ff
  have t : l^k ∣ 1*y (j+m)+1 := by
    apply window two a h
    intro r hr
    rw [one_mul]
    have g := c (j+m+r) ⟨by omega,fun n z v => q n (by omega) (by omega)⟩
    rwa [one_mul] at g
  rw [one_mul] at t ⊢
  have z : Ones f i (j+m-i) := fun r a b => ff r a (by unfold N; omega)
  have v : 2^(j+m-i)*(y (i+(j+m-i))+1)=3^(j+m-i)*(y i+1) := flat a.output z
  rw [Nat.add_sub_of_le (by omega : i ≤ j+m)] at v
  apply ((three.pow_left k).pow_right (j+m-i)).dvd_of_dvd_mul_left
  rw [←v]
  exact dvd_mul_of_dvd_right t _

#print axioms window
#print axioms flat
#print axioms transfer

end CollatzConjecture.HLRestartPadic
