import Collatz.Ledger.HLRestartCenter
import Collatz.Ledger.HLRestartMachine

/-!
# Opening a bounded affine path with no initial 2- or 3-adic test

Move the variable 2-part into the numerator. A constant denominator
then permits backwards divisibility by its 2-part and forwards
divisibility by its 3-part. This leaves only the cofactor of 6 at
the opening, with no positivity requirement there.
-/

namespace CollatzConjecture.HLRestartSmooth

open HLScopeFilter HLPriority HLRestartPrice HLGridBound HLPrimePacket
open HLForcedReset HLRestartAffine
open HLRestartSpike (Pure)
open HLRestartCenter (core test)

variable {x y e f g s : Seq} {D : ℕ → ℤ} {a b r C q i j t d : ℕ}

def raw (x s : Seq) (D : ℕ → ℤ) (a r C i : ℕ) : ℤ :=
  2^(C-s i)*((a:ℤ)*2^r*x i+D i)

variable (p : Path e f s D a b r C)
include p

theorem step (hx : Marks x e) (i : ℕ) :
    (2:ℤ)^f i*raw x s D a r C (i+1) = 3*raw x s D a r C i+(b:ℤ)*2^C := by
  have m : f i+(C-s (i+1))=C-s i+e i := by
    have := p.clock i
    have := p.lag i
    have := p.lag (i+1)
    omega
  have eq : (2:ℤ)^e i*x (i+1)=3*(x i:ℤ)+1 := by exact_mod_cast hx.step i
  have B : (2:ℤ)^(C-s i)*2^s i=2^C := by rw [←pow_add,Nat.sub_add_cancel (p.lag _)]
  unfold raw
  rw [←mul_assoc,←pow_add,m,pow_add]
  linear_combination (2:ℤ)^(C-s i)*((a:ℤ)*2^r)*eq +
    (2:ℤ)^(C-s i)*p.step i + (b:ℤ)*B

theorem divides (hx : Marks x e) (bq : b=q*3^t)
    (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (i : ℕ) :
    (q:ℤ) ∣ raw x s D a r C i := by
  induction i with
  | zero => exact dvd_mul_of_dvd_right start _
  | succ i ih =>
    have d : q ∣ b := ⟨_,bq⟩
    have cp := (Nat.coprime_two_right.mpr p.ob).of_dvd_left d
    have v : (q:ℤ) ∣ (2:ℤ)^f i*raw x s D a r C (i+1) := by
      rw [step p hx]
      exact dvd_add (dvd_mul_of_dvd_right ih _)
        (dvd_mul_of_dvd_left (by exact_mod_cast d : (q:ℤ) ∣ (b:ℤ)) _)
    have w : q ∣ 2^f i*(raw x s D a r C (i+1)).natAbs := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr v
    apply Int.natAbs_dvd_natAbs.mp
    exact (cp.pow_right (f i)).dvd_of_dvd_mul_left w

theorem eventual (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) :
    ∃ n, ∀ i, 0 ≤ raw x s D a r C (n+i) := by
  have esc : ∀ n, ∃ k, n < shortcutStep^[k] (x 0) := by
    by_contra! bad
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp u)
      ((hasBoundedOrbit_iff_shortcutBound _).mpr bad)
  obtain ⟨j,_,v⟩ := exists_last_visit_of_unbounded (le_max_left (x 0) C) esc
  refine ⟨j+1,fun i => ?_⟩
  have large := v (date e (j+1+i))
    (lt_of_lt_of_le (by omega : j < j+1+i) (hx.inc.id_le _))
  rw [hx.hit] at large
  have h := p.oa.pos
  have q : (x (j+1+i):ℤ) ≤ (a:ℤ)*2^r*x (j+1+i) := by
    exact_mod_cast Nat.le_mul_of_pos_left (x (j+1+i)) (by positivity : 0 < a*2^r)
  have t := abs_le.mp (p.small (j+1+i))
  exact mul_nonneg (by positivity) (by omega)

theorem opening (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) (bq : b=q*3^t)
    (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) :
    ∃ i z, At (node a b r s D i) (x i) z := by
  have bp := p.ob.pos
  rw [bq] at bp
  have qp : 0 < q := Nat.pos_of_mul_pos_right bp
  obtain ⟨n,pos⟩ := eventual p hx u
  let w (i : ℕ) := (raw x s D a r C (n+i)).toNat/q
  have rwq (i : ℕ) : (q:ℤ)*w i=raw x s D a r C (n+i) := by
    have h : q ∣ (raw x s D a r C (n+i)).toNat := by
      zify
      rw [Int.toNat_of_nonneg (pos _)]
      exact divides p hx bq start _
    have t := congrArg (fun k : ℕ => (k:ℤ)) (Nat.mul_div_cancel' h)
    rw [Nat.cast_mul,Int.toNat_of_nonneg (pos _)] at t
    exact t
  have rec' (i : ℕ) : 2^(drop f n i)*w (i+1)=3*w i+2^C*3^t := by
    apply Int.ofNat_inj.mp
    push_cast
    apply mul_left_cancel₀ (by exact_mod_cast qp.ne' : (q:ℤ) ≠ 0)
    rw [mul_left_comm (q:ℤ),rwq,mul_add,mul_left_comm (q:ℤ),rwq]
    unfold drop
    rw [←Nat.add_assoc n i,step p hx,bq]
    push_cast
    ring
  obtain ⟨y,hy,eq⟩ := HLRestartMachine.normalize (f:=drop f n)
    (fun _ => p.out _) rec' (r:=C) (s:=t) rfl
  let i := n+t
  have h : (2:ℤ)^C*3^t*y 0=w t := by exact_mod_cast eq 0
  have z : (b:ℤ)*2^C*y 0=raw x s D a r C i := by
    rw [bq,←rwq]
    push_cast
    linear_combination (q:ℤ)*h
  have l : (2:ℤ)^(C-s i)*2^s i=2^C := by rw [←pow_add,Nat.sub_add_cancel (p.lag _)]
  refine ⟨i,y 0,?_⟩
  simp only [At,node,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^(C-s i) ≠ 0)
  unfold raw at z
  linear_combination z + (b:ℤ)*(y 0:ℤ)*l

#print axioms step
#print axioms divides
#print axioms eventual
#print axioms opening

theorem tail (i : ℕ) :
    Path (drop e i) (drop f i) (drop s i) (fun n => D (i+n)) a b r C where
  oa := p.oa
  ob := p.ob
  out _ := p.out _
  lag _ := p.lag _
  small _ := p.small _
  clock j := by
    simp only [drop,←Nat.add_assoc]
    exact p.clock _
  step j := by
    simp only [drop,←Nat.add_assoc]
    exact p.step _

variable {L : List Test} {M : ℕ} {high : Bool}

omit p in
theorem no_kept (h : Preferred (test core high M) L x e)
    (m : test core high M ∈ L) (j : keep (tests L) e f)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Pure f d) (size : high=true → core.val (2^d-2) ≤ M)
    (lt : if high then core.val b < core.val a else core.val a < core.val b)
    (p : Path f g s D a b r C) (bq : b=q*3^t)
    (start : (q:ℤ) ∣ (a:ℤ)*2^r*y 0+D 0) : False := by
  obtain ⟨i,z,t⟩ := opening p hy u bq start
  exact HLRestartCenter.no_kept h m (j.trans (keep_tail _ _ i))
    (HLScopeCommon.shift hy i) (HLScopeCommon.unb_shift hy u i)
    (v.tail i) size lt (tail p i) (z:=z) t

omit p in
theorem smooth (h : Preferred (test core true M) L x e)
    (m : test core true M ∈ L) (j : keep (tests L) e f)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (v : Pure f d) (size : core.val (2^d-2) ≤ M)
    (lt : 1 < core.val a) (p : Path f g s D a (3^t) r C) : False := by
  have z := HLRestartCenter.trivial_pow HLRestartCenter.core_three (by decide) t
  apply no_kept h m j hy u v (fun _ => size) _ p (q:=1) (t:=t) (by simp) (by simp)
  simpa [z] using lt

#print axioms tail
#print axioms no_kept
#print axioms smooth

end CollatzConjecture.HLRestartSmooth
