import Collatz.Ledger.PowerHartSplit
import Collatz.Community.Ledger.DeterministicAffineMerger

/-!
# Uniform agreement on one binary subprogression for each bounded type

Use the merger of the two integer forms before transferring the
residue to the odd-slope parameter. The time depends on the relative
exponent and the signed offset only.
-/
namespace CollatzConjecture.PowerHart
open PowerPairTransfer (Inv)
open DeterministicAffineMerger (det_merger T_iter_natCast)
noncomputable section
set_option maxRecDepth 56000
set_option maxHeartbeats 16000000

variable {P : ℕ → Prop} {d k : ℕ} {c : ℤ}

theorem times (inv : Inv P) (u n : ℕ) : P n ↔ P (shortcutStep^[u] n) := by
  induction u generalizing n with
  | zero => rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

def duration (k : ℕ) (c : ℤ) := Classical.choose (det_merger k c)

theorem fit (x : Arm) (d : ℕ) (r : ℤ) :
    ∃ t, t < (2:ℕ)^d ∧ ∀ n : ℕ, ∃ j : ℤ, (x.val (2^d*n+t):ℤ) = r+2^d*j := by
  have co : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  obtain ⟨u,v,e⟩ : IsCoprime ((3:ℤ)^x.i) (2^d) :=
    IsCoprime.pow_right (IsCoprime.pow_left co)
  let z:=u*(r-x.a)
  have p : 0 < (2:ℤ)^d := by positivity
  have eq : z%(2^d)+2^d*(z/(2^d))=z := Int.emod_add_mul_ediv z _
  have m : ((z%(2^d)).toNat : ℤ) = z%(2^d) := Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')
  have l : ((z%(2^d)).toNat : ℤ) < 2^d := by rw [m]; exact Int.emod_lt_of_pos _ p
  refine ⟨(z%(2^d)).toNat,by exact_mod_cast l,fun n => ?_⟩
  refine ⟨(3:ℤ)^x.i*(n-z/(2^d))-(r-x.a)*v,?_⟩
  unfold Arm.val
  push_cast
  rw [m]
  unfold z at *
  linear_combination (3:ℤ)^x.i * eq + (r-x.a)*e

def offset (x y : Arm) (k : ℕ) : ℤ := (y.a:ℤ)-3^k*x.a

theorem serves (inv : Inv P) (x y : Arm) (h : y.i=x.i+k) :
    Hit P x y (duration k (offset x y k)) := by
  let c:=offset x y k
  let d:=duration k c
  obtain ⟨r,g⟩:=(Classical.choose_spec (det_merger k c)).2
  obtain ⟨t,l,f⟩:=fit x d r
  refine ⟨t,l,fun n => ?_⟩
  obtain ⟨j,e⟩:=f n
  change (x.val (2^d*n+t):ℤ)=r+2^d*j at e
  have a : (y.val (2^d*n+t):ℤ)=3^k*(r+2^d*j)+c := by
    rw [←e]
    unfold Arm.val c offset
    rw [h,pow_add]
    push_cast
    ring
  have b : shortcutStep^[d] (y.val (2^d*n+t))=shortcutStep^[d] (x.val (2^d*n+t)) := by
    apply Int.ofNat_inj.mp
    rw [←T_iter_natCast,←T_iter_natCast,a,e]
    exact g j
  change P (x.val (2^d*n+t)) ↔ P (y.val (2^d*n+t))
  exact (times inv d _).trans (b ▸ (times inv d (y.val (2^d*n+t))).symm)

theorem uniform_duration (K B : ℕ) :
    ∃ L : ℕ, ∀ k : ℕ, k ≤ K → ∀ c : ℤ, |c| ≤ (B:ℤ) → duration k c ≤ L := by
  let types := (Finset.range (K+1)) ×ˢ (Finset.Icc (-(B:ℤ)) (B:ℤ))
  let f : ℕ × ℤ → ℕ := fun u => duration u.1 u.2
  refine ⟨types.sup f,fun k h c l => ?_⟩
  have m : (k,c) ∈ types := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_Icc.mpr (abs_le.mp l)⟩
  exact Finset.le_sup (f:=f) m

#print axioms fit
#print axioms serves
#print axioms uniform_duration
end
end CollatzConjecture.PowerHart
