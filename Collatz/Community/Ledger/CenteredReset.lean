import Collatz.Community.Ledger.RatioReset
import Collatz.Ledger.HLPhaseClock

namespace CollatzConjecture.RatioReset
open Erdos1135.Tao HLPhaseBudget
open HLRestartRaise (Good)

variable {a i x : ℕ} {b : ℤ} {n d : Seq}

/-- The meeting of the two selectors forces the first gap after the
initial ones to be exactly two, independently of the phase cost. -/
theorem good_min (r : Row a b n d) (q : HLRatio.Best a (b+i) (n i)) :
    Good (n i) := by
  by_contra fail
  rcases HLRestartRaise.split q.point.odd fail with ⟨g,o,eq⟩|⟨g,o,good,eq⟩
  · have m := (r.arrival i).binary r
    rw [eq,(HLRestartBridge.quad g).1] at m
    have := syracuseExponent_pos_of_odd o
    omega
  have price := q.point.score r.escape
  have v : Visit a (b+i) g (K (n i)/2) := by
    apply (good.visit o r.escape).mp
    rw [←eq,show 2*(K (n i)/2)=K (n i) by ring]
    exact ⟨q.point.phase,rfl⟩
  have dvd : 3 ∣ g := by
    by_contra hu
    have t := r.least i g ⟨o,hu,v.1⟩
    linarith only [price,v.2,t]
  have w := (Visit.quad r.escape o).mpr v
  have p : Point a (b+i) (4*g+1) := ⟨by rw [Nat.odd_iff]; omega,by omega,w.1⟩
  have h := q.least _ p
  unfold HLRatio.pos at h
  rw [div_le_div_iff₀ price (p.score r.escape),w.2] at h
  have ex : (n i : ℝ) = 2*(g:ℝ)+1 := by exact_mod_cast eq
  push_cast at h
  rw [ex] at h
  linarith only [price,h]

/-- Exact online test for equality of the two selectors in low cost phases. -/
theorem best_iff_good (r : Row a b n d) (small : ∀ k, cost n i k ≤ 7/4) :
    HLRatio.Best a (b+i) (n i) ↔ Good (n i) := by
  refine ⟨good_min r,fun g => ?_⟩
  rcases one_step r small with ok|⟨_,_,_,eq,q,_⟩
  · exact ok
  have h := good_min r q
  have e : syracuseExponent (n i) = 1 ∧ syracuse (n i) = 2*n (i+1)+1 := by
    refine two_pow_mul_odd_cancel (syracuse_odd _) (by rw [Nat.odd_iff]; omega) ?_
    rw [two_pow_syracuseExponent_mul_syracuse,pow_one]
    omega
  have t := (Good.of_one e.1).mp g
  rw [e.2] at t
  exact (HLPhaseFlux.not_double h (r.point _).odd t).elim

#print axioms good_min
#print axioms best_iff_good
end CollatzConjecture.RatioReset
namespace CollatzConjecture.RatioReset
open Erdos1135.Tao HLPhaseBudget
open HLRestartRaise (Good)

variable {a i : ℕ} {b : ℤ} {n d : Seq}

/-- A cap of 17/16 precludes the visitor 8y+3. It takes gaps
one and two to 9y+4, forcing a lower bound of D(y)+1/9. -/
private theorem tight (r : Row a b n d) (small : ∀ k, cost n i k ≤ 17/16) :
    d i=1 ∧ ¬ Visit a (b+i) (8*n i+3) (8*K (n i)) := by
  let T := TieCost.track r i
  let F : ℕ → ℝ := Nat.rec (17/16:ℝ) (fun j u => (3*u-1)/2^d (i+j))
  have eq (j : ℕ) : 3*F j=1+2^d (i+j)*F (j+1) := by
    change 3*F j=1+2^d (i+j)*((3*F j-1)/2^d (i+j))
    field_simp
    ring
  have bd (j k : ℕ) : cost n (i+j) k ≤ F j := by
    induction j generalizing k with
    | zero => exact small k
    | succ j ih =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^d (i+j) by positivity)
      have h : 3*cost n (i+j) (k+1) =
          1+2^d (i+j)*cost n (i+(j+1)) k := r.cost_step _ _
      linarith only [h,eq j,ih (k+1)]
  have fp (j : ℕ) : 0 < F j := by
    have c := r.cost_step (i+j) 0
    have z : cost n (i+j+1) 0=0 := by simp [cost]
    rw [z,mul_zero] at c
    linarith only [c,bd j 1]
  have f : F 0=17/16 := rfl
  constructor
  · have p := (T.budget fp eq).floor 1
    have u : 3*F 0=1+2^d i*F 1 := eq 0
    have h := r.three i
    have l := r.pos i
    rcases (show d i=1 ∨ d i=2 ∨ d i=3 by omega) with t|t|t
    · exact t
    · rw [t] at u
      linarith
    rw [t] at u
    linarith
  intro hit
  have w : Visit a (b+i+1) (12*n i+5) (12*K (n i)) :=
    (Visit.affine r.escape (x := 8*n i+3) (e := 1) (y := 12*n i+5)
      (w := 12*K (n i)) (v := 8*K (n i)) (by rw [Nat.odd_iff]; omega)
      (by decide) (by ring) (by ring)).mpr hit
  have u : Visit a (b+i+1+1) (9*n i+4) (9*K (n i)) :=
    (Visit.affine r.escape (x := 12*n i+5) (e := 2) (y := 9*n i+4)
      (w := 9*K (n i)) (v := 12*K (n i)) (by rw [Nat.odd_iff]; omega)
      (by decide) (by ring) (by ring)).mpr w
  have p := r.point i
  have o := Nat.odd_iff.mp p.odd
  have t : TieCost.present a b (i+2) (9*n i+4) :=
    ⟨by rw [Nat.odd_iff]; omega,by
      rw [show b+↑(i+2)=b+i+1+1 by omega]
      exact u.1⟩
  have low := T.least (i:=2) t (by omega)
  have a₀ : 1<K (n i)-(n i:ℝ) :=
    (defects T fp eq (i:=0) (x:=n i) ⟨p.odd,p.phase⟩).1
  have h := compare T fp eq (i:=2) (x:=n i) (h:=0) (m:=0) t low (-4)
    (by change (2:ℝ)^0*K (9*n i+4)=3^2*(2^0*K (n i)); rw [u.2]; ring)
    (by push_cast; ring_nf; exact le_rfl)
  change K (n i)-(n i:ℝ)+1-(2/3:ℝ)^2 + ((-4:ℤ):ℝ)/3^2 ≤ F 0 at h
  norm_num at h
  linarith only [h,f,a₀]

/-- At a common minimum a centered collision under the cap forces
the first phase digit to be one. -/
theorem first_one (r : Row a b n d) (small : ∀ k, cost n i k ≤ 7/4)
    (q : HLRatio.Best a (b+i) (n i))
    (hit : Visit a (b+i) (4*n i+3) (4*K (n i))) :
    d i=1 := by
  by_contra no
  have alt : d i=2 ∨ d i=3 := by
    have := r.pos i
    have := r.three i
    omega
  have c : ∀ k, cost n (i+1) k ≤ 17/16 := by
    intro k
    have h := r.cost_step i k
    rcases alt with two|three
    · rw [two] at h
      linarith only [h,small (k+1)]
    rw [three] at h
    linarith only [h,small (k+1)]
  have next : HLRatio.Best a ((b+i)+1) (n (i+1)) := by
    have h := cheap r (i:=i+1) (fun k => (c k).trans (by norm_num))
    simpa only [Nat.cast_add,Nat.cast_one,←add_assoc] using h
  have f : (2:ℝ)^d i*K (n (i+1))=3*2^0*K (n i) := by
    rw [r.step]
    field_simp
  obtain ⟨lo,hi⟩ := HLRatio.scaled q next r.escape f
  simp only [pow_zero,mul_one] at lo hi
  have t : 2^d i*n (i+1)=3*n i+1 := by omega
  have m := (r.arrival i).binary r
  have e := (two_pow_mul_odd_cancel (syracuse_odd (n i)) next.point.odd
    ((two_pow_syracuseExponent_mul_syracuse _).trans t.symm)).1
  have two : d i=2 := by omega
  rw [two] at t
  norm_num at t
  apply (tight r c).2
  rw [Nat.cast_add,Nat.cast_one,←add_assoc]
  refine (Visit.affine r.escape (x := 4*n i+3) (e := 1) (v := 4*K (n i))
    (y := 8*n (i+1)+3) (w := 8*K (n (i+1))) (by rw [Nat.odd_iff]; omega)
    (by decide) ?_ ?_).mpr hit
  · rw [pow_one]
    omega
  rw [r.step,two]
  ring

/-- The centered synchronized pair survives the correction to the ratio
minimum. In the delayed case the new minimum is 5 mod 9 and very cheap. -/
theorem center (r : Row a b n d) (small : ∀ k, cost n i k ≤ 7/4)
    (hit : Visit a (b+i) (4*n i+3) (4*K (n i))) :
    ∃ j, (j=i ∨ (j=i+1 ∧ d i=2 ∧ n j%9=5 ∧ ∀ k, cost n j k ≤ 17/16)) ∧
      HLRatio.Best a (b+j) (n j) ∧ Good (n j) ∧ d j=1 ∧
      Visit a (b+j) (4*n j+3) (4*K (n j)) := by
  rcases one_step r small with ok|⟨hbest,two,_,eq,q,rest⟩
  · exact ⟨i,Or.inl rfl,ok,good_min r ok,first_one r small ok hit,hit⟩
  have g := good_min r q
  have odd := (r.point (i+1)).odd
  have h : Good (4*n (i+1)+3) := by
    rw [show 4*n (i+1)+3=2*(2*n (i+1)+1)+1 by ring]
    exact HLRestartRaise.not_good (by rw [Nat.odd_iff]; omega)
      (HLPhaseFlux.not_double g odd)
  have dig := (tight r rest).1
  have trit : n (i+1)%9=5 := by
    have u := hbest.point.unit
    have v := (r.point i).unit
    omega
  refine ⟨i+1,Or.inr ⟨rfl,two,trit,rest⟩,q,g,dig,?_⟩
  apply (h.visit (by rw [Nat.odd_iff]; omega) r.escape).mp
  rw [Nat.cast_add,Nat.cast_one,←add_assoc]
  refine (Visit.affine r.escape (x := 4*n i+3) (e := 1) (v := 4*K (n i))
    (y := 2*(4*n (i+1)+3)+1) (w := 2*(4*K (n (i+1))))
    (by rw [Nat.odd_iff]; omega) (by decide) ?_ ?_).mpr hit
  · rw [pow_one]
    omega
  rw [r.step,two]
  ring

#print axioms first_one
#print axioms center
end CollatzConjecture.RatioReset
