import Collatz.Community.Ledger.PhaseSixAdaptiveCertificate
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.PhaseSixRatio

private theorem lifted_power (d : ℕ) :
    ∃ t : ℕ, (3:ℕ)^(8*2^d) = 1+2^(d+5)*t := by
  induction d with
  | zero => exact ⟨205, by decide⟩
  | succ d ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t+2^(d+4)*t*t,?_⟩
    have split : (2:ℕ)^(d+5) = 2^d*32 := by rw [pow_add]; rfl
    have next : (2:ℕ)^((d+1)+5) = 2^d*64 := by
      rw [show (d+1)+5=d+6 by omega, pow_add]; rfl
    have tail : (2:ℕ)^(d+4) = 2^d*16 := by rw [pow_add]; rfl
    calc
      _ = ((3:ℕ)^(8*2^d))^2 := by
        rw [pow_succ (2:ℕ) d, ←Nat.mul_assoc, pow_mul]
      _ = (1+2^(d+5)*t)^2 := by rw [h]
      _ = _ := by rw [split,next,tail]; ring

theorem period (d : ℕ) : Nat.ModEq (2^(d+5)) ((3:ℕ)^(8*2^d)) 1 := by
  obtain ⟨t,h⟩ := lifted_power d
  rw [h]
  simpa only [Nat.add_comm (2^(d+5)*t) 1] using
    (Nat.ModEq.modulus_mul_add (m:=(2:ℕ)^(d+5)) (a:=t) (b:=1))

theorem low_bits (d shift j : ℕ) :
    Nat.ModEq (2^(d+5)) ((3:ℕ)^(shift+8*j)) (3^(shift+8*(j%2^d))) := by
  have split : shift+8*j = (shift+8*(j%2^d))+(8*2^d)*(j/2^d) := calc
    _ = shift+8*(j%2^d+2^d*(j/2^d)) :=
      congrArg (fun i : ℕ => shift+8*i) (Nat.mod_add_div _ _).symm
    _ = _ := by ring
  calc
    _ = (3:ℕ)^(shift+8*(j%2^d))*((3:ℕ)^(8*2^d))^(j/2^d) := by rw [split,pow_add,pow_mul]
    _ ≡ (3:ℕ)^(shift+8*(j%2^d))*1^(j/2^d) [MOD 2^(d+5)] :=
      (period d).pow _ |>.mul_left _
    _ = _ := by simp

#print axioms period
#print axioms low_bits

end CollatzConjecture.PhaseSixRatio

namespace CollatzConjecture.PhaseSixAdaptiveCertificate

private theorem verifyLeaf_congr {r width a b k w : ℕ} (same : Nat.ModEq (2^width) a b) :
    verifyLeaf r width a k w = verifyLeaf r width b k w := by
  have congruent : (3*w*a) % 2^width = (3*w*b) % 2^width := same.mul_left (3*w)
  unfold verifyLeaf
  rw [congruent]

private theorem leaf_width {r width ratio k w : ℕ} (hit : verifyLeaf r width ratio k w = true) :
    width ≤ 17 := by
  simp only [verifyLeaf, Bool.and_eq_true, decide_eq_true_eq] at hit
  omega

/-- Select the leaf for any remaining binary address. The two affine
tests at that leaf use the ratio for the full address. -/
theorem extract (tree : PrefixTree) (r d ratio stride j : ℕ)
    (hstride : Nat.ModEq (2^17) stride (3^(8*2^d)))
    (hit : verify r (d+5) ratio stride tree = true) :
    ∃ width k w : ℕ, d+5 ≤ width ∧ width ≤ 17 ∧
      verifyLeaf r width (ratio*stride^j) k w = true := by
  induction tree generalizing d ratio stride j with
  | leaf k w =>
    have ok : verifyLeaf r (d+5) ratio k w = true := hit
    have upper := leaf_width ok
    have down : Nat.ModEq (2^(d+5)) stride (3^(8*2^d)) :=
      hstride.of_dvd (Nat.pow_dvd_pow 2 upper)
    have p := (down.trans (PhaseSixRatio.period d)).pow j
    have same : Nat.ModEq (2^(d+5)) (ratio*stride^j) ratio := by
      simpa using p.mul_left ratio
    exact ⟨d+5,k,w,le_rfl,upper,(verifyLeaf_congr same).trans ok⟩
  | split low high il ih =>
    let next := (stride*stride)%2^17
    have nextMod : Nat.ModEq (2^17) next (stride*stride) := Nat.mod_modEq _ _
    have nextStride : Nat.ModEq (2^17) next (3^(8*2^(d+1))) := calc
      next ≡ stride*stride [MOD 2^17] := nextMod
      _ ≡ 3^(8*2^d)*3^(8*2^d) [MOD 2^17] := hstride.mul hstride
      _ = (3^(8*2^d))^2 := (pow_two _).symm
      _ = (3:ℕ)^((8*2^d)*2) := (pow_mul _ _ _).symm
      _ = _ := by rw [pow_succ (2:ℕ) d, Nat.mul_assoc]
    have choices : verify r ((d+1)+5) ratio next low = true ∧
        verify r ((d+1)+5) ((ratio*stride)%2^17) next high = true := by
      have h : (verify r ((d+5)+1) ratio next low &&
          verify r ((d+5)+1) ((ratio*stride)%2^17) next high)=true := hit
      simp only [Bool.and_eq_true] at h
      simpa only [show (d+5)+1=(d+1)+5 by omega] using h
    let q := j/2
    by_cases even : j%2=0
    · obtain ⟨width,k,w,lower,upper,ok⟩ := il (d+1) ratio next q nextStride choices.1
      have same : Nat.ModEq (2^17) (ratio*next^q) (ratio*stride^j) := calc
        _ ≡ ratio*(stride*stride)^q [MOD 2^17] := (nextMod.pow q).mul_left ratio
        _ = _ := by rw [←pow_two, ←pow_mul, show 2*q=j by dsimp [q]; omega]
      have down := same.of_dvd (Nat.pow_dvd_pow 2 upper)
      exact ⟨width,k,w,by omega,upper,(verifyLeaf_congr down).symm.trans ok⟩
    · let shifted := (ratio*stride)%2^17
      obtain ⟨width,k,w,lower,upper,ok⟩ := ih (d+1) shifted next q nextStride choices.2
      have same : Nat.ModEq (2^17) (shifted*next^q) (ratio*stride^j) := calc
        _ ≡ (ratio*stride)*(stride*stride)^q [MOD 2^17] :=
          (Nat.mod_modEq (ratio*stride) (2^17)).mul (nextMod.pow q)
        _ = _ := by
          rw [←pow_two, ←pow_mul, show j=1+2*q by dsimp [q]; omega, pow_add, pow_one]
          ring
      have down := same.of_dvd (Nat.pow_dvd_pow 2 upper)
      exact ⟨width,k,w,by omega,upper,(verifyLeaf_congr down).symm.trans ok⟩

theorem every_address (r j : ℕ) (hr : r < 11) :
    ∃ width k w : ℕ, 5 ≤ width ∧ width ≤ 17 ∧
      verifyLeaf r width (3^((6+3*r)%8+8*j)) k w = true := by
  obtain ⟨width,k,w,lower,upper,ok⟩ :=
    extract (tree r) r 0 (3^((6+3*r)%8)) 6561 j (by decide) (every_row r hr)
  have ratio : (3:ℕ)^((6+3*r)%8)*6561^j = 3^((6+3*r)%8+8*j) := by
    rw [pow_add,pow_mul]
    rfl
  rw [ratio] at ok
  exact ⟨width,k,w,lower,upper,ok⟩

#print axioms extract
#print axioms every_address

end CollatzConjecture.PhaseSixAdaptiveCertificate

namespace CollatzConjecture.PhaseSixDirectReplay

private theorem step_even_shift (x z : ℕ) : step (x+2*z)=step x+oddFactor x*z := by
  simpa [run, replay] using replay_lift 1 x 1 z

theorem replay_add (a b x c : ℕ) :
    replay (a+b) x c = replay b (replay a x c).1 (replay a x c).2 := by
  induction a generalizing x c with
  | zero => simp [replay]
  | succ a ih => simpa only [Nat.succ_add, replay] using ih (step x) (oddFactor x*c)

private theorem oddFactor_add_twice (x z : ℕ) : oddFactor (x+2*z)=oddFactor x := by
  have parity : (x+2*z)%2=x%2 := by omega
  unfold oddFactor
  rw [parity]

/-- Lifting a fixed word preserves both the endpoint formula and its
normalized slope. -/
theorem replay_lift_pair (k x c t : ℕ) :
    replay k (x+2^k*(c*t)) c =
      ((replay k x c).1+(replay k x c).2*t,(replay k x c).2) := by
  induction k generalizing x c with
  | zero => simp [replay]
  | succ k ih =>
    rw [show x+2^(k+1)*(c*t)=x+2*(2^k*(c*t)) by ring]
    simp only [replay, step_even_shift, oddFactor_add_twice]
    rw [show oddFactor x*(2^k*(c*t))=2^k*((oddFactor x*c)*t) by ring]
    exact ih _ _

theorem contact_persists {k j x y c d : ℕ}
    (matchPair : replay k x c = replay j y d) (extra : ℕ) :
    replay (k+extra) x c = replay (j+extra) y d := by
  rw [replay_add,replay_add,matchPair]

#print axioms replay_lift_pair
#print axioms contact_persists

end CollatzConjecture.PhaseSixDirectReplay
