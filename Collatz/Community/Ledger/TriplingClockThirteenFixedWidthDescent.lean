import Collatz.Community.Ledger.TriplingClockThirteenCrestFold
import Collatz.Community.Ledger.MinusSeventeenLadder
import Collatz.Community.Ledger.MinusSevenLadder

/-!
# Clock 13, row (0,3): a fixed-width descent at every residual height

Residual parents B(j) = 444678841622456290934438419 + 705841640443892003065823232 j
(`residualParent13`), X(j) = n(j) + 1 = 39571640080904618663477248 +
62812323716259432401731584 j (`crestResidualX13`), 729 B + 8165 = 8192 X, and the
comparison at B(j) is the label P (X − 1) ↔ P 1
(`triplingClockThirteenDepthZeroPhaseThreeSingleLabel`).

Write X = 2^h m with h = 2 + s + 11 q, 0 ≤ s < 11. Two gates of the original
induction, 3X − 2 and 6X − 5 (admitted mod 9, light for every compatible weight,
below B), carry X − 1 to 81 X/4 − 17. The period-11 orbit of −17 (seven odd
steps) carries this in 11 q + s steps to C − σ_s with C = 3^(4+7q+a_s) m. For one
residue of D = C/3^e modulo 2^k (k ≤ 12) the orbits of C − σ_s and D − d
(d = 7 or 5) coincide after k steps. The −7/−5 ladders rewind D − d to
8^i K − d, which is below B/38 and is paid by the factor-38 interval.

Each `row_*` theorem is one s: every j, q, m with h ≥ 54 and the stated residue
of 2187^q · 3^f · m. No new parent is charged and no amended rank is used. The
cofactors outside these residues stay open.
-/
namespace CollatzConjecture.TriplingClockThirteenFixedWidthDescent
open TriplingClockThirteenDepthZeroPhaseThreeResidual TriplingClockThirteenResidualCrestReturn
open Function
set_option maxHeartbeats 1000000

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

private theorem lab {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {x y : ℕ}
    (h : shortcutStep x = y) : P x ↔ P y := h ▸ hp x

/-- Two admitted comparisons, at 3X − 2 and 6X − 5 with X = 8y, carry X − 1 to 81X/4 − 17. -/
theorem gates_to_seventeen {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (y : ℕ)
    (hy : 1 ≤ y) (g1 : P (24*y-2) ↔ P (9*(24*y-2)-1)) (g2 : P (48*y-5) ↔ P (9*(48*y-5)-1)) :
    P (8*y-1) ↔ P (162*y-17) := by
  have a1 : shortcutStep (8*y-1) = 12*y-1 := by rw [step_eval, if_neg (by omega)]; omega
  have a2 : shortcutStep (24*y-2) = 12*y-1 := by rw [step_eval, if_pos (by omega)]; omega
  have b1 : shortcutStep (9*(24*y-2)-1) = 324*y-28 := by rw [step_eval, if_neg (by omega)]; omega
  have b2 : shortcutStep (324*y-28) = 162*y-14 := by rw [step_eval, if_pos (by omega)]; omega
  have b3 : shortcutStep (162*y-14) = 81*y-7 := by rw [step_eval, if_pos (by omega)]; omega
  have c1 : shortcutStep (48*y-5) = 72*y-7 := by rw [step_eval, if_neg (by omega)]; omega
  have c2 : shortcutStep (72*y-7) = 108*y-10 := by rw [step_eval, if_neg (by omega)]; omega
  have c3 : shortcutStep (108*y-10) = 54*y-5 := by rw [step_eval, if_pos (by omega)]; omega
  have c4 : shortcutStep (54*y-5) = 81*y-7 := by rw [step_eval, if_neg (by omega)]; omega
  have d1 : shortcutStep (9*(48*y-5)-1) = 216*y-23 := by rw [step_eval, if_pos (by omega)]; omega
  have d2 : shortcutStep (216*y-23) = 324*y-34 := by rw [step_eval, if_neg (by omega)]; omega
  have d3 : shortcutStep (324*y-34) = 162*y-17 := by rw [step_eval, if_pos (by omega)]; omega
  exact (lab hp a1).trans ((lab hp a2).symm.trans (g1.trans ((lab hp b1).trans ((lab hp b2).trans
    ((lab hp b3).trans ((lab hp c4).symm.trans ((lab hp c3).symm.trans ((lab hp c2).symm.trans
    ((lab hp c1).symm.trans (g2.trans ((lab hp d1).trans ((lab hp d2).trans (lab hp d3)))))))))))))

/-- Two affine classes with a common k-step image and matching slopes have equal labels. -/
theorem engine {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k M c3 x1 x2 : ℕ)
    (hM : M = 2^k) (hv : shortcutStep^[k] x1 = shortcutStep^[k] x2)
    (hs : shortcutSlope k x1 * c3 = shortcutSlope k x2) (w : ℕ) :
    P (x1 + M*(c3*w)) ↔ P (x2 + M*w) := by
  subst hM
  have l1 := MinusSeventeenLadder.label_iterate hp k (x1 + 2^k*(c3*w))
  have l2 := MinusSeventeenLadder.label_iterate hp k (x2 + 2^k*w)
  rw [shortcutIterate_add_pow] at l1 l2
  rw [hv, show shortcutSlope k x1 * (c3*w) = shortcutSlope k x2 * w by rw [← mul_assoc, hs]] at l1
  exact l1.trans l2.symm

private theorem five_turn (m : ℕ) (hm : 1 ≤ m) : shortcutStep^[3] (8*m-5) = 9*m-5 := by
  have s1 : shortcutStep (8*m-5) = 12*m-7 := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (12*m-7) = 18*m-10 := by rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (18*m-10) = 9*m-5 := by rw [step_eval, if_pos (by omega)]; omega
  simp only [iterate_succ, iterate_zero, comp_apply, id]
  rw [s1, s2, s3]

/-- The ladder on the −5 line: 8^j k − 5 ↦ 9^j k − 5 in 3j steps. -/
theorem five_ladder (j : ℕ) : ∀ k : ℕ, 1 ≤ k →
    shortcutStep^[3*j] (8^j*k-5) = 9^j*k-5 := by
  induction j with
  | zero => intro k _; simp
  | succ j ih =>
    intro k hk
    have pos : 1 ≤ 8^j*k := Nat.mul_pos (by positivity) hk
    rw [show 3*(j+1) = 3*j+3 by ring, iterate_add_apply,
      show 8^(j+1)*k = 8*(8^j*k) by ring, five_turn _ pos,
      show 9*(8^j*k) = 8^j*(9*k) by ring, ih (9*k) (by omega)]
    congr 1
    ring

/-- A −5 donor 9^i K − 5 whose rewind 8^i K − 5 is below B/38 is paid by the original interval. -/
theorem pay_five {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j i K : ℕ) (hi : 1 ≤ i) (hK : 1 ≤ K)
    (price : 27702*(8^i*K) ≤ 8192*crestResidualX13 j)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (9^i*K-5) ↔ P 1 := by
  have big : 8 ≤ 8^i*K := by
    calc 8 = 8^1*1 := by norm_num
      _ ≤ 8^i*K := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi) hK
  have lbl : P (8^i*K-5) ↔ P (9^i*K-5) := by
    rw [MinusSeventeenLadder.label_iterate hp (3*i) (8^i*K-5), five_ladder i K hK]
  have small : 38*(8^i*K-5) < residualParent13 j := by
    unfold residualParent13
    unfold crestResidualX13 at price
    omega
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n := 8^i*K-5) (by omega)
    (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact lbl.symm.trans paid

/-- The same payment on the −7 line. -/
theorem pay_seven {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j i K : ℕ) (hi : 1 ≤ i) (hK : 1 ≤ K)
    (price : 27702*(8^i*K) ≤ 8192*crestResidualX13 j)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (9^i*K-7) ↔ P 1 := by
  have big : 8 ≤ 8^i*K := by
    calc 8 = 8^1*1 := by norm_num
      _ ≤ 8^i*K := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hi) hK
  have lbl : P (8^i*K-7) ↔ P (9^i*K-7) := by
    rw [MinusSeventeenLadder.label_iterate hp (3*i) (8^i*K-7), MinusSevenLadder.ladder i K hK]
  have small : 38*(8^i*K-7) < residualParent13 j := by
    unfold residualParent13
    unfold crestResidualX13 at price
    omega
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n := 8^i*K-7) (by omega)
    (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact lbl.symm.trans paid

def Fits (a b i t : ℕ) : Prop := a*8^i ≤ b*2^t

private theorem fits_step {a b i t : ℕ} (h : Fits a b i t) : Fits (2*a) b (i+7) (t+22) := by
  unfold Fits at *
  calc 2*a*8^(i+7) = (a*8^i)*4194304 := by rw [pow_add]; ring
    _ ≤ (b*2^t)*4194304 := Nat.mul_le_mul_right _ h
    _ = b*2^(t+22) := by rw [pow_add]; ring

private theorem fits_grow {a b i t : ℕ} (h : Fits a b i t) (n : ℕ) :
    Fits (2^n*a) b (i+7*n) (t+22*n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have s := fits_step ih
    rw [show 2*(2^n*a) = 2^(n+1)*a by rw [pow_succ]; ring,
      show i+7*n+7 = i+7*(n+1) by ring, show t+22*n+22 = t+22*(n+1) by ring] at s
    exact s

/-- The two gates 3X − 2 and 6X − 5 are admitted, light and below the parent:
the original hypothesis below B(j) carries X − 1 to 81X/4 − 17. -/
theorem residual_to_seventeen {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (crestResidualX13 j-1) ↔ P (162*(4946455010113077332934656+7851540464532429050216448*j)-17) := by
  have hX : crestResidualX13 j = 8*(4946455010113077332934656+7851540464532429050216448*j) := by unfold crestResidualX13; omega
  have hBW : residualParent13 j ≤ W (residualParent13 j) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  have w1 : W (24*(4946455010113077332934656+7851540464532429050216448*j)-2) ≤ 24*(4946455010113077332934656+7851540464532429050216448*j)-2 := by
    apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have w2 : W (48*(4946455010113077332934656+7851540464532429050216448*j)-5) ≤ 48*(4946455010113077332934656+7851540464532429050216448*j)-5 := by
    apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have g1 := below (24*(4946455010113077332934656+7851540464532429050216448*j)-2) (by omega) (by omega)
    (lt_of_le_of_lt w1 (lt_of_lt_of_le (by unfold residualParent13; omega) hBW))
  have g2 := below (48*(4946455010113077332934656+7851540464532429050216448*j)-5) (by omega) (by omega)
    (lt_of_le_of_lt w2 (lt_of_lt_of_le (by unfold residualParent13; omega) hBW))
  rw [hX]
  exact gates_to_seventeen hp (4946455010113077332934656+7851540464532429050216448*j) (by omega) g1 g2

/-- The comparison at the residual parent follows from the label at X − 1. -/
theorem parent_of_label {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (residualParent13 j))
    (h : P (crestResidualX13 j-1) ↔ P 1) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have e : residualParent13 j = 96787+147456*crestResidualIndex13 j := by
    unfold residualParent13 crestResidualIndex13; omega
  have single := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw (crestResidualIndex13 j)
    (by rwa [← e])
  rw [← e] at single
  apply single.mpr
  rw [show 27*(319+486*crestResidualIndex13 j) = crestResidualX13 j-1 by
    unfold crestResidualIndex13 crestResidualX13; omega]
  exact h

/-- With X = 4 S 2048^q m the label at X − 1 is the label at S 3^(7q+4) m − 17. -/
theorem climb {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m S : ℕ) (hm : 1 ≤ m) (hS : 1 ≤ S)
    (phys : crestResidualX13 j = (4*S)*(2048^q*m))
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (crestResidualX13 j-1) ↔ P (S*(2187^q*(81*m))-17) := by
  refine (residual_to_seventeen hp hw j below).trans ?_
  have hX : crestResidualX13 j = 8*(4946455010113077332934656+7851540464532429050216448*j) := by unfold crestResidualX13; omega
  have h81 : 2048^q*(S*(81*m)) = 81*(S*(2048^q*m)) := by ring
  have h4 : (4*S)*(2048^q*m) = 4*(S*(2048^q*m)) := by ring
  have h162 : 162*(4946455010113077332934656+7851540464532429050216448*j) = 2048^q*(S*(81*m)) := by omega
  rw [h162]
  have hSm : 1 ≤ S*(81*m) := Nat.mul_pos hS (by omega)
  refine (MinusSeventeenLadder.label hp q (S*(81*m)) hSm).trans ?_
  rw [show 2187^q*(S*(81*m)) = S*(2187^q*(81*m)) by ring]

theorem pos_of_physical (j t m : ℕ) (h : crestResidualX13 j = t*m) : 1 ≤ m := by
  by_contra! z
  rw [show m = 0 by omega, mul_zero] at h
  unfold crestResidualX13 at h
  omega

theorem big_K (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) : 200 ≤ 2187^q*(81*m) := by
  calc 200 ≤ 2187^1*81 := by norm_num
    _ ≤ 2187^q*(81*m) := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hq) (by omega)

/-- The payment bound from one base inequality, doubled at every two periods. -/
theorem price_of_fits (j p m a0 g cp cc p0 : ℕ) (base : Fits a0 8192 g cp)
    (hc : 27702*cc ≤ 2^p0*a0) (hp0 : p0 ≤ p)
    (physical : crestResidualX13 j = 2^(cp+22*p)*m) :
    27702*(8^(g+7*p)*(cc*m)) ≤ 8192*crestResidualX13 j := by
  have grown := fits_grow base p
  unfold Fits at grown
  have coef : 27702*cc ≤ 2^p*a0 :=
    hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hp0))
  rw [physical]
  calc 27702*(8^(g+7*p)*(cc*m)) = ((27702*cc)*8^(g+7*p))*m := by ring
    _ ≤ ((2^p*a0)*8^(g+7*p))*m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coef)
    _ ≤ (8192*2^(cp+22*p))*m := Nat.mul_le_mul_right _ grown
    _ = 8192*(2^(cp+22*p)*m) := by ring

theorem pow_even (p g F cc m : ℕ) (h : F = 9^g*cc) :
    2187^(2*p)*(F*m) = 9^(g+7*p)*(cc*m) := by
  subst h
  rw [pow_add, pow_mul, pow_mul, show (2187:ℕ)^2 = 4782969 by norm_num,
    show (9:ℕ)^7 = 4782969 by norm_num]
  ring

theorem pow_odd (p g F cc m : ℕ) (h : 2187*F = 9^g*cc) :
    2187^(2*p+1)*(F*m) = 9^(g+7*p)*(cc*m) := by
  have a : 2187^(2*p+1)*(F*m) = 4782969^p*((2187*F)*m) := by
    rw [pow_add, pow_mul, show (2187:ℕ)^2 = 4782969 by norm_num]
    ring
  rw [a, h, pow_add, pow_mul, show (9:ℕ)^7 = 4782969 by norm_num]
  ring

private theorem tail_one {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (2*K-17) ↔ P (3*K-25) := by
  have t1 : shortcutStep (2*K-17) = 3*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1)

private theorem tail_two {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (4*K-17) ↔ P (9*K-37) := by
  have t1 : shortcutStep (4*K-17) = 6*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (6*K-25) = 9*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2))

private theorem tail_three {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (8*K-17) ↔ P (27*K-55) := by
  have t1 : shortcutStep (8*K-17) = 12*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (12*K-25) = 18*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (18*K-37) = 27*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3)))

private theorem tail_four {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (16*K-17) ↔ P (81*K-82) := by
  have t1 : shortcutStep (16*K-17) = 24*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (24*K-25) = 36*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (36*K-37) = 54*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (54*K-55) = 81*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4))))

private theorem tail_five {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (32*K-17) ↔ P (81*K-41) := by
  have t1 : shortcutStep (32*K-17) = 48*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (48*K-25) = 72*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (72*K-37) = 108*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (108*K-55) = 162*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (162*K-82) = 81*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5)))))

private theorem tail_six {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (64*K-17) ↔ P (243*K-61) := by
  have t1 : shortcutStep (64*K-17) = 96*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (96*K-25) = 144*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (144*K-37) = 216*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (216*K-55) = 324*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (324*K-82) = 162*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  have t6 : shortcutStep (162*K-41) = 243*K-61 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5).trans ((lab hp t6))))))

private theorem tail_seven {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (128*K-17) ↔ P (729*K-91) := by
  have t1 : shortcutStep (128*K-17) = 192*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (192*K-25) = 288*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (288*K-37) = 432*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (432*K-55) = 648*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (648*K-82) = 324*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  have t6 : shortcutStep (324*K-41) = 486*K-61 := by rw [step_eval, if_neg (by omega)]; omega
  have t7 : shortcutStep (486*K-61) = 729*K-91 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5).trans ((lab hp t6).trans ((lab hp t7)))))))

private theorem tail_eight {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (256*K-17) ↔ P (2187*K-136) := by
  have t1 : shortcutStep (256*K-17) = 384*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (384*K-25) = 576*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (576*K-37) = 864*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (864*K-55) = 1296*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (1296*K-82) = 648*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  have t6 : shortcutStep (648*K-41) = 972*K-61 := by rw [step_eval, if_neg (by omega)]; omega
  have t7 : shortcutStep (972*K-61) = 1458*K-91 := by rw [step_eval, if_neg (by omega)]; omega
  have t8 : shortcutStep (1458*K-91) = 2187*K-136 := by rw [step_eval, if_neg (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5).trans ((lab hp t6).trans ((lab hp t7).trans ((lab hp t8))))))))

private theorem tail_nine {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (512*K-17) ↔ P (2187*K-68) := by
  have t1 : shortcutStep (512*K-17) = 768*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (768*K-25) = 1152*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (1152*K-37) = 1728*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (1728*K-55) = 2592*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (2592*K-82) = 1296*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  have t6 : shortcutStep (1296*K-41) = 1944*K-61 := by rw [step_eval, if_neg (by omega)]; omega
  have t7 : shortcutStep (1944*K-61) = 2916*K-91 := by rw [step_eval, if_neg (by omega)]; omega
  have t8 : shortcutStep (2916*K-91) = 4374*K-136 := by rw [step_eval, if_neg (by omega)]; omega
  have t9 : shortcutStep (4374*K-136) = 2187*K-68 := by rw [step_eval, if_pos (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5).trans ((lab hp t6).trans ((lab hp t7).trans ((lab hp t8).trans ((lab hp t9)))))))))

private theorem tail_ten {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (K : ℕ)
    (hK : 200 ≤ K) : P (1024*K-17) ↔ P (2187*K-34) := by
  have t1 : shortcutStep (1024*K-17) = 1536*K-25 := by rw [step_eval, if_neg (by omega)]; omega
  have t2 : shortcutStep (1536*K-25) = 2304*K-37 := by rw [step_eval, if_neg (by omega)]; omega
  have t3 : shortcutStep (2304*K-37) = 3456*K-55 := by rw [step_eval, if_neg (by omega)]; omega
  have t4 : shortcutStep (3456*K-55) = 5184*K-82 := by rw [step_eval, if_neg (by omega)]; omega
  have t5 : shortcutStep (5184*K-82) = 2592*K-41 := by rw [step_eval, if_pos (by omega)]; omega
  have t6 : shortcutStep (2592*K-41) = 3888*K-61 := by rw [step_eval, if_neg (by omega)]; omega
  have t7 : shortcutStep (3888*K-61) = 5832*K-91 := by rw [step_eval, if_neg (by omega)]; omega
  have t8 : shortcutStep (5832*K-91) = 8748*K-136 := by rw [step_eval, if_neg (by omega)]; omega
  have t9 : shortcutStep (8748*K-136) = 4374*K-68 := by rw [step_eval, if_pos (by omega)]; omega
  have t10 : shortcutStep (4374*K-68) = 2187*K-34 := by rw [step_eval, if_pos (by omega)]; omega
  exact (lab hp t1).trans ((lab hp t2).trans ((lab hp t3).trans ((lab hp t4).trans ((lab hp t5).trans ((lab hp t6).trans ((lab hp t7).trans ((lab hp t8).trans ((lab hp t9).trans ((lab hp t10))))))))))

/-- Heights h = 2 + 11 q ≥ 54: residue 245 of 3^(7q+1) m modulo 2^11 (C ≡ 471), donor centre −7. -/
theorem row_zero {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 2+11*q)
    (physical : crestResidualX13 j = 2^(2+11*q)*m)
    (res : (2187^q*(3*m)) % 2048 = 245)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(2+11*q) = (4*1)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 1 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  rw [one_mul]
  have hC : 2187^q*(81*m) = 27*(2187^q*(3*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(3*m) = 245+2048*w := ⟨2187^q*(3*m)/2048, by omega⟩
  have eng := engine hp 11 2048 27 6598 238 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 6598+2048*(27*w) = 2187^q*(81*m)-17 by omega,
    show 238+2048*w = 2187^q*(3*m)-7 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 20777 0 2 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 2+11*(2*p) = 2+22*p by ring])
    rw [pow_even p 0 3 3 m (by norm_num)]
    exact pay_seven hp hw j (0+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 13851 4 13 1 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 2+11*(2*p+1) = 13+22*p by ring])
    rw [pow_odd p 4 3 1 m (by norm_num)]
    exact pay_seven hp hw j (4+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 3 + 11 q ≥ 54: residue 397 of 3^(7q+2) m modulo 2^9 (C ≡ 479), donor centre −7. -/
theorem row_one {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 3+11*q)
    (physical : crestResidualX13 j = 2^(3+11*q)*m)
    (res : (2187^q*(9*m)) % 512 = 397)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(3+11*q) = (4*2)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 2 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_one hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 3*(2187^q*(81*m)) = 27*(2187^q*(9*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(9*m) = 397+512*w := ⟨2187^q*(9*m)/512, by omega⟩
  have eng := engine hp 9 512 27 10694 390 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 10694+512*(27*w) = 3*(2187^q*(81*m))-25 by omega,
    show 390+512*w = 2187^q*(9*m)-7 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 6926 1 3 1 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 3+11*(2*p) = 3+22*p by ring])
    rw [pow_even p 1 9 1 m (by norm_num)]
    exact pay_seven hp hw j (1+7*p) (1*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 20777 4 14 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 3+11*(2*p+1) = 14+22*p by ring])
    rw [pow_odd p 4 9 3 m (by norm_num)]
    exact pay_seven hp hw j (4+7*p) (3*m) (by omega) (by omega) price below

/-- Heights h = 4 + 11 q ≥ 54: residue 93 of 3^(7q+3) m modulo 2^11 (C ≡ 463), donor centre −7. -/
theorem row_two {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 4+11*q)
    (physical : crestResidualX13 j = 2^(4+11*q)*m)
    (res : (2187^q*(27*m)) % 2048 = 93)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(4+11*q) = (4*4)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 4 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_two hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 9*(2187^q*(81*m)) = 27*(2187^q*(27*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(27*m) = 93+2048*w := ⟨2187^q*(27*m)/2048, by omega⟩
  have eng := engine hp 11 2048 27 2474 86 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 2474+2048*(27*w) = 9*(2187^q*(81*m))-37 by omega,
    show 86+2048*w = 2187^q*(27*m)-7 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 10389 1 4 3 3 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 4+11*(2*p) = 4+22*p by ring])
    rw [pow_even p 1 27 3 m (by norm_num)]
    exact pay_seven hp hw j (1+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 6926 5 15 1 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 4+11*(2*p+1) = 15+22*p by ring])
    rw [pow_odd p 5 27 1 m (by norm_num)]
    exact pay_seven hp hw j (5+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 5 + 11 q ≥ 54: residue 7 of 3^(7q+3) m modulo 2^8 (C ≡ 55), donor centre −5. -/
theorem row_three {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 5+11*q)
    (physical : crestResidualX13 j = 2^(5+11*q)*m)
    (res : (2187^q*(27*m)) % 256 = 7)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(5+11*q) = (4*8)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 8 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_three hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 27*(2187^q*(81*m)) = 81*(2187^q*(27*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(27*m) = 7+256*w := ⟨2187^q*(27*m)/256, by omega⟩
  have eng := engine hp 8 256 81 512 2 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 512+256*(81*w) = 27*(2187^q*(81*m))-55 by omega,
    show 2+256*w = 2187^q*(27*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 20777 1 5 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 5+11*(2*p) = 5+22*p by ring])
    rw [pow_even p 1 27 3 m (by norm_num)]
    exact pay_five hp hw j (1+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 13851 5 16 1 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 5+11*(2*p+1) = 16+22*p by ring])
    rw [pow_odd p 5 27 1 m (by norm_num)]
    exact pay_five hp hw j (5+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 6 + 11 q ≥ 54: residue 119 of 3^(7q+4) m modulo 2^9 (C ≡ 423), donor centre −5. -/
theorem row_four {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 6+11*q)
    (physical : crestResidualX13 j = 2^(6+11*q)*m)
    (res : (2187^q*(81*m)) % 512 = 119)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(6+11*q) = (4*16)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 16 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_four hp _ (big_K q m (by omega) hm)).trans ?_
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(81*m) = 119+512*w := ⟨2187^q*(81*m)/512, by omega⟩
  have eng := engine hp 9 512 81 9557 114 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 9557+512*(81*w) = 81*(2187^q*(81*m))-82 by omega,
    show 114+512*w = 2187^q*(81*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 6926 2 6 1 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 6+11*(2*p) = 6+22*p by ring])
    rw [pow_even p 2 81 1 m (by norm_num)]
    exact pay_five hp hw j (2+7*p) (1*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 20777 5 17 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 6+11*(2*p+1) = 17+22*p by ring])
    rw [pow_odd p 5 81 3 m (by norm_num)]
    exact pay_five hp hw j (5+7*p) (3*m) (by omega) (by omega) price below

/-- Heights h = 7 + 11 q ≥ 54: residue 71 of 3^(7q+5) m modulo 2^7 (C ≡ 125), donor centre −5. -/
theorem row_five {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 7+11*q)
    (physical : crestResidualX13 j = 2^(7+11*q)*m)
    (res : (2187^q*(243*m)) % 128 = 71)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(7+11*q) = (4*32)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 32 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_five hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 81*(2187^q*(81*m)) = 27*(2187^q*(243*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(243*m) = 71+128*w := ⟨2187^q*(243*m)/128, by omega⟩
  have eng := engine hp 7 128 27 1876 66 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 1876+128*(27*w) = 81*(2187^q*(81*m))-41 by omega,
    show 66+128*w = 2187^q*(243*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 10389 2 7 3 3 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 7+11*(2*p) = 7+22*p by ring])
    rw [pow_even p 2 243 3 m (by norm_num)]
    exact pay_five hp hw j (2+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 6926 6 18 1 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 7+11*(2*p+1) = 18+22*p by ring])
    rw [pow_odd p 6 243 1 m (by norm_num)]
    exact pay_five hp hw j (6+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 8 + 11 q ≥ 54: residue 711 of 3^(7q+4) m modulo 2^10 (C ≡ 741), donor centre −5. -/
theorem row_six {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 8+11*q)
    (physical : crestResidualX13 j = 2^(8+11*q)*m)
    (res : (2187^q*(81*m)) % 1024 = 711)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(8+11*q) = (4*64)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 64 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_six hp _ (big_K q m (by omega) hm)).trans ?_
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(81*m) = 711+1024*w := ⟨2187^q*(81*m)/1024, by omega⟩
  have eng := engine hp 10 1024 243 172712 706 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 172712+1024*(243*w) = 243*(2187^q*(81*m))-61 by omega,
    show 706+1024*w = 2187^q*(81*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 27702 2 8 1 0 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 8+11*(2*p) = 8+22*p by ring])
    rw [pow_even p 2 81 1 m (by norm_num)]
    exact pay_five hp hw j (2+7*p) (1*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 83106 5 19 3 0 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 8+11*(2*p+1) = 19+22*p by ring])
    rw [pow_odd p 5 81 3 m (by norm_num)]
    exact pay_five hp hw j (5+7*p) (3*m) (by omega) (by omega) price below

/-- Heights h = 9 + 11 q ≥ 54: residue 455 of 3^(7q+5) m modulo 2^10 (C ≡ 997), donor centre −5. -/
theorem row_seven {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 9+11*q)
    (physical : crestResidualX13 j = 2^(9+11*q)*m)
    (res : (2187^q*(243*m)) % 1024 = 455)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(9+11*q) = (4*128)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 128 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_seven hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 729*(2187^q*(81*m)) = 243*(2187^q*(243*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(243*m) = 455+1024*w := ⟨2187^q*(243*m)/1024, by omega⟩
  have eng := engine hp 10 1024 243 110474 450 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 110474+1024*(243*w) = 729*(2187^q*(81*m))-91 by omega,
    show 450+1024*w = 2187^q*(243*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 41553 2 9 3 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 9+11*(2*p) = 9+22*p by ring])
    rw [pow_even p 2 243 3 m (by norm_num)]
    exact pay_five hp hw j (2+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 27702 6 20 1 0 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 9+11*(2*p+1) = 20+22*p by ring])
    rw [pow_odd p 6 243 1 m (by norm_num)]
    exact pay_five hp hw j (6+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 10 + 11 q ≥ 54: residue 2263 of 3^(7q+6) m modulo 2^12 (C ≡ 1045), donor centre −5. -/
theorem row_eight {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 10+11*q)
    (physical : crestResidualX13 j = 2^(10+11*q)*m)
    (res : (2187^q*(729*m)) % 4096 = 2263)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(10+11*q) = (4*256)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 256 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_eight hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 2187*(2187^q*(81*m)) = 243*(2187^q*(729*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(729*m) = 2263+4096*w := ⟨2187^q*(729*m)/4096, by omega⟩
  have eng := engine hp 12 4096 243 549773 2258 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 549773+4096*(243*w) = 2187*(2187^q*(81*m))-136 by omega,
    show 2258+4096*w = 2187^q*(729*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 13851 3 10 1 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 10+11*(2*p) = 10+22*p by ring])
    rw [pow_even p 3 729 1 m (by norm_num)]
    exact pay_five hp hw j (3+7*p) (1*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 41553 6 21 3 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 10+11*(2*p+1) = 21+22*p by ring])
    rw [pow_odd p 6 729 3 m (by norm_num)]
    exact pay_five hp hw j (6+7*p) (3*m) (by omega) (by omega) price below

/-- Heights h = 11 + 11 q ≥ 54: residue 1015 of 3^(7q+7) m modulo 2^10 (C ≡ 295), donor centre −5. -/
theorem row_nine {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 11+11*q)
    (physical : crestResidualX13 j = 2^(11+11*q)*m)
    (res : (2187^q*(2187*m)) % 1024 = 1015)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(11+11*q) = (4*512)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 512 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_nine hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 2187*(2187^q*(81*m)) = 81*(2187^q*(2187*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(2187*m) = 1015+1024*w := ⟨2187^q*(2187*m)/1024, by omega⟩
  have eng := engine hp 10 1024 81 82147 1010 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 82147+1024*(81*w) = 2187*(2187^q*(81*m))-68 by omega,
    show 1010+1024*w = 2187^q*(2187*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 20777 3 11 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 11+11*(2*p) = 11+22*p by ring])
    rw [pow_even p 3 2187 3 m (by norm_num)]
    exact pay_five hp hw j (3+7*p) (3*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 13851 7 22 1 1 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 11+11*(2*p+1) = 22+22*p by ring])
    rw [pow_odd p 7 2187 1 m (by norm_num)]
    exact pay_five hp hw j (7+7*p) (1*m) (by omega) (by omega) price below

/-- Heights h = 12 + 11 q ≥ 54: residue 535 of 3^(7q+8) m modulo 2^10 (C ≡ 109), donor centre −5. -/
theorem row_ten {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (j q m : ℕ) (hh : 54 ≤ 12+11*q)
    (physical : crestResidualX13 j = 2^(12+11*q)*m)
    (res : (2187^q*(6561*m)) % 1024 = 535)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have hm : 1 ≤ m := pos_of_physical j _ m physical
  have hpow : (2:ℕ)^(12+11*q) = (4*1024)*2048^q := by rw [pow_add, pow_mul]; norm_num
  apply parent_of_label hp hw j below
  refine (climb hp hw j q m 1024 hm (by norm_num) (by rw [physical, hpow]; ring) below).trans ?_
  refine (tail_ten hp _ (big_K q m (by omega) hm)).trans ?_
  have hC : 2187*(2187^q*(81*m)) = 27*(2187^q*(6561*m)) := by ring
  obtain ⟨w, hw'⟩ : ∃ w, 2187^q*(6561*m) = 535+1024*w := ⟨2187^q*(6561*m)/1024, by omega⟩
  have eng := engine hp 10 1024 27 14411 530 (by norm_num) (by decide +kernel) (by decide +kernel) w
  rw [show 14411+1024*(27*w) = 2187*(2187^q*(81*m))-34 by omega,
    show 530+1024*w = 2187^q*(6561*m)-5 by omega] at eng
  refine eng.trans ?_
  rcases Nat.even_or_odd' q with ⟨p, rfl | rfl⟩
  · have price := price_of_fits j p m 6926 4 12 1 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 12+11*(2*p) = 12+22*p by ring])
    rw [pow_even p 4 6561 1 m (by norm_num)]
    exact pay_five hp hw j (4+7*p) (1*m) (by omega) (by omega) price below
  · have price := price_of_fits j p m 20777 7 23 3 2 (by unfold Fits; decide) (by norm_num)
      (by omega) (by rw [physical, show 12+11*(2*p+1) = 23+22*p by ring])
    rw [pow_odd p 7 6561 3 m (by norm_num)]
    exact pay_five hp hw j (7+7*p) (3*m) (by omega) (by omega) price below

#print axioms gates_to_seventeen
#print axioms engine
#print axioms pay_five
#print axioms pay_seven
#print axioms residual_to_seventeen
#print axioms climb
#print axioms row_zero
#print axioms row_one
#print axioms row_two
#print axioms row_three
#print axioms row_four
#print axioms row_five
#print axioms row_six
#print axioms row_seven
#print axioms row_eight
#print axioms row_nine
#print axioms row_ten
end CollatzConjecture.TriplingClockThirteenFixedWidthDescent
