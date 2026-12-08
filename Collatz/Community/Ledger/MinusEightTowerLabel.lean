import Collatz.Community.Ledger.TriplingTiedUniformInterval
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! # Minus-eight class of tied widths 5 and 7: the gate at the first `-17` point and the `-1` tower

Width 5: `C = 27·2^H w - 8`, parent `B = 3·2^(H+5) w - 29`, label `9C - 1`. With
`X = 2^(H-10) w`, `Y = 2^(H-22) w`:
* `T^10 (9C-1) = G = 3^10 X - 17` (`G ≡ 1 mod 9`);
* `T^12 (9G-1) = 3^15 Y - 1`, which climbs the `-1` tower to `3^(H-7) w - 1`, the top of the
  tower from `2^(H-7) w - 1`;
* `38 (2^(H-7) w - 1) < B ≤ W B`, so `TriplingInitialInterval38.initial_interval` pays it.
So once the gate `W G < W B` holds, `P (9C-1) ↔ P 1` (`minusEightLabel_five_of_gate`, every
`H ≥ 40`). Width 7 is the same with `3^9`, `3^14` and bottom `2^(H-8) w - 1`
(`minusEightLabel_seven_of_gate`). The gate itself is discharged for `40 ≤ H ≤ 49` in
`MinusEightTowerLight`. -/

namespace CollatzConjecture.MinusEightTowerLabel
open Function
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

private theorem eval (n y m q : ℕ) :
    shortcutStep^[n] (y+2^n*m*q)=
      (TriplingTiedUniformInterval.run n y (2^n*m)).1+
        (TriplingTiedUniformInterval.run n y (2^n*m)).2*q := by
  induction n generalizing y m with
  | zero => simp [TriplingTiedUniformInterval.run]
  | succ n ih =>
    have ar : 2^(n+1)*m=2*(2^n*m) := by rw [pow_succ'];ring
    have step:=shortcutStep_add_double y (2^n*m*q)
    rw [iterate_succ_apply,ar,show 2*(2^n*m)*q=2*(2^n*m*q) by ring,step]
    by_cases e : y%2=0
    · have even:=Nat.even_iff.mpr e
      simp only [TriplingTiedUniformInterval.run,e,ite_true,even,shortcutStep,one_mul,
        Nat.mul_div_cancel_left _ (by decide : 0<2)]
      exact ih _ _
    · have ne : ¬Even y := fun hy=>e (Nat.even_iff.mp hy)
      have st : 3*(2*(2^n*m))/2=2^n*(3*m) := by
        rw [show 3*(2*(2^n*m))=(2^n*(3*m))*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
      simp only [TriplingTiedUniformInterval.run,ite_eq_right e,shortcutStep,ite_eq_right ne,st]
      rw [show 3*(2^n*m*q)=2^n*(3*m)*q by ring]
      exact ih _ _

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h x y : ℕ} (hit : shortcutStep^[h] x = y) : P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem label' {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h x x' y : ℕ} (e : x = x') (hit : shortcutStep^[h] x' = y) : P x ↔ P y := by
  subst e; exact label hp hit

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

/-- The `-1` tower: `T^k (2^k m - 1) = 3^k m - 1` for every `m > 0`. -/
theorem tower : ∀ (k m : ℕ), 0 < m → shortcutStep^[k] (2^k*m - 1) = 3^k*m - 1 := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    have hz : 0 < 2^k*m := Nat.mul_pos (pow_pos (by norm_num) k) hm
    have s : shortcutStep (2^(k+1)*m - 1) = 2^k*(3*m) - 1 := by
      rw [show 2^(k+1)*m = 2*(2^k*m) by ring, show 2^k*(3*m) = 3*(2^k*m) by ring]
      generalize 2^k*m = z at hz ⊢
      rw [step_eval, if_neg (by omega)]
      omega
    rw [iterate_succ_apply, s, ih (3*m) (by omega), show 3^(k+1)*m = 3^k*(3*m) by ring]

private theorem run5a : TriplingTiedUniformInterval.run 10 248759 (2^10*243) = (59032, 59049) := by
  decide +kernel
private theorem run5b :
    TriplingTiedUniformInterval.run 12 2176782182 (2^12*531441) = (14348906, 14348907) := by
  decide +kernel
private theorem run7a : TriplingTiedUniformInterval.run 10 27623 (2^10*27) = (19666, 19683) := by
  decide +kernel
private theorem run7b :
    TriplingTiedUniformInterval.run 12 725593958 (2^12*177147) = (4782968, 4782969) := by
  decide +kernel

private theorem word5a (q : ℕ) : shortcutStep^[10] (248759 + 248832*q) = 59032 + 59049*q := by
  have e := eval 10 248759 243 q
  rewrite [run5a] at e
  have h : (2:ℕ)^10*243 = 248832 := by norm_num
  rewrite [h] at e
  exact e

private theorem word5b (q : ℕ) :
    shortcutStep^[12] (2176782182 + 2176782336*q) = 14348906 + 14348907*q := by
  have e := eval 12 2176782182 531441 q
  rewrite [run5b] at e
  have h : (2:ℕ)^12*531441 = 2176782336 := by norm_num
  rewrite [h] at e
  exact e

private theorem word7a (q : ℕ) : shortcutStep^[10] (27623 + 27648*q) = 19666 + 19683*q := by
  have e := eval 10 27623 27 q
  rewrite [run7a] at e
  have h : (2:ℕ)^10*27 = 27648 := by norm_num
  rewrite [h] at e
  exact e

private theorem word7b (q : ℕ) :
    shortcutStep^[12] (725593958 + 725594112*q) = 4782968 + 4782969*q := by
  have e := eval 12 725593958 177147 q
  rewrite [run7b] at e
  have h : (2:ℕ)^12*177147 = 725594112 := by norm_num
  rewrite [h] at e
  exact e

private theorem pow_split (a b c w K y : ℕ) (h : a + b = c) (hK : 2^a = K) (hy : 2^b*w = y) :
    2^c*w = K*y := by
  subst h; subst hK; subst hy; rw [pow_add, mul_assoc]

private theorem prod_eq {c K p q y : ℕ} (hc : c = K) (h : p*q = y) : c*p*q = K*y := by
  subst hc; subst h; exact mul_assoc _ _ _

private theorem comm_eq {a c K q y : ℕ} (hc : c = K) (h : a*q = y) : a*(c*q) = K*y := by
  subst hc; subst h; exact mul_left_comm _ _ _

private theorem top_eq (a b c w : ℕ) (h : a + b = c) : 3^a*(3^b*w) = 3^c*w := by
  subst h; rw [pow_add, mul_assoc]

private theorem pred_exists (Y : ℕ) (h : 0 < Y) : ∃ r, Y = r + 1 := ⟨Y - 1, by omega⟩

private theorem exps (H : ℕ) (hH : 40 ≤ H) : H-22+15 = H-7 ∧ H-22+14 = H-8 := by
  constructor <;> omega

private theorem pows22 (H w y : ℕ) (hH : 40 ≤ H) (hy : 2^(H-22)*w = y) :
    2^H*w = 4194304*y ∧ 2^(H-10)*w = 4096*y ∧ 2^(H+5)*w = 134217728*y ∧
    2^(H-7)*w = 32768*y ∧ 2^(H+7)*w = 536870912*y ∧ 2^(H-8)*w = 16384*y :=
  ⟨pow_split 22 (H-22) H w 4194304 y (by omega) (by norm_num) hy,
   pow_split 12 (H-22) (H-10) w 4096 y (by omega) (by norm_num) hy,
   pow_split 27 (H-22) (H+5) w 134217728 y (by omega) (by norm_num) hy,
   pow_split 15 (H-22) (H-7) w 32768 y (by omega) (by norm_num) hy,
   pow_split 29 (H-22) (H+7) w 536870912 y (by omega) (by norm_num) hy,
   pow_split 14 (H-22) (H-8) w 16384 y (by omega) (by norm_num) hy⟩

set_option maxHeartbeats 1000000 in
private theorem five_arith (r T G0 B0 n0 U : ℕ)
    (hT : T = 27*(4194304*(r+1))) (hG : G0 = 59049*(4096*(r+1)))
    (hB : B0 = 3*(134217728*(r+1))) (hn : n0 = 32768*(r+1)) (hU : U = 14348907*(r+1)) :
    9*(T-8)-1 = 248759 + 248832*(4096*r+4095) ∧
    G0-17 = 59032 + 59049*(4096*r+4095) ∧
    0 < 59032 + 59049*(4096*r+4095) ∧
    (59032 + 59049*(4096*r+4095)) % 9 = 1 ∧
    9*(59032 + 59049*(4096*r+4095))-1 = 2176782182 + 2176782336*r ∧
    14348906 + 14348907*r = U - 1 ∧
    0 < n0 - 1 ∧ 38*(n0 - 1) < B0 - 29 := by
  subst hT hG hB hn hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

set_option maxHeartbeats 1000000 in
private theorem seven_arith (r T G0 B0 n0 U : ℕ)
    (hT : T = 9*(4194304*(r+1))) (hG : G0 = 19683*(4096*(r+1)))
    (hB : B0 = 536870912*(r+1)) (hn : n0 = 16384*(r+1)) (hU : U = 4782969*(r+1)) :
    3*(T-8)-1 = 27623 + 27648*(4096*r+4095) ∧
    G0-17 = 19666 + 19683*(4096*r+4095) ∧
    0 < 19666 + 19683*(4096*r+4095) ∧
    (19666 + 19683*(4096*r+4095)) % 9 = 1 ∧
    9*(19666 + 19683*(4096*r+4095))-1 = 725593958 + 725594112*r ∧
    4782968 + 4782969*r = U - 1 ∧
    0 < n0 - 1 ∧ 38*(n0 - 1) < (B0 - 119)/3 := by
  subst hT hG hB hn hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Width 5, minus-eight class, all `H ≥ 40`, with the gate price as a hypothesis. -/
theorem minusEightLabel_five_of_gate {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (H w : ℕ) (hH : 40 ≤ H) (ow : Odd w) (_phase : (2^H*w) % 3 = 2)
    (gate : W (3^10*2^(H-10)*w-17) < W (3*2^(H+5)*w-29))
    (below : TriplingAgreementBelowWith W P (3*2^(H+5)*w-29)) :
    P (9*(27*2^H*w-8)-1) ↔ P 1 := by
  have hY1 : 0 < 2^(H-22)*w := Nat.mul_pos (pow_pos (by norm_num) _) ow.pos
  obtain ⟨r, hr⟩ := pred_exists _ hY1
  obtain ⟨e0, e10, e5, e7, -, -⟩ := pows22 H w (r+1) hH hr
  have a0 : 27*2^H*w = 27*(4194304*(r+1)) := prod_eq rfl e0
  have a10 : 3^10*2^(H-10)*w = 59049*(4096*(r+1)) := prod_eq (by norm_num) e10
  have a5 : 3*2^(H+5)*w = 3*(134217728*(r+1)) := prod_eq rfl e5
  have hU : 2^(H-22)*(3^15*w) = 14348907*(r+1) := comm_eq (by norm_num) hr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := five_arith r _ _ _ _ _ a0 a10 a5 e7 hU
  have hB : 3*2^(H+5)*w-29 ≤ W (3*2^(H+5)*w-29) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  have hsmall : 38*(2^(H-7)*w - 1) < W (3*2^(H+5)*w-29) := lt_of_lt_of_le c8 hB
  have gate' : W (59032 + 59049*(4096*r+4095)) < W (3*2^(H+5)*w-29) :=
    Eq.mp (congrArg (fun x : ℕ => W x < W (3*2^(H+5)*w-29)) c2) gate
  have hG : P (59032 + 59049*(4096*r+4095)) ↔ P (9*(59032 + 59049*(4096*r+4095))-1) :=
    below _ c3 c4 gate'
  have up := tower (H-22) (3^15*w) (Nat.mul_pos (by norm_num) ow.pos)
  have htop : 3^(H-22)*(3^15*w) = 3^(H-7)*w := top_eq (H-22) 15 (H-7) w (exps H hH).1
  have down := tower (H-7) w ow.pos
  have i1 : P (9*(27*2^H*w-8)-1) ↔ P (59032 + 59049*(4096*r+4095)) :=
    label' hp c1 (word5a _)
  have i3 : P (9*(59032 + 59049*(4096*r+4095))-1) ↔ P (14348906 + 14348907*r) :=
    label' hp c5 (word5b r)
  have i4 : P (14348906 + 14348907*r) ↔ P (3^(H-22)*(3^15*w) - 1) := label' hp c6 up
  have i5 : P (3^(H-22)*(3^15*w) - 1) ↔ P (3^(H-7)*w - 1) :=
    Eq.to_iff (congrArg (fun x : ℕ => P (x - 1)) htop)
  have i6 : P (2^(H-7)*w - 1) ↔ P (3^(H-7)*w - 1) := label hp down
  have i7 : P (2^(H-7)*w - 1) ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below c7 hsmall
  exact i1.trans (hG.trans (i3.trans (i4.trans (i5.trans (i6.symm.trans i7)))))

/-- Width 7, minus-eight class, all `H ≥ 40`, with the gate price as a hypothesis. -/
theorem minusEightLabel_seven_of_gate {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (H w : ℕ) (hH : 40 ≤ H) (ow : Odd w) (_phase : (2^H*w) % 27 = 25)
    (gate : W (3^9*2^(H-10)*w-17) < W ((2^(H+7)*w-119)/3))
    (below : TriplingAgreementBelowWith W P ((2^(H+7)*w-119)/3)) :
    P (3*(9*2^H*w-8)-1) ↔ P 1 := by
  have hY1 : 0 < 2^(H-22)*w := Nat.mul_pos (pow_pos (by norm_num) _) ow.pos
  obtain ⟨r, hr⟩ := pred_exists _ hY1
  obtain ⟨e0, e10, -, -, e7p, e8⟩ := pows22 H w (r+1) hH hr
  have a0 : 9*2^H*w = 9*(4194304*(r+1)) := prod_eq rfl e0
  have a10 : 3^9*2^(H-10)*w = 19683*(4096*(r+1)) := prod_eq (by norm_num) e10
  have hU : 2^(H-22)*(3^14*w) = 4782969*(r+1) := comm_eq (by norm_num) hr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := seven_arith r _ _ _ _ _ a0 a10 e7p e8 hU
  have hB : (2^(H+7)*w-119)/3 ≤ W ((2^(H+7)*w-119)/3) :=
    (extendedTriplingWeight_ge _).trans (hw.1 _)
  have hsmall : 38*(2^(H-8)*w - 1) < W ((2^(H+7)*w-119)/3) := lt_of_lt_of_le c8 hB
  have gate' : W (19666 + 19683*(4096*r+4095)) < W ((2^(H+7)*w-119)/3) :=
    Eq.mp (congrArg (fun x : ℕ => W x < W ((2^(H+7)*w-119)/3)) c2) gate
  have hG : P (19666 + 19683*(4096*r+4095)) ↔ P (9*(19666 + 19683*(4096*r+4095))-1) :=
    below _ c3 c4 gate'
  have up := tower (H-22) (3^14*w) (Nat.mul_pos (by norm_num) ow.pos)
  have htop : 3^(H-22)*(3^14*w) = 3^(H-8)*w := top_eq (H-22) 14 (H-8) w (exps H hH).2
  have down := tower (H-8) w ow.pos
  have i1 : P (3*(9*2^H*w-8)-1) ↔ P (19666 + 19683*(4096*r+4095)) :=
    label' hp c1 (word7a _)
  have i3 : P (9*(19666 + 19683*(4096*r+4095))-1) ↔ P (4782968 + 4782969*r) :=
    label' hp c5 (word7b r)
  have i4 : P (4782968 + 4782969*r) ↔ P (3^(H-22)*(3^14*w) - 1) := label' hp c6 up
  have i5 : P (3^(H-22)*(3^14*w) - 1) ↔ P (3^(H-8)*w - 1) :=
    Eq.to_iff (congrArg (fun x : ℕ => P (x - 1)) htop)
  have i6 : P (2^(H-8)*w - 1) ↔ P (3^(H-8)*w - 1) := label hp down
  have i7 : P (2^(H-8)*w - 1) ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hw below c7 hsmall
  exact i1.trans (hG.trans (i3.trans (i4.trans (i5.trans (i6.symm.trans i7)))))

end CollatzConjecture.MinusEightTowerLabel

#print axioms CollatzConjecture.MinusEightTowerLabel.tower
#print axioms CollatzConjecture.MinusEightTowerLabel.minusEightLabel_five_of_gate
#print axioms CollatzConjecture.MinusEightTowerLabel.minusEightLabel_seven_of_gate
