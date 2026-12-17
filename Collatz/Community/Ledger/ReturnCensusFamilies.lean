import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.DyadicMixedPoint

/-!
# Return families from an exhaustive census of R-words

Notes n-ada12f783e (S31 and S46) and n-cc2309b5f7 (S30) list exact parameters for the
return certificate of the core module `PowerPairedReturnWord` (`PowerPairedExchange.Word` and
`PowerPairedExchange.Move`). That core chain does not build on the hosted runner. This file
restates both structures as conjunctions of the same fields, over the same `shortcutStep` and
`shortcutSlope`, and checks every listed family in the kernel.

* `Word.run`, `Move.both`, `Move.visitor`, `Move.cheaper`: the pair `(U, 3U-1)` returns to
  `(M, 3M-1)` after `h+k+2` shortcut steps, `U < M`, and the visitor `2^(k+1) v - 1` reaches
  `3M-1` after `h+k+1` steps. Proofs are independent of the core helpers; the climb
  `2^j u - 1 -> 3^j u - 1` is `DyadicMixedPoint.odd_iter`.
* `trit2_*`, `trit1_*`: six S31 families, `U = 27i+20`, `M = 27j+20`, three with `j = 2 mod 3`
  modulo `3^16` and three with `j = 1 mod 3` modulo `3^18`.
* `s30_*`: thirty families with `m = 2M-1 = 7 mod 12`, modulo `12 * 3^13`, each with its visitor.

Each instance has the same fields as the core `Move`, so the core theorems `Move.first`,
`Move.exclude` and `Move.bridge` apply after a field-by-field rebuild.
-/

namespace CollatzConjecture.ReturnCensusFamilies

open Function

/-- An `h`-step shortcut word from `(3c-1, c-1)` to `(B, 3B-1)`. The seven conjuncts are the
fields `nonzero, pos, left, right, slope, slope', intercept` of the core `Word`, in order. -/
abbrev Word (h c W B : ℕ) : Prop :=
  0<B ∧ 0<c ∧ shortcutStep^[h] (3*c-1)=B ∧ shortcutStep^[h] (c-1)=3*B-1 ∧
    3*shortcutSlope h (3*c-1)=W ∧ shortcutSlope h (c-1)=3*W ∧ W*c ≤ 2^h*B

/-- The climbing segment and the endpoints. After the word come the fields
`positive, lift, matchOdd, endpoint, price` of the core `Move`, in order. -/
abbrev Move (h c W B k q v U M : ℕ) : Prop :=
  Word h c W B ∧ 0<v ∧ U+1=2^(k+2)*v ∧ 3^(k+1)*v=2^h*q+c ∧ M=W*q+B ∧
    2^h*2^(k+2) ≤ W*3^(k+1)

variable {h c W B k q v U M : ℕ}

theorem Word.nonzero (p : Word h c W B) : 0<B := p.1
theorem Word.pos (p : Word h c W B) : 0<c := p.2.1
theorem Word.left (p : Word h c W B) : shortcutStep^[h] (3*c-1)=B := p.2.2.1
theorem Word.right (p : Word h c W B) : shortcutStep^[h] (c-1)=3*B-1 := p.2.2.2.1
theorem Word.slope (p : Word h c W B) : 3*shortcutSlope h (3*c-1)=W := p.2.2.2.2.1
theorem Word.slope' (p : Word h c W B) : shortcutSlope h (c-1)=3*W := p.2.2.2.2.2.1
theorem Word.intercept (p : Word h c W B) : W*c ≤ 2^h*B := p.2.2.2.2.2.2
theorem Move.toWord (p : Move h c W B k q v U M) : Word h c W B := p.1
theorem Move.positive (p : Move h c W B k q v U M) : 0<v := p.2.1
theorem Move.lift (p : Move h c W B k q v U M) : U+1=2^(k+2)*v := p.2.2.1
theorem Move.matchOdd (p : Move h c W B k q v U M) : 3^(k+1)*v=2^h*q+c := p.2.2.2.1
theorem Move.endpoint (p : Move h c W B k q v U M) : M=W*q+B := p.2.2.2.2.1
theorem Move.price (p : Move h c W B k q v U M) : 2^h*2^(k+2) ≤ W*3^(k+1) := p.2.2.2.2.2

theorem Word.run (p : Word h c W B) (q : ℕ) :
    shortcutStep^[h] (3*(2^h*q+c)-1)=W*q+B ∧
    shortcutStep^[h] (2^h*q+c-1)=3*(W*q+B)-1 := by
  have hc := p.pos
  have e1 : 3*(2^h*q+c)-1 = (3*c-1) + 2^h*(3*q) := by
    have : 3*(2^h*q+c) = 3*c + 2^h*(3*q) := by ring
    omega
  have e2 : 2^h*q+c-1 = (c-1) + 2^h*q := by omega
  constructor
  · rw [e1, shortcutIterate_add_pow, p.left]
    have s := p.slope
    calc B + shortcutSlope h (3*c-1) * (3*q) = B + (3*shortcutSlope h (3*c-1)) * q := by ring
      _ = W*q+B := by rw [s]; ring
  · rw [e2, shortcutIterate_add_pow, p.right, p.slope']
    have hb := p.nonzero
    have : 3*(W*q+B) = 3*W*q + 3*B := by ring
    omega

theorem Move.cheaper (p : Move h c W B k q v U M) : U<M := by
  have l := p.lift
  have a : 2^h*(U+1) ≤ 2^h*M := by
    calc 2^h*(U+1) = (2^h*2^(k+2))*v := by rw [l]; ring
      _ ≤ (W*3^(k+1))*v := Nat.mul_le_mul_right v p.price
      _ = W*(2^h*q+c) := by rw [← p.matchOdd]; ring
      _ = 2^h*(W*q) + W*c := by ring
      _ ≤ 2^h*(W*q) + 2^h*B := Nat.add_le_add_left p.toWord.intercept _
      _ = 2^h*M := by rw [p.endpoint]; ring
  have := Nat.le_of_mul_le_mul_left a (by positivity)
  omega

theorem Move.both (p : Move h c W B k q v U M) :
    shortcutStep^[h+(k+2)] U=M ∧ shortcutStep^[h+(k+2)] (3*U-1)=3*M-1 := by
  have hv := p.positive
  have l := p.lift
  have hU : U = 2^(k+2)*v-1 := by omega
  have m3 : 3^(k+2)*v-1 = 3*(2^h*q+c)-1 := by
    rw [show 3^(k+2)*v = 3*(3^(k+1)*v) by ring, p.matchOdd]
  constructor
  · rw [iterate_add_apply, hU, DyadicMixedPoint.odd_iter (k+2) v hv, m3, (p.toWord.run q).1, p.endpoint]
  · have two : shortcutStep^[2] (3*U-1) = 2^k*(3*v)-1 := by
      have e : 3*U-1 = 4*(2^k*(3*v))-4 := by
        rw [hU]; rw [show 2^(k+2) = 4*2^k by ring]
        have : 0 < 2^k*v := by positivity
        have e2 : 2^k*(3*v) = 3*(2^k*v) := by ring
        rw [e2]; rw [show 4*2^k*v = 4*(2^k*v) by ring]; omega
      have hp : 0 < 2^k*(3*v) := by positivity
      rw [e]
      generalize 2^k*(3*v) = Y at hp ⊢
      have s1 : shortcutStep (4*Y-4) = 2*Y-2 := by
        rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
        omega
      have s2 : shortcutStep (2*Y-2) = Y-1 := by
        rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
        omega
      show shortcutStep (shortcutStep (4*Y-4)) = _
      rw [s1, s2]
    have m1 : 3^k*(3*v)-1 = 2^h*q+c-1 := by
      rw [show 3^k*(3*v) = 3^(k+1)*v by ring, p.matchOdd]
    rw [iterate_add_apply, iterate_add_apply shortcutStep k 2, two, DyadicMixedPoint.odd_iter k (3*v) (by omega), m1,
      (p.toWord.run q).2, p.endpoint]

/-- The visitor `2^(k+1) v - 1 < U` meets `3M-1`, which is the shortcut image of `2M-1`. -/
theorem Move.visitor (p : Move h c W B k q v U M) :
    shortcutStep^[h+(k+1)] (2^(k+1)*v-1)=3*M-1 ∧ 2^(k+1)*v-1 < U := by
  have hv := p.positive
  have l := p.lift
  constructor
  · have m1 : 3^(k+1)*v-1 = 2^h*q+c-1 := by rw [p.matchOdd]
    rw [iterate_add_apply, DyadicMixedPoint.odd_iter (k+1) v hv, m1, (p.toWord.run q).2, p.endpoint]
  · have : 2^(k+2)*v = 2*(2^(k+1)*v) := by ring
    have : 0 < 2^(k+1)*v := by positivity
    omega

theorem image_of_odd {M : ℕ} (hM : 0 < M) : shortcutStep (2*M-1) = 3*M-1 := by
  rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

/-- At `m = 2M-1` the visitor below `m` reaches the shortcut image of `m`. -/
theorem Move.visits (p : Move h c W B k q v U M) :
    shortcutStep^[h+(k+1)] (2^(k+1)*v-1) = shortcutStep (2*M-1) ∧ 2^(k+1)*v-1 < 2*M-1 := by
  have a := p.visitor
  have b := p.cheaper
  rw [image_of_odd (by omega)]
  exact ⟨a.1, by omega⟩

theorem trit2_a (n : ℕ) : Move 13 2477 243 74 10 (4782969*n+4076954) (221184*n+188535)
    (27*(33554432*n+28601457)+20) (27*(43046721*n+36692588)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem trit2_b (n : ℕ) : Move 19 150525 177147 50861 4 (6561*n+3105) (14155776*n+6699855)
    (27*(33554432*n+15881137)+20) (27*(43046721*n+20373788)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem trit2_c (n : ℕ) : Move 20 100349 531441 50861 3 (2187*n+745) (28311552*n+9645549)
    (27*(33554432*n+11431761)+20) (27*(43046721*n+14665718)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem trit1_a (n : ℕ) : Move 17 106109 6561 5312 9 (1594323*n+85079) (3538944*n+188853)
    (27*(268435456*n+14324849)+20) (27*(387420489*n+20674393)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem trit1_b (n : ℕ) : Move 21 616445 531441 156215 5 (19683*n+1835) (56623104*n+5279685)
    (27*(268435456*n+25029617)+20) (27*(387420489*n+36124090)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem trit1_c (n : ℕ) : Move 20 924669 177147 156215 6 (59049*n+19062) (28311552*n+9139863)
    (27*(268435456*n+86659441)+20) (27*(387420489*n+125071567)+20) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_01 (n : ℕ) : Move 12 2937 243 175 8 (39366*n+1167) (8192*n+243)
    (8388608*n+248831) (9565938*n+283756) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_02 (n : ℕ) : Move 17 126061 59049 56794 3 (162*n+4) (262144*n+8029)
    (8388608*n+256927) (9565938*n+292990) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_03 (n : ℕ) : Move 18 122873 177147 83038 2 (54*n+4) (524288*n+43387)
    (8388608*n+694191) (9565938*n+791626) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_04 (n : ℕ) : Move 17 91901 59049 41404 3 (162*n+14) (262144*n+23789)
    (8388608*n+761247) (9565938*n+868090) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_05 (n : ℕ) : Move 20 753657 1594323 1145920 0 (6*n+0) (2097152*n+251219)
    (8388608*n+1004875) (9565938*n+1145920) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_06 (n : ℕ) : Move 19 251645 531441 255082 1 (18*n+2) (1048576*n+144469)
    (8388608*n+1155751) (9565938*n+1317964) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_07 (n : ℕ) : Move 17 53241 59049 23989 3 (162*n+33) (262144*n+54057)
    (8388608*n+1729823) (9565938*n+1972606) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_08 (n : ℕ) : Move 16 52989 19683 15916 4 (486*n+102) (131072*n+27727)
    (8388608*n+1774527) (9565938*n+2023582) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_09 (n : ℕ) : Move 13 7417 729 661 7 (13122*n+4171) (16384*n+5209)
    (8388608*n+2667007) (9565938*n+3041320) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_10 (n : ℕ) : Move 18 115325 177147 77935 2 (54*n+19) (524288*n+188743)
    (8388608*n+3019887) (9565938*n+3443728) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_11 (n : ℕ) : Move 17 45693 59049 20587 3 (162*n+63) (262144*n+102509)
    (8388608*n+3280287) (9565938*n+3740674) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_12 (n : ℕ) : Move 18 23549 177147 15916 2 (54*n+22) (524288*n+214471)
    (8388608*n+3431535) (9565938*n+3913150) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_13 (n : ℕ) : Move 16 6781 19683 2038 4 (486*n+200) (131072*n+53967)
    (8388608*n+3453887) (9565938*n+3938638) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_14 (n : ℕ) : Move 20 923389 1594323 1403986 0 (6*n+2) (2097152*n+1006847)
    (8388608*n+4027387) (9565938*n+4592632) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_15 (n : ℕ) : Move 19 23661 531441 23989 1 (18*n+9) (1048576*n+526917)
    (8388608*n+4215335) (9565938*n+4806958) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_16 (n : ℕ) : Move 11 313 81 13 9 (118098*n+59539) (4096*n+2065)
    (8388608*n+4229119) (9565938*n+4822672) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_17 (n : ℕ) : Move 20 171117 1594323 260185 0 (6*n+3) (2097152*n+1105615)
    (8388608*n+4422459) (9565938*n+5043154) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_18 (n : ℕ) : Move 12 2029 243 121 8 (39366*n+20831) (8192*n+4335)
    (8388608*n+4439039) (9565938*n+5062054) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_19 (n : ℕ) : Move 13 6509 729 580 7 (13122*n+7442) (16384*n+9293)
    (8388608*n+4758015) (9565938*n+5425798) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_20 (n : ℕ) : Move 16 14329 19683 4306 4 (486*n+302) (131072*n+81507)
    (8388608*n+5216447) (9565938*n+5948572) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_21 (n : ℕ) : Move 14 6765 2187 904 6 (4374*n+2730) (32768*n+20455)
    (8388608*n+5236479) (9565938*n+5971414) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_22 (n : ℕ) : Move 15 28781 6561 5764 5 (1458*n+1034) (65536*n+46517)
    (8388608*n+5954175) (9565938*n+6789838) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_23 (n : ℕ) : Move 14 15865 2187 2119 6 (4374*n+3281) (32768*n+24587)
    (8388608*n+6294271) (9565938*n+7177666) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_24 (n : ℕ) : Move 19 336509 531441 341104 1 (18*n+14) (1048576*n+852949)
    (8388608*n+6823591) (9565938*n+7781278) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_25 (n : ℕ) : Move 18 64621 177147 43672 2 (54*n+44) (524288*n+429591)
    (8388608*n+6873455) (9565938*n+7838140) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_26 (n : ℕ) : Move 16 21613 19683 6493 4 (486*n+407) (131072*n+109855)
    (8388608*n+7030719) (9565938*n+8017474) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_27 (n : ℕ) : Move 19 81913 531441 83038 1 (18*n+16) (1048576*n+941169)
    (8388608*n+7529351) (9565938*n+8586094) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_28 (n : ℕ) : Move 15 21497 6561 4306 5 (1458*n+1310) (65536*n+58913)
    (8388608*n+7540863) (9565938*n+8599216) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_29 (n : ℕ) : Move 18 30461 177147 20587 2 (54*n+49) (524288*n+476871)
    (8388608*n+7629935) (9565938*n+8700790) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

theorem s30_30 (n : ℕ) : Move 20 1008253 1594323 1533019 0 (6*n+5) (2097152*n+2083711)
    (8388608*n+8334843) (9565938*n+9504634) := by
  refine ⟨?_, by omega, by simp only [Nat.reduceAdd, Nat.reducePow]; omega,
    by simp only [Nat.reduceAdd, Nat.reducePow]; omega, by omega, by norm_num⟩
  decide +kernel

#print axioms Word.run
#print axioms Move.cheaper
#print axioms Move.both
#print axioms Move.visitor
#print axioms image_of_odd
#print axioms Move.visits
#print axioms trit2_a
#print axioms trit2_b
#print axioms trit2_c
#print axioms trit1_a
#print axioms trit1_b
#print axioms trit1_c
#print axioms s30_01
#print axioms s30_02
#print axioms s30_03
#print axioms s30_04
#print axioms s30_05
#print axioms s30_06
#print axioms s30_07
#print axioms s30_08
#print axioms s30_09
#print axioms s30_10
#print axioms s30_11
#print axioms s30_12
#print axioms s30_13
#print axioms s30_14
#print axioms s30_15
#print axioms s30_16
#print axioms s30_17
#print axioms s30_18
#print axioms s30_19
#print axioms s30_20
#print axioms s30_21
#print axioms s30_22
#print axioms s30_23
#print axioms s30_24
#print axioms s30_25
#print axioms s30_26
#print axioms s30_27
#print axioms s30_28
#print axioms s30_29
#print axioms s30_30

end CollatzConjecture.ReturnCensusFamilies
