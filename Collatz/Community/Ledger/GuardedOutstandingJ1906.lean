set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1906.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1906, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1906 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1906.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1906

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1906: u = 0 + 1906*2 = 3812, B = 2195794, arrivals 99/80. -/
theorem cell0_arrivals :
    iter 99 2195794 = 1 ∧ iter 80 19762145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2195794 ↔ P 19762145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2195794 ≠ iter k 19762145 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1906: u = 1 + 1906*4 = 7625, B = 4392082, arrivals 146/146. -/
theorem cell1_arrivals :
    iter 146 4392082 = 1 ∧ iter 146 39528737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4392082 ↔ P 39528737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 23510. -/
theorem cell1_meet : iter 44 4392082 = iter 44 39528737 := by
  decide +kernel
/-- Cell 2 at j = 1906: u = 7 + 1906*8 = 15255, B = 8786962, arrivals 158/101. -/
theorem cell2_arrivals :
    iter 158 8786962 = 1 ∧ iter 101 79082657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8786962 ↔ P 79082657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8786962 ≠ iter k 79082657 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1906: u = 11 + 1906*16 = 30507, B = 17572114, arrivals 148/243. -/
theorem cell3_arrivals :
    iter 148 17572114 = 1 ∧ iter 243 158149025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17572114 ↔ P 158149025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17572114 ≠ iter k 158149025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1906: u = 19 + 1906*32 = 61011, B = 35142418, arrivals 141/206. -/
theorem cell4_arrivals :
    iter 141 35142418 = 1 ∧ iter 206 316281761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35142418 ↔ P 316281761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35142418 ≠ iter k 316281761 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1906: u = 3 + 1906*64 = 121987, B = 70264594, arrivals 134/88. -/
theorem cell5_arrivals :
    iter 134 70264594 = 1 ∧ iter 88 632381345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70264594 ↔ P 632381345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 70264594 = iter 133 632381345 := by
  decide +kernel
/-- Cell 6 at j = 1906: u = 99 + 1906*128 = 244067, B = 140582674, arrivals 67/246. -/
theorem cell6_arrivals :
    iter 67 140582674 = 1 ∧ iter 246 1265244065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140582674 ↔ P 1265244065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 140582674 ≠ iter k 1265244065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1906: u = 35 + 1906*256 = 487971, B = 281071378, arrivals 136/90. -/
theorem cell7_arrivals :
    iter 136 281071378 = 1 ∧ iter 90 2529642401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281071378 ↔ P 2529642401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 281071378 = iter 135 2529642401 := by
  decide +kernel
/-- Cell 8 at j = 1906: u = 419 + 1906*512 = 976291, B = 562343698, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 562343698 = 1 ∧ iter 107 5061093281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562343698 ↔ P 5061093281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 95002652. -/
theorem cell8_meet : iter 20 562343698 = iter 20 5061093281 := by
  decide +kernel
/-- Cell 9 at j = 1906: u = 675 + 1906*1024 = 1952419, B = 1124593426, arrivals 92/92. -/
theorem cell9_arrivals :
    iter 92 1124593426 = 1 ∧ iter 92 10121340833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124593426 ↔ P 10121340833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 75, value 497. -/
theorem cell9_meet : iter 75 1124593426 = iter 75 10121340833 := by
  decide +kernel
/-- Cell 10 at j = 1906: u = 163 + 1906*2048 = 3903651, B = 2248503058, arrivals 139/109. -/
theorem cell10_arrivals :
    iter 139 2248503058 = 1 ∧ iter 109 20236527521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2248503058 ↔ P 20236527521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 2248503058 = iter 138 20236527521 := by
  decide +kernel
/-- Cell 11 at j = 1906: u = 1187 + 1906*4096 = 7808163, B = 4497501970, arrivals 167/140. -/
theorem cell11_arrivals :
    iter 167 4497501970 = 1 ∧ iter 140 40477517729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4497501970 ↔ P 40477517729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4497501970 ≠ iter k 40477517729 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1906: u = 7331 + 1906*8192 = 15621283, B = 8997859090, arrivals 141/141. -/
theorem cell12_arrivals :
    iter 141 8997859090 = 1 ∧ iter 141 80980731809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8997859090 ↔ P 80980731809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 112, value 911. -/
theorem cell12_meet : iter 112 8997859090 = iter 112 80980731809 := by
  decide +kernel
/-- Cell 13 at j = 1906: u = 3235 + 1906*16384 = 31231139, B = 17989136146, arrivals 96/96. -/
theorem cell13_arrivals :
    iter 96 17989136146 = 1 ∧ iter 96 161902225313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17989136146 ↔ P 161902225313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 16733. -/
theorem cell13_meet : iter 66 17989136146 = iter 66 161902225313 := by
  decide +kernel
/-- Cell 14 at j = 1906: u = 11427 + 1906*32768 = 62467235, B = 35981127442, arrivals 216/151. -/
theorem cell14_arrivals :
    iter 216 35981127442 = 1 ∧ iter 151 323830146977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35981127442 ↔ P 323830146977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 35981127442 ≠ iter k 323830146977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1906: u = 27811 + 1906*131072 = 249851043, B = 143914200850, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 143914200850 = 1 ∧ iter 183 1295227807649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143914200850 ↔ P 1295227807649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 733517. -/
theorem cell16_meet : iter 100 143914200850 = iter 100 1295227807649 := by
  decide +kernel
/-- Cell 17 at j = 1906: u = 224419 + 1906*262144 = 499870883, B = 287925628690, arrivals 116/257. -/
theorem cell17_arrivals :
    iter 116 287925628690 = 1 ∧ iter 257 2591330658209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287925628690 ↔ P 2591330658209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 287925628690 ≠ iter k 2591330658209 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1906: u = 93347 + 1906*524288 = 999386275, B = 575646494482, arrivals 163/258. -/
theorem cell18_arrivals :
    iter 163 575646494482 = 1 ∧ iter 258 5180818450337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575646494482 ↔ P 5180818450337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 575646494482 ≠ iter k 5180818450337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1906: u = 409824419 + 1906*452984832 = 863798914211, B = 497548174585618, arrivals 309/236. -/
theorem cell28_arrivals :
    iter 309 497548174585618 = 1 ∧ iter 236 4477933571270561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497548174585618 ↔ P 4477933571270561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 497548174585618 ≠ iter k 4477933571270561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1906: [0, 2, 3, 4, 6, 11, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2195794 ≠ iter k 19762145 ∧
    iter k 8786962 ≠ iter k 79082657 ∧
    iter k 17572114 ≠ iter k 158149025 ∧
    iter k 35142418 ≠ iter k 316281761 ∧
    iter k 140582674 ≠ iter k 1265244065 ∧
    iter k 4497501970 ≠ iter k 40477517729 ∧
    iter k 35981127442 ≠ iter k 323830146977 ∧
    iter k 287925628690 ≠ iter k 2591330658209 ∧
    iter k 575646494482 ≠ iter k 5180818450337 ∧
    iter k 497548174585618 ≠ iter k 4477933571270561 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1906
