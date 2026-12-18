set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 8.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 8, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 8 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 8.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ8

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



/-- Cell 0 at j = 8: u = 0 + 8*2 = 16, B = 9298, arrivals 88/107. -/
theorem cell0_arrivals :
    iter 88 9298 = 1 ∧ iter 107 83681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9298 ↔ P 83681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 9298 ≠ iter k 83681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 8: u = 1 + 8*4 = 33, B = 19090, arrivals 54/38. -/
theorem cell1_arrivals :
    iter 54 19090 = 1 ∧ iter 38 171809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19090 ↔ P 171809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 2. -/
theorem cell1_meet : iter 53 19090 = iter 53 171809 := by
  decide +kernel
/-- Cell 2 at j = 8: u = 7 + 8*8 = 71, B = 40978, arrivals 117/163. -/
theorem cell2_arrivals :
    iter 117 40978 = 1 ∧ iter 163 368801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40978 ↔ P 368801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 40978 = iter 162 368801 := by
  decide +kernel
/-- Cell 3 at j = 8: u = 11 + 8*16 = 139, B = 80146, arrivals 80/118. -/
theorem cell3_arrivals :
    iter 80 80146 = 1 ∧ iter 118 721313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80146 ↔ P 721313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 80146 = iter 117 721313 := by
  decide +kernel
/-- Cell 4 at j = 8: u = 19 + 8*32 = 275, B = 158482, arrivals 84/111. -/
theorem cell4_arrivals :
    iter 84 158482 = 1 ∧ iter 111 1426337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158482 ↔ P 1426337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 158482 ≠ iter k 1426337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 8: u = 3 + 8*64 = 515, B = 296722, arrivals 80/96. -/
theorem cell5_arrivals :
    iter 80 296722 = 1 ∧ iter 96 2670497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296722 ↔ P 2670497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 2. -/
theorem cell5_meet : iter 95 296722 = iter 95 2670497 := by
  decide +kernel
/-- Cell 6 at j = 8: u = 99 + 8*128 = 1123, B = 646930, arrivals 83/94. -/
theorem cell6_arrivals :
    iter 83 646930 = 1 ∧ iter 94 5822369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646930 ↔ P 5822369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 646930 ≠ iter k 5822369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 8: u = 35 + 8*256 = 2083, B = 1199890, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 1199890 = 1 ∧ iter 87 10799009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199890 ↔ P 10799009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 120125. -/
theorem cell7_meet : iter 16 1199890 = iter 16 10799009 := by
  decide +kernel
/-- Cell 8 at j = 8: u = 419 + 8*512 = 4515, B = 2600722, arrivals 69/69. -/
theorem cell8_arrivals :
    iter 69 2600722 = 1 ∧ iter 69 23406497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2600722 ↔ P 23406497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 195275. -/
theorem cell8_meet : iter 18 2600722 = iter 18 23406497 := by
  decide +kernel
/-- Cell 9 at j = 8: u = 675 + 8*1024 = 8867, B = 5107474, arrivals 86/86. -/
theorem cell9_arrivals :
    iter 86 5107474 = 1 ∧ iter 86 45967265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5107474 ↔ P 45967265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 107858. -/
theorem cell9_meet : iter 23 5107474 = iter 23 45967265 := by
  decide +kernel
/-- Cell 10 at j = 8: u = 163 + 8*2048 = 16547, B = 9531154, arrivals 128/220. -/
theorem cell10_arrivals :
    iter 128 9531154 = 1 ∧ iter 220 85780385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9531154 ↔ P 85780385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 219, value 2. -/
theorem cell10_meet : iter 219 9531154 = iter 219 85780385 := by
  decide +kernel
/-- Cell 11 at j = 8: u = 1187 + 8*4096 = 33955, B = 19558162, arrivals 80/145. -/
theorem cell11_arrivals :
    iter 80 19558162 = 1 ∧ iter 145 176023457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19558162 ↔ P 176023457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 19558162 ≠ iter k 176023457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 8: u = 7331 + 8*8192 = 72867, B = 41971474, arrivals 89/81. -/
theorem cell12_arrivals :
    iter 89 41971474 = 1 ∧ iter 81 377743265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41971474 ↔ P 377743265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 2. -/
theorem cell12_meet : iter 88 41971474 = iter 88 377743265 := by
  decide +kernel
/-- Cell 13 at j = 8: u = 3235 + 8*16384 = 134307, B = 77360914, arrivals 139/196. -/
theorem cell13_arrivals :
    iter 139 77360914 = 1 ∧ iter 196 696248225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77360914 ↔ P 696248225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 77360914 ≠ iter k 696248225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 8: u = 11427 + 8*32768 = 273571, B = 157576978, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 157576978 = 1 ∧ iter 132 1418192801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157576978 ↔ P 1418192801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 281090. -/
theorem cell14_meet : iter 44 157576978 = iter 44 1418192801 := by
  decide +kernel
/-- Cell 16 at j = 8: u = 27811 + 8*131072 = 1076387, B = 619998994, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 619998994 = 1 ∧ iter 161 5579990945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619998994 ↔ P 5579990945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 70, value 974. -/
theorem cell16_meet : iter 70 619998994 = iter 70 5579990945 := by
  decide +kernel
/-- Cell 17 at j = 8: u = 224419 + 8*262144 = 2321571, B = 1337224978, arrivals 132/113. -/
theorem cell17_arrivals :
    iter 132 1337224978 = 1 ∧ iter 113 12035024801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1337224978 ↔ P 12035024801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 1337224978 ≠ iter k 12035024801 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 8: u = 93347 + 8*524288 = 4287651, B = 2469687058, arrivals 106/106. -/
theorem cell18_arrivals :
    iter 106 2469687058 = 1 ∧ iter 106 22227183521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469687058 ↔ P 22227183521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 244748. -/
theorem cell18_meet : iter 45 2469687058 = iter 45 22227183521 := by
  decide +kernel
/-- Cell 28 at j = 8: u = 409824419 + 8*452984832 = 4033703075, B = 2323412971282, arrivals 214/176. -/
theorem cell28_arrivals :
    iter 214 2323412971282 = 1 ∧ iter 176 20910716741537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323412971282 ↔ P 20910716741537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 2323412971282 = iter 213 20910716741537 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 8: [0, 4, 6, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9298 ≠ iter k 83681 ∧
    iter k 158482 ≠ iter k 1426337 ∧
    iter k 646930 ≠ iter k 5822369 ∧
    iter k 19558162 ≠ iter k 176023457 ∧
    iter k 77360914 ≠ iter k 696248225 ∧
    iter k 1337224978 ≠ iter k 12035024801 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ8
