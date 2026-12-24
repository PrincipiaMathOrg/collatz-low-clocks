set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1374.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1374, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1374 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1374.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1374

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










/-- Cell 0 at j = 1374: u = 0 + 1374*2 = 2748, B = 1582930, arrivals 127/116. -/
theorem cell0_arrivals :
    iter 127 1582930 = 1 ∧ iter 116 14246369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1582930 ↔ P 14246369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1582930 ≠ iter k 14246369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1374: u = 1 + 1374*4 = 5497, B = 3166354, arrivals 85/71. -/
theorem cell1_arrivals :
    iter 85 3166354 = 1 ∧ iter 71 28497185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3166354 ↔ P 28497185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 3166354 = iter 84 28497185 := by
  decide +kernel
/-- Cell 2 at j = 1374: u = 7 + 1374*8 = 10999, B = 6335506, arrivals 72/213. -/
theorem cell2_arrivals :
    iter 72 6335506 = 1 ∧ iter 213 57019553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6335506 ↔ P 57019553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6335506 ≠ iter k 57019553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1374: u = 11 + 1374*16 = 21995, B = 12669202, arrivals 103/87. -/
theorem cell3_arrivals :
    iter 103 12669202 = 1 ∧ iter 87 114022817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12669202 ↔ P 114022817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 102, value 2. -/
theorem cell3_meet : iter 102 12669202 = iter 102 114022817 := by
  decide +kernel
/-- Cell 4 at j = 1374: u = 19 + 1374*32 = 43987, B = 25336594, arrivals 120/88. -/
theorem cell4_arrivals :
    iter 120 25336594 = 1 ∧ iter 88 228029345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25336594 ↔ P 228029345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 25336594 = iter 119 228029345 := by
  decide +kernel
/-- Cell 5 at j = 1374: u = 3 + 1374*64 = 87939, B = 50652946, arrivals 105/121. -/
theorem cell5_arrivals :
    iter 105 50652946 = 1 ∧ iter 121 455876513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50652946 ↔ P 455876513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 50652946 = iter 120 455876513 := by
  decide +kernel
/-- Cell 6 at j = 1374: u = 99 + 1374*128 = 175971, B = 101359378, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 101359378 = 1 ∧ iter 179 912234401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101359378 ↔ P 912234401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 6857219. -/
theorem cell6_meet : iter 34 101359378 = iter 34 912234401 := by
  decide +kernel
/-- Cell 7 at j = 1374: u = 35 + 1374*256 = 351779, B = 202624786, arrivals 91/272. -/
theorem cell7_arrivals :
    iter 91 202624786 = 1 ∧ iter 272 1823623073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202624786 ↔ P 1823623073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 202624786 ≠ iter k 1823623073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1374: u = 419 + 1374*512 = 703907, B = 405450514, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 405450514 = 1 ∧ iter 162 3649054625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405450514 ↔ P 3649054625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 45664688. -/
theorem cell8_meet : iter 19 405450514 = iter 19 3649054625 := by
  decide +kernel
/-- Cell 9 at j = 1374: u = 675 + 1374*1024 = 1407651, B = 810807058, arrivals 117/190. -/
theorem cell9_arrivals :
    iter 117 810807058 = 1 ∧ iter 190 7297263521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810807058 ↔ P 7297263521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 810807058 ≠ iter k 7297263521 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1374: u = 163 + 1374*2048 = 2814115, B = 1620930322, arrivals 126/183. -/
theorem cell10_arrivals :
    iter 126 1620930322 = 1 ∧ iter 183 14588372897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1620930322 ↔ P 14588372897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1620930322 ≠ iter k 14588372897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1374: u = 1187 + 1374*4096 = 5629091, B = 3242356498, arrivals 111/111. -/
theorem cell11_arrivals :
    iter 111 3242356498 = 1 ∧ iter 111 29181208481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3242356498 ↔ P 29181208481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 25676507. -/
theorem cell11_meet : iter 26 3242356498 = iter 26 29181208481 := by
  decide +kernel
/-- Cell 12 at j = 1374: u = 7331 + 1374*8192 = 11263139, B = 6487568146, arrivals 82/128. -/
theorem cell12_arrivals :
    iter 82 6487568146 = 1 ∧ iter 128 58388113313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6487568146 ↔ P 58388113313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 2. -/
theorem cell12_meet : iter 127 6487568146 = iter 127 58388113313 := by
  decide +kernel
/-- Cell 13 at j = 1374: u = 3235 + 1374*16384 = 22514851, B = 12968554258, arrivals 213/167. -/
theorem cell13_arrivals :
    iter 213 12968554258 = 1 ∧ iter 167 116716988321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12968554258 ↔ P 116716988321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 212, value 2. -/
theorem cell13_meet : iter 212 12968554258 = iter 212 116716988321 := by
  decide +kernel
/-- Cell 14 at j = 1374: u = 11427 + 1374*32768 = 45034659, B = 25939963666, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 25939963666 = 1 ∧ iter 160 233459672993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25939963666 ↔ P 233459672993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 13710188. -/
theorem cell14_meet : iter 41 25939963666 = iter 41 233459672993 := by
  decide +kernel
/-- Cell 16 at j = 1374: u = 27811 + 1374*131072 = 180120739, B = 103749545746, arrivals 132/189. -/
theorem cell16_arrivals :
    iter 132 103749545746 = 1 ∧ iter 189 933745911713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103749545746 ↔ P 933745911713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 103749545746 ≠ iter k 933745911713 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1374: u = 224419 + 1374*262144 = 360410275, B = 207596318482, arrivals 117/133. -/
theorem cell17_arrivals :
    iter 117 207596318482 = 1 ∧ iter 133 1868366866337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207596318482 ↔ P 1868366866337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 132, value 2. -/
theorem cell17_meet : iter 132 207596318482 = iter 132 1868366866337 := by
  decide +kernel
/-- Cell 18 at j = 1374: u = 93347 + 1374*524288 = 720465059, B = 414987874066, arrivals 191/191. -/
theorem cell18_arrivals :
    iter 191 414987874066 = 1 ∧ iter 191 3734890866593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414987874066 ↔ P 3734890866593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 20. -/
theorem cell18_meet : iter 185 414987874066 = iter 185 3734890866593 := by
  decide +kernel
/-- Cell 28 at j = 1374: u = 409824419 + 1374*452984832 = 622810983587, B = 358739126546194, arrivals 234/280. -/
theorem cell28_arrivals :
    iter 234 358739126546194 = 1 ∧ iter 280 3228652138915745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358739126546194 ↔ P 3228652138915745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 279, value 2. -/
theorem cell28_meet : iter 279 358739126546194 = iter 279 3228652138915745 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1374: [0, 2, 7, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1582930 ≠ iter k 14246369 ∧
    iter k 6335506 ≠ iter k 57019553 ∧
    iter k 202624786 ≠ iter k 1823623073 ∧
    iter k 810807058 ≠ iter k 7297263521 ∧
    iter k 1620930322 ≠ iter k 14588372897 ∧
    iter k 103749545746 ≠ iter k 933745911713 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1374
