set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2191.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2191, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2191 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2191.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2191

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










/-- Cell 0 at j = 2191: u = 0 + 2191*2 = 4382, B = 2524114, arrivals 161/77. -/
theorem cell0_arrivals :
    iter 161 2524114 = 1 ∧ iter 77 22717025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2524114 ↔ P 22717025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2524114 = iter 160 22717025 := by
  decide +kernel
/-- Cell 1 at j = 2191: u = 1 + 2191*4 = 8765, B = 5048722, arrivals 51/143. -/
theorem cell1_arrivals :
    iter 51 5048722 = 1 ∧ iter 143 45438497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5048722 ↔ P 45438497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 142, value 2. -/
theorem cell1_meet : iter 142 5048722 = iter 142 45438497 := by
  decide +kernel
/-- Cell 2 at j = 2191: u = 7 + 2191*8 = 17535, B = 10100242, arrivals 98/74. -/
theorem cell2_arrivals :
    iter 98 10100242 = 1 ∧ iter 74 90902177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10100242 ↔ P 90902177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 10100242 = iter 97 90902177 := by
  decide +kernel
/-- Cell 3 at j = 2191: u = 11 + 2191*16 = 35067, B = 20198674, arrivals 145/202. -/
theorem cell3_arrivals :
    iter 145 20198674 = 1 ∧ iter 202 181788065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20198674 ↔ P 181788065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20198674 ≠ iter k 181788065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2191: u = 19 + 2191*32 = 70131, B = 40395538, arrivals 54/111. -/
theorem cell4_arrivals :
    iter 54 40395538 = 1 ∧ iter 111 363559841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40395538 ↔ P 363559841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40395538 ≠ iter k 363559841 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2191: u = 3 + 2191*64 = 140227, B = 80770834, arrivals 77/166. -/
theorem cell5_arrivals :
    iter 77 80770834 = 1 ∧ iter 166 726937505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80770834 ↔ P 726937505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 80770834 ≠ iter k 726937505 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2191: u = 99 + 2191*128 = 280547, B = 161595154, arrivals 83/110. -/
theorem cell6_arrivals :
    iter 83 161595154 = 1 ∧ iter 110 1454356385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161595154 ↔ P 1454356385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 161595154 ≠ iter k 1454356385 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2191: u = 35 + 2191*256 = 560931, B = 323096338, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 323096338 = 1 ∧ iter 168 2907867041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323096338 ↔ P 2907867041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 72778763. -/
theorem cell7_meet : iter 18 323096338 = iter 18 2907867041 := by
  decide +kernel
/-- Cell 8 at j = 2191: u = 419 + 2191*512 = 1122211, B = 646393618, arrivals 253/80. -/
theorem cell8_arrivals :
    iter 253 646393618 = 1 ∧ iter 80 5817542561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646393618 ↔ P 5817542561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 646393618 ≠ iter k 5817542561 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2191: u = 675 + 2191*1024 = 2244259, B = 1292693266, arrivals 162/116. -/
theorem cell9_arrivals :
    iter 162 1292693266 = 1 ∧ iter 116 11634239393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1292693266 ↔ P 11634239393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1292693266 = iter 161 11634239393 := by
  decide +kernel
/-- Cell 10 at j = 2191: u = 163 + 2191*2048 = 4487331, B = 2584702738, arrivals 106/144. -/
theorem cell10_arrivals :
    iter 106 2584702738 = 1 ∧ iter 144 23262324641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2584702738 ↔ P 23262324641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2584702738 = iter 143 23262324641 := by
  decide +kernel
/-- Cell 11 at j = 2191: u = 1187 + 2191*4096 = 8975523, B = 5169901330, arrivals 83/191. -/
theorem cell11_arrivals :
    iter 83 5169901330 = 1 ∧ iter 191 46529111969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5169901330 ↔ P 46529111969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 5169901330 = iter 190 46529111969 := by
  decide +kernel
/-- Cell 12 at j = 2191: u = 7331 + 2191*8192 = 17956003, B = 10342657810, arrivals 84/168. -/
theorem cell12_arrivals :
    iter 84 10342657810 = 1 ∧ iter 168 93083920289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10342657810 ↔ P 93083920289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 10342657810 = iter 167 93083920289 := by
  decide +kernel
/-- Cell 13 at j = 2191: u = 3235 + 2191*16384 = 35900579, B = 20678733586, arrivals 101/166. -/
theorem cell13_arrivals :
    iter 101 20678733586 = 1 ∧ iter 166 186108602273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20678733586 ↔ P 186108602273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20678733586 ≠ iter k 186108602273 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2191: u = 11427 + 2191*32768 = 71806115, B = 41360322322, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 41360322322 = 1 ∧ iter 186 372242900897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41360322322 ↔ P 372242900897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 20. -/
theorem cell14_meet : iter 180 41360322322 = iter 180 372242900897 := by
  decide +kernel
/-- Cell 16 at j = 2191: u = 27811 + 2191*131072 = 287206563, B = 165430980370, arrivals 104/104. -/
theorem cell16_arrivals :
    iter 104 165430980370 = 1 ∧ iter 104 1488878823329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165430980370 ↔ P 1488878823329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 10820. -/
theorem cell16_meet : iter 73 165430980370 = iter 73 1488878823329 := by
  decide +kernel
/-- Cell 17 at j = 2191: u = 224419 + 2191*262144 = 574581923, B = 330959187730, arrivals 170/262. -/
theorem cell17_arrivals :
    iter 170 330959187730 = 1 ∧ iter 262 2978632689569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330959187730 ↔ P 2978632689569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 261, value 2. -/
theorem cell17_meet : iter 261 330959187730 = iter 261 2978632689569 := by
  decide +kernel
/-- Cell 18 at j = 2191: u = 93347 + 2191*524288 = 1148808355, B = 661713612562, arrivals 152/244. -/
theorem cell18_arrivals :
    iter 152 661713612562 = 1 ∧ iter 244 5955422513057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661713612562 ↔ P 5955422513057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 243, value 2. -/
theorem cell18_meet : iter 243 661713612562 = iter 243 5955422513057 := by
  decide +kernel
/-- Cell 28 at j = 2191: u = 409824419 + 2191*452984832 = 992899591331, B = 571910164606738, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 571910164606738 = 1 ∧ iter 179 5147191481460641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571910164606738 ↔ P 5147191481460641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 109, value 5693294. -/
theorem cell28_meet : iter 109 571910164606738 = iter 109 5147191481460641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2191: [3, 4, 5, 6, 8, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20198674 ≠ iter k 181788065 ∧
    iter k 40395538 ≠ iter k 363559841 ∧
    iter k 80770834 ≠ iter k 726937505 ∧
    iter k 161595154 ≠ iter k 1454356385 ∧
    iter k 646393618 ≠ iter k 5817542561 ∧
    iter k 20678733586 ≠ iter k 186108602273 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2191
