set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 472.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 472, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 472 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 472.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ472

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










/-- Cell 0 at j = 472: u = 0 + 472*2 = 944, B = 543826, arrivals 116/97. -/
theorem cell0_arrivals :
    iter 116 543826 = 1 ∧ iter 97 4894433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543826 ↔ P 4894433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 543826 ≠ iter k 4894433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 472: u = 1 + 472*4 = 1889, B = 1088146, arrivals 136/136. -/
theorem cell1_arrivals :
    iter 136 1088146 = 1 ∧ iter 136 9793313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088146 ↔ P 9793313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 20. -/
theorem cell1_meet : iter 130 1088146 = iter 130 9793313 := by
  decide +kernel
/-- Cell 2 at j = 472: u = 7 + 472*8 = 3783, B = 2179090, arrivals 137/175. -/
theorem cell2_arrivals :
    iter 137 2179090 = 1 ∧ iter 175 19611809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2179090 ↔ P 19611809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 2179090 = iter 174 19611809 := by
  decide +kernel
/-- Cell 3 at j = 472: u = 11 + 472*16 = 7563, B = 4356370, arrivals 198/138. -/
theorem cell3_arrivals :
    iter 198 4356370 = 1 ∧ iter 138 39207329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4356370 ↔ P 39207329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 4356370 = iter 197 39207329 := by
  decide +kernel
/-- Cell 4 at j = 472: u = 19 + 472*32 = 15123, B = 8710930, arrivals 82/85. -/
theorem cell4_arrivals :
    iter 82 8710930 = 1 ∧ iter 85 78398369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8710930 ↔ P 78398369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8710930 ≠ iter k 78398369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 472: u = 3 + 472*64 = 30211, B = 17401618, arrivals 121/102. -/
theorem cell5_arrivals :
    iter 121 17401618 = 1 ∧ iter 102 156614561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17401618 ↔ P 156614561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17401618 ≠ iter k 156614561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 472: u = 99 + 472*128 = 60515, B = 34856722, arrivals 84/84. -/
theorem cell6_arrivals :
    iter 84 34856722 = 1 ∧ iter 84 313710497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34856722 ↔ P 313710497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 828101. -/
theorem cell6_meet : iter 26 34856722 = iter 26 313710497 := by
  decide +kernel
/-- Cell 7 at j = 472: u = 35 + 472*256 = 120867, B = 69619474, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 69619474 = 1 ∧ iter 180 626575265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69619474 ↔ P 626575265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6969809. -/
theorem cell7_meet : iter 16 69619474 = iter 16 626575265 := by
  decide +kernel
/-- Cell 8 at j = 472: u = 419 + 472*512 = 242083, B = 139439890, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 139439890 = 1 ∧ iter 124 1254959009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139439890 ↔ P 1254959009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 10469801. -/
theorem cell8_meet : iter 18 139439890 = iter 18 1254959009 := by
  decide +kernel
/-- Cell 9 at j = 472: u = 675 + 472*1024 = 484003, B = 278785810, arrivals 144/125. -/
theorem cell9_arrivals :
    iter 144 278785810 = 1 ∧ iter 125 2509072289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278785810 ↔ P 2509072289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 278785810 ≠ iter k 2509072289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 472: u = 163 + 472*2048 = 966819, B = 556887826, arrivals 88/107. -/
theorem cell10_arrivals :
    iter 88 556887826 = 1 ∧ iter 107 5011990433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556887826 ↔ P 5011990433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 556887826 ≠ iter k 5011990433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 472: u = 1187 + 472*4096 = 1934499, B = 1114271506, arrivals 146/230. -/
theorem cell11_arrivals :
    iter 146 1114271506 = 1 ∧ iter 230 10028443553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114271506 ↔ P 10028443553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 229, value 2. -/
theorem cell11_meet : iter 229 1114271506 = iter 229 10028443553 := by
  decide +kernel
/-- Cell 12 at j = 472: u = 7331 + 472*8192 = 3873955, B = 2231398162, arrivals 82/155. -/
theorem cell12_arrivals :
    iter 82 2231398162 = 1 ∧ iter 155 20082583457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2231398162 ↔ P 20082583457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2231398162 ≠ iter k 20082583457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 472: u = 3235 + 472*16384 = 7736483, B = 4456214290, arrivals 94/94. -/
theorem cell13_arrivals :
    iter 94 4456214290 = 1 ∧ iter 94 40105928609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4456214290 ↔ P 40105928609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 209594. -/
theorem cell13_meet : iter 54 4456214290 = iter 54 40105928609 := by
  decide +kernel
/-- Cell 14 at j = 472: u = 11427 + 472*32768 = 15477923, B = 8915283730, arrivals 130/206. -/
theorem cell14_arrivals :
    iter 130 8915283730 = 1 ∧ iter 206 80237553569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8915283730 ↔ P 80237553569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 8915283730 = iter 205 80237553569 := by
  decide +kernel
/-- Cell 16 at j = 472: u = 27811 + 472*131072 = 61893795, B = 35650826002, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 35650826002 = 1 ∧ iter 208 320857434017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35650826002 ↔ P 320857434017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 226112654. -/
theorem cell16_meet : iter 39 35650826002 = iter 39 320857434017 := by
  decide +kernel
/-- Cell 17 at j = 472: u = 224419 + 472*262144 = 123956387, B = 71398878994, arrivals 160/171. -/
theorem cell17_arrivals :
    iter 160 71398878994 = 1 ∧ iter 171 642589910945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71398878994 ↔ P 642589910945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 71398878994 ≠ iter k 642589910945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 472: u = 93347 + 472*524288 = 247557283, B = 142592995090, arrivals 218/145. -/
theorem cell18_arrivals :
    iter 218 142592995090 = 1 ∧ iter 145 1283336955809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142592995090 ↔ P 1283336955809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 142592995090 ≠ iter k 1283336955809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 472: u = 409824419 + 472*452984832 = 214218665123, B = 123389951110930, arrivals 196/234. -/
theorem cell28_arrivals :
    iter 196 123389951110930 = 1 ∧ iter 234 1110509559998369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123389951110930 ↔ P 1110509559998369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 123389951110930 = iter 233 1110509559998369 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 472: [0, 4, 5, 9, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 543826 ≠ iter k 4894433 ∧
    iter k 8710930 ≠ iter k 78398369 ∧
    iter k 17401618 ≠ iter k 156614561 ∧
    iter k 278785810 ≠ iter k 2509072289 ∧
    iter k 556887826 ≠ iter k 5011990433 ∧
    iter k 2231398162 ≠ iter k 20082583457 ∧
    iter k 71398878994 ≠ iter k 642589910945 ∧
    iter k 142592995090 ≠ iter k 1283336955809 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ472
