set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3243.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3243, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3243 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3243.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3243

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










/-- Cell 0 at j = 3243: u = 0 + 3243*2 = 6486, B = 3736018, arrivals 90/198. -/
theorem cell0_arrivals :
    iter 90 3736018 = 1 ∧ iter 198 33624161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3736018 ↔ P 33624161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 197, value 2. -/
theorem cell0_meet : iter 197 3736018 = iter 197 33624161 := by
  decide +kernel
/-- Cell 1 at j = 3243: u = 1 + 3243*4 = 12973, B = 7472530, arrivals 77/115. -/
theorem cell1_arrivals :
    iter 77 7472530 = 1 ∧ iter 115 67252769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7472530 ↔ P 67252769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7472530 = iter 114 67252769 := by
  decide +kernel
/-- Cell 2 at j = 3243: u = 7 + 3243*8 = 25951, B = 14947858, arrivals 108/70. -/
theorem cell2_arrivals :
    iter 108 14947858 = 1 ∧ iter 70 134530721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14947858 ↔ P 134530721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 14947858 = iter 107 134530721 := by
  decide +kernel
/-- Cell 3 at j = 3243: u = 11 + 3243*16 = 51899, B = 29893906, arrivals 93/182. -/
theorem cell3_arrivals :
    iter 93 29893906 = 1 ∧ iter 182 269045153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29893906 ↔ P 269045153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29893906 ≠ iter k 269045153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3243: u = 19 + 3243*32 = 103795, B = 59786002, arrivals 118/194. -/
theorem cell4_arrivals :
    iter 118 59786002 = 1 ∧ iter 194 538074017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59786002 ↔ P 538074017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 59786002 = iter 193 538074017 := by
  decide +kernel
/-- Cell 5 at j = 3243: u = 3 + 3243*64 = 207555, B = 119551762, arrivals 184/119. -/
theorem cell5_arrivals :
    iter 184 119551762 = 1 ∧ iter 119 1075965857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119551762 ↔ P 1075965857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 119551762 ≠ iter k 1075965857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3243: u = 99 + 3243*128 = 415203, B = 239157010, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 239157010 = 1 ∧ iter 128 2152413089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239157010 ↔ P 2152413089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 7678982. -/
theorem cell6_meet : iter 43 239157010 = iter 43 2152413089 := by
  decide +kernel
/-- Cell 7 at j = 3243: u = 35 + 3243*256 = 830243, B = 478220050, arrivals 224/224. -/
theorem cell7_arrivals :
    iter 224 478220050 = 1 ∧ iter 224 4303980449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478220050 ↔ P 4303980449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 242372270. -/
theorem cell7_meet : iter 20 478220050 = iter 20 4303980449 := by
  decide +kernel
/-- Cell 8 at j = 3243: u = 419 + 3243*512 = 1660835, B = 956641042, arrivals 76/98. -/
theorem cell8_arrivals :
    iter 76 956641042 = 1 ∧ iter 98 8609769377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956641042 ↔ P 8609769377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 97, value 2. -/
theorem cell8_meet : iter 97 956641042 = iter 97 8609769377 := by
  decide +kernel
/-- Cell 9 at j = 3243: u = 675 + 3243*1024 = 3321507, B = 1913188114, arrivals 77/183. -/
theorem cell9_arrivals :
    iter 77 1913188114 = 1 ∧ iter 183 17218693025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1913188114 ↔ P 17218693025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1913188114 = iter 182 17218693025 := by
  decide +kernel
/-- Cell 10 at j = 3243: u = 163 + 3243*2048 = 6641827, B = 3825692434, arrivals 227/116. -/
theorem cell10_arrivals :
    iter 227 3825692434 = 1 ∧ iter 116 34431231905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3825692434 ↔ P 34431231905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3825692434 ≠ iter k 34431231905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3243: u = 1187 + 3243*4096 = 13284515, B = 7651880722, arrivals 217/125. -/
theorem cell11_arrivals :
    iter 217 7651880722 = 1 ∧ iter 125 68866926497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7651880722 ↔ P 68866926497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 7651880722 = iter 216 68866926497 := by
  decide +kernel
/-- Cell 12 at j = 3243: u = 7331 + 3243*8192 = 26573987, B = 15306616594, arrivals 80/134. -/
theorem cell12_arrivals :
    iter 80 15306616594 = 1 ∧ iter 134 137759549345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15306616594 ↔ P 137759549345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 15306616594 = iter 133 137759549345 := by
  decide +kernel
/-- Cell 13 at j = 3243: u = 3235 + 3243*16384 = 53136547, B = 30606651154, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 30606651154 = 1 ∧ iter 187 275459860385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30606651154 ↔ P 275459860385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 117, value 632510. -/
theorem cell13_meet : iter 117 30606651154 = iter 117 275459860385 := by
  decide +kernel
/-- Cell 14 at j = 3243: u = 11427 + 3243*32768 = 106278051, B = 61216157458, arrivals 120/220. -/
theorem cell14_arrivals :
    iter 120 61216157458 = 1 ∧ iter 220 550945417121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61216157458 ↔ P 550945417121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 61216157458 = iter 219 550945417121 := by
  decide +kernel
/-- Cell 16 at j = 3243: u = 27811 + 3243*131072 = 425094307, B = 244854320914, arrivals 111/260. -/
theorem cell16_arrivals :
    iter 111 244854320914 = 1 ∧ iter 260 2203688888225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244854320914 ↔ P 2203688888225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 244854320914 ≠ iter k 2203688888225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3243: u = 224419 + 3243*262144 = 850357411, B = 489805868818, arrivals 107/139. -/
theorem cell17_arrivals :
    iter 107 489805868818 = 1 ∧ iter 139 4408252819361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489805868818 ↔ P 4408252819361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 489805868818 = iter 138 4408252819361 := by
  decide +kernel
/-- Cell 18 at j = 3243: u = 93347 + 3243*524288 = 1700359331, B = 979406974738, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 979406974738 = 1 ∧ iter 192 8814662772641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979406974738 ↔ P 8814662772641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 106, value 701993. -/
theorem cell18_meet : iter 106 979406974738 = iter 106 8814662772641 := by
  decide +kernel
/-- Cell 28 at j = 3243: u = 409824419 + 3243*452984832 = 1469439634595, B = 846397229526802, arrivals 145/286. -/
theorem cell28_arrivals :
    iter 145 846397229526802 = 1 ∧ iter 286 7617575065741217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846397229526802 ↔ P 7617575065741217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 846397229526802 ≠ iter k 7617575065741217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3243: [3, 5, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29893906 ≠ iter k 269045153 ∧
    iter k 119551762 ≠ iter k 1075965857 ∧
    iter k 3825692434 ≠ iter k 34431231905 ∧
    iter k 244854320914 ≠ iter k 2203688888225 ∧
    iter k 846397229526802 ≠ iter k 7617575065741217 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3243
