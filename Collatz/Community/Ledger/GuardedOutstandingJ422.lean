set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 422.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 422, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 422 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 422.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ422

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










/-- Cell 0 at j = 422: u = 0 + 422*2 = 844, B = 486226, arrivals 114/138. -/
theorem cell0_arrivals :
    iter 114 486226 = 1 ∧ iter 138 4376033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486226 ↔ P 4376033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 486226 = iter 137 4376033 := by
  decide +kernel
/-- Cell 1 at j = 422: u = 1 + 422*4 = 1689, B = 972946, arrivals 120/112. -/
theorem cell1_arrivals :
    iter 120 972946 = 1 ∧ iter 112 8756513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972946 ↔ P 8756513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 972946 = iter 119 8756513 := by
  decide +kernel
/-- Cell 2 at j = 422: u = 7 + 422*8 = 3383, B = 1948690, arrivals 67/121. -/
theorem cell2_arrivals :
    iter 67 1948690 = 1 ∧ iter 121 17538209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1948690 ↔ P 17538209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 1948690 = iter 120 17538209 := by
  decide +kernel
/-- Cell 3 at j = 422: u = 11 + 422*16 = 6763, B = 3895570, arrivals 68/106. -/
theorem cell3_arrivals :
    iter 68 3895570 = 1 ∧ iter 106 35060129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3895570 ↔ P 35060129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 3895570 = iter 105 35060129 := by
  decide +kernel
/-- Cell 4 at j = 422: u = 19 + 422*32 = 13523, B = 7789330, arrivals 66/134. -/
theorem cell4_arrivals :
    iter 66 7789330 = 1 ∧ iter 134 70103969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7789330 ↔ P 70103969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 133, value 2. -/
theorem cell4_meet : iter 133 7789330 = iter 133 70103969 := by
  decide +kernel
/-- Cell 5 at j = 422: u = 3 + 422*64 = 27011, B = 15558418, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 15558418 = 1 ∧ iter 119 140025761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15558418 ↔ P 140025761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 2957006. -/
theorem cell5_meet : iter 23 15558418 = iter 23 140025761 := by
  decide +kernel
/-- Cell 6 at j = 422: u = 99 + 422*128 = 54115, B = 31170322, arrivals 79/109. -/
theorem cell6_arrivals :
    iter 79 31170322 = 1 ∧ iter 109 280532897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31170322 ↔ P 280532897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 2. -/
theorem cell6_meet : iter 108 31170322 = iter 108 280532897 := by
  decide +kernel
/-- Cell 7 at j = 422: u = 35 + 422*256 = 108067, B = 62246674, arrivals 164/126. -/
theorem cell7_arrivals :
    iter 164 62246674 = 1 ∧ iter 126 560220065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62246674 ↔ P 560220065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 62246674 = iter 163 560220065 := by
  decide +kernel
/-- Cell 8 at j = 422: u = 419 + 422*512 = 216483, B = 124694290, arrivals 138/119. -/
theorem cell8_arrivals :
    iter 138 124694290 = 1 ∧ iter 119 1122248609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124694290 ↔ P 1122248609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 124694290 ≠ iter k 1122248609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 422: u = 675 + 422*1024 = 432803, B = 249294610, arrivals 82/239. -/
theorem cell9_arrivals :
    iter 82 249294610 = 1 ∧ iter 239 2243651489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249294610 ↔ P 2243651489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 249294610 ≠ iter k 2243651489 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 422: u = 163 + 422*2048 = 864419, B = 497905426, arrivals 140/167. -/
theorem cell10_arrivals :
    iter 140 497905426 = 1 ∧ iter 167 4481148833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497905426 ↔ P 4481148833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 497905426 ≠ iter k 4481148833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 422: u = 1187 + 422*4096 = 1729699, B = 996306706, arrivals 195/214. -/
theorem cell11_arrivals :
    iter 195 996306706 = 1 ∧ iter 214 8966760353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996306706 ↔ P 8966760353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 996306706 ≠ iter k 8966760353 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 422: u = 7331 + 422*8192 = 3464355, B = 1995468562, arrivals 142/158. -/
theorem cell12_arrivals :
    iter 142 1995468562 = 1 ∧ iter 158 17959217057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1995468562 ↔ P 17959217057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 1995468562 = iter 157 17959217057 := by
  decide +kernel
/-- Cell 13 at j = 422: u = 3235 + 422*16384 = 6917283, B = 3984355090, arrivals 151/216. -/
theorem cell13_arrivals :
    iter 151 3984355090 = 1 ∧ iter 216 35859195809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3984355090 ↔ P 35859195809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3984355090 ≠ iter k 35859195809 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 422: u = 11427 + 422*32768 = 13839523, B = 7971565330, arrivals 212/128. -/
theorem cell14_arrivals :
    iter 212 7971565330 = 1 ∧ iter 128 71744087969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7971565330 ↔ P 71744087969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 7971565330 = iter 211 71744087969 := by
  decide +kernel
/-- Cell 16 at j = 422: u = 27811 + 422*131072 = 55340195, B = 31875952402, arrivals 81/81. -/
theorem cell16_arrivals :
    iter 81 31875952402 = 1 ∧ iter 81 286883571617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31875952402 ↔ P 286883571617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 26623316. -/
theorem cell16_meet : iter 34 31875952402 = iter 34 286883571617 := by
  decide +kernel
/-- Cell 17 at j = 422: u = 224419 + 422*262144 = 110849187, B = 63849131794, arrivals 90/163. -/
theorem cell17_arrivals :
    iter 90 63849131794 = 1 ∧ iter 163 574642186145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63849131794 ↔ P 574642186145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 63849131794 ≠ iter k 574642186145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 422: u = 93347 + 422*524288 = 221342883, B = 127493500690, arrivals 156/137. -/
theorem cell18_arrivals :
    iter 156 127493500690 = 1 ∧ iter 137 1147441506209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127493500690 ↔ P 1147441506209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 127493500690 ≠ iter k 1147441506209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 422: u = 409824419 + 422*452984832 = 191569423523, B = 110343987949330, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 110343987949330 = 1 ∧ iter 245 993095891543969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110343987949330 ↔ P 993095891543969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 137, value 385241789. -/
theorem cell28_meet : iter 137 110343987949330 = iter 137 993095891543969 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 422: [8, 9, 10, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 124694290 ≠ iter k 1122248609 ∧
    iter k 249294610 ≠ iter k 2243651489 ∧
    iter k 497905426 ≠ iter k 4481148833 ∧
    iter k 996306706 ≠ iter k 8966760353 ∧
    iter k 3984355090 ≠ iter k 35859195809 ∧
    iter k 63849131794 ≠ iter k 574642186145 ∧
    iter k 127493500690 ≠ iter k 1147441506209 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ422
