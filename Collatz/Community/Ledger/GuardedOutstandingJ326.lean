set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 326.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 326, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 326 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 326.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ326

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










/-- Cell 0 at j = 326: u = 0 + 326*2 = 652, B = 375634, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 375634 = 1 ∧ iter 117 3380705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375634 ↔ P 3380705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 23798. -/
theorem cell0_meet : iter 23 375634 = iter 23 3380705 := by
  decide +kernel
/-- Cell 1 at j = 326: u = 1 + 326*4 = 1305, B = 751762, arrivals 75/91. -/
theorem cell1_arrivals :
    iter 75 751762 = 1 ∧ iter 91 6765857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751762 ↔ P 6765857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 751762 = iter 90 6765857 := by
  decide +kernel
/-- Cell 2 at j = 326: u = 7 + 326*8 = 2615, B = 1506322, arrivals 92/108. -/
theorem cell2_arrivals :
    iter 92 1506322 = 1 ∧ iter 108 13556897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1506322 ↔ P 13556897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 1506322 = iter 107 13556897 := by
  decide +kernel
/-- Cell 3 at j = 326: u = 11 + 326*16 = 5227, B = 3010834, arrivals 185/128. -/
theorem cell3_arrivals :
    iter 185 3010834 = 1 ∧ iter 128 27097505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3010834 ↔ P 27097505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3010834 ≠ iter k 27097505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 326: u = 19 + 326*32 = 10451, B = 6019858, arrivals 91/94. -/
theorem cell4_arrivals :
    iter 91 6019858 = 1 ∧ iter 94 54178721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6019858 ↔ P 54178721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6019858 ≠ iter k 54178721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 326: u = 3 + 326*64 = 20867, B = 12019474, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 12019474 = 1 ∧ iter 111 108175265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12019474 ↔ P 108175265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 1142201. -/
theorem cell5_meet : iter 24 12019474 = iter 24 108175265 := by
  decide +kernel
/-- Cell 6 at j = 326: u = 99 + 326*128 = 41827, B = 24092434, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 24092434 = 1 ∧ iter 131 216831905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24092434 ↔ P 216831905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 5447. -/
theorem cell6_meet : iter 66 24092434 = iter 66 216831905 := by
  decide +kernel
/-- Cell 7 at j = 326: u = 35 + 326*256 = 83491, B = 48090898, arrivals 170/67. -/
theorem cell7_arrivals :
    iter 170 48090898 = 1 ∧ iter 67 432818081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48090898 ↔ P 432818081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 48090898 ≠ iter k 432818081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 326: u = 419 + 326*512 = 167331, B = 96382738, arrivals 190/68. -/
theorem cell8_arrivals :
    iter 190 96382738 = 1 ∧ iter 68 867444641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96382738 ↔ P 867444641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 96382738 = iter 189 867444641 := by
  decide +kernel
/-- Cell 9 at j = 326: u = 675 + 326*1024 = 334499, B = 192671506, arrivals 115/172. -/
theorem cell9_arrivals :
    iter 115 192671506 = 1 ∧ iter 172 1734043553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192671506 ↔ P 1734043553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 192671506 ≠ iter k 1734043553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 326: u = 163 + 326*2048 = 667811, B = 384659218, arrivals 100/154. -/
theorem cell10_arrivals :
    iter 100 384659218 = 1 ∧ iter 154 3461932961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384659218 ↔ P 3461932961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 384659218 = iter 153 3461932961 := by
  decide +kernel
/-- Cell 11 at j = 326: u = 1187 + 326*4096 = 1336483, B = 769814290, arrivals 117/174. -/
theorem cell11_arrivals :
    iter 117 769814290 = 1 ∧ iter 174 6928328609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769814290 ↔ P 6928328609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 769814290 ≠ iter k 6928328609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 326: u = 7331 + 326*8192 = 2677923, B = 1542483730, arrivals 175/118. -/
theorem cell12_arrivals :
    iter 175 1542483730 = 1 ∧ iter 118 13882353569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1542483730 ↔ P 13882353569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1542483730 ≠ iter k 13882353569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 326: u = 3235 + 326*16384 = 5344419, B = 3078385426, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 3078385426 = 1 ∧ iter 187 27705468833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3078385426 ↔ P 27705468833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 62, value 412310. -/
theorem cell13_meet : iter 62 3078385426 = iter 62 27705468833 := by
  decide +kernel
/-- Cell 14 at j = 326: u = 11427 + 326*32768 = 10693795, B = 6159626002, arrivals 196/158. -/
theorem cell14_arrivals :
    iter 196 6159626002 = 1 ∧ iter 158 55436634017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6159626002 ↔ P 55436634017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 6159626002 = iter 195 55436634017 := by
  decide +kernel
/-- Cell 16 at j = 326: u = 27811 + 326*131072 = 42757283, B = 24628195090, arrivals 179/187. -/
theorem cell16_arrivals :
    iter 179 24628195090 = 1 ∧ iter 187 221653755809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24628195090 ↔ P 221653755809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 24628195090 = iter 186 221653755809 := by
  decide +kernel
/-- Cell 17 at j = 326: u = 224419 + 326*262144 = 85683363, B = 49353617170, arrivals 180/161. -/
theorem cell17_arrivals :
    iter 180 49353617170 = 1 ∧ iter 161 444182554529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49353617170 ↔ P 444182554529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 49353617170 ≠ iter k 444182554529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 326: u = 93347 + 326*524288 = 171011235, B = 98502471442, arrivals 219/181. -/
theorem cell18_arrivals :
    iter 219 98502471442 = 1 ∧ iter 181 886522242977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98502471442 ↔ P 886522242977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 98502471442 = iter 218 886522242977 := by
  decide +kernel
/-- Cell 28 at j = 326: u = 409824419 + 326*452984832 = 148082879651, B = 85295738679058, arrivals 178/270. -/
theorem cell28_arrivals :
    iter 178 85295738679058 = 1 ∧ iter 270 767661648111521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85295738679058 ↔ P 767661648111521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 85295738679058 = iter 269 767661648111521 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 326: [3, 4, 7, 9, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3010834 ≠ iter k 27097505 ∧
    iter k 6019858 ≠ iter k 54178721 ∧
    iter k 48090898 ≠ iter k 432818081 ∧
    iter k 192671506 ≠ iter k 1734043553 ∧
    iter k 769814290 ≠ iter k 6928328609 ∧
    iter k 1542483730 ≠ iter k 13882353569 ∧
    iter k 49353617170 ≠ iter k 444182554529 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ326
