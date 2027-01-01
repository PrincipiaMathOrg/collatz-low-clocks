set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2900.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2900, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2900 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2900.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2900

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










/-- Cell 0 at j = 2900: u = 0 + 2900*2 = 5800, B = 3340882, arrivals 125/201. -/
theorem cell0_arrivals :
    iter 125 3340882 = 1 ∧ iter 201 30067937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3340882 ↔ P 30067937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 3340882 = iter 200 30067937 := by
  decide +kernel
/-- Cell 1 at j = 2900: u = 1 + 2900*4 = 11601, B = 6682258, arrivals 118/80. -/
theorem cell1_arrivals :
    iter 118 6682258 = 1 ∧ iter 80 60140321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6682258 ↔ P 60140321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6682258 = iter 117 60140321 := by
  decide +kernel
/-- Cell 2 at j = 2900: u = 7 + 2900*8 = 23207, B = 13367314, arrivals 108/81. -/
theorem cell2_arrivals :
    iter 108 13367314 = 1 ∧ iter 81 120305825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13367314 ↔ P 120305825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13367314 ≠ iter k 120305825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2900: u = 11 + 2900*16 = 46411, B = 26732818, arrivals 109/177. -/
theorem cell3_arrivals :
    iter 109 26732818 = 1 ∧ iter 177 240595361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26732818 ↔ P 240595361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 26732818 = iter 176 240595361 := by
  decide +kernel
/-- Cell 4 at j = 2900: u = 19 + 2900*32 = 92819, B = 53463826, arrivals 110/121. -/
theorem cell4_arrivals :
    iter 110 53463826 = 1 ∧ iter 121 481174433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53463826 ↔ P 481174433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53463826 ≠ iter k 481174433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2900: u = 3 + 2900*64 = 185603, B = 106907410, arrivals 206/111. -/
theorem cell5_arrivals :
    iter 206 106907410 = 1 ∧ iter 111 962166689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106907410 ↔ P 962166689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 106907410 ≠ iter k 962166689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2900: u = 99 + 2900*128 = 371299, B = 213868306, arrivals 142/169. -/
theorem cell6_arrivals :
    iter 142 213868306 = 1 ∧ iter 169 1924814753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213868306 ↔ P 1924814753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 213868306 ≠ iter k 1924814753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2900: u = 35 + 2900*256 = 742435, B = 427642642, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 427642642 = 1 ∧ iter 124 3848783777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427642642 ↔ P 3848783777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42812552. -/
theorem cell7_meet : iter 16 427642642 = iter 16 3848783777 := by
  decide +kernel
/-- Cell 8 at j = 2900: u = 419 + 2900*512 = 1485219, B = 855486226, arrivals 144/217. -/
theorem cell8_arrivals :
    iter 144 855486226 = 1 ∧ iter 217 7699376033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855486226 ↔ P 7699376033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 855486226 ≠ iter k 7699376033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2900: u = 675 + 2900*1024 = 2970275, B = 1710878482, arrivals 210/153. -/
theorem cell9_arrivals :
    iter 210 1710878482 = 1 ∧ iter 153 15397906337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1710878482 ↔ P 15397906337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1710878482 ≠ iter k 15397906337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2900: u = 163 + 2900*2048 = 5939363, B = 3421073170, arrivals 135/211. -/
theorem cell10_arrivals :
    iter 135 3421073170 = 1 ∧ iter 211 30789658529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3421073170 ↔ P 30789658529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3421073170 = iter 210 30789658529 := by
  decide +kernel
/-- Cell 11 at j = 2900: u = 1187 + 2900*4096 = 11879587, B = 6842642194, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6842642194 = 1 ∧ iter 174 61583779745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6842642194 ↔ P 61583779745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 198632. -/
theorem cell11_meet : iter 107 6842642194 = iter 107 61583779745 := by
  decide +kernel
/-- Cell 12 at j = 2900: u = 7331 + 2900*8192 = 23764131, B = 13688139538, arrivals 148/213. -/
theorem cell12_arrivals :
    iter 148 13688139538 = 1 ∧ iter 213 123193255841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13688139538 ↔ P 123193255841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13688139538 ≠ iter k 123193255841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2900: u = 3235 + 2900*16384 = 47516835, B = 27369697042, arrivals 190/138. -/
theorem cell13_arrivals :
    iter 190 27369697042 = 1 ∧ iter 138 246327273377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27369697042 ↔ P 246327273377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 27369697042 = iter 189 246327273377 := by
  decide +kernel
/-- Cell 14 at j = 2900: u = 11427 + 2900*32768 = 95038627, B = 54742249234, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 54742249234 = 1 ∧ iter 177 492680243105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54742249234 ↔ P 492680243105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 443. -/
theorem cell14_meet : iter 141 54742249234 = iter 141 492680243105 := by
  decide +kernel
/-- Cell 16 at j = 2900: u = 27811 + 2900*131072 = 380136611, B = 218958688018, arrivals 141/301. -/
theorem cell16_arrivals :
    iter 141 218958688018 = 1 ∧ iter 301 1970628192161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218958688018 ↔ P 1970628192161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 300, value 2. -/
theorem cell16_meet : iter 300 218958688018 = iter 300 1970628192161 := by
  decide +kernel
/-- Cell 17 at j = 2900: u = 224419 + 2900*262144 = 760442019, B = 438014603026, arrivals 180/210. -/
theorem cell17_arrivals :
    iter 180 438014603026 = 1 ∧ iter 210 3942131427233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438014603026 ↔ P 3942131427233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 438014603026 = iter 209 3942131427233 := by
  decide +kernel
/-- Cell 18 at j = 2900: u = 93347 + 2900*524288 = 1520528547, B = 875824443154, arrivals 143/284. -/
theorem cell18_arrivals :
    iter 143 875824443154 = 1 ∧ iter 284 7882419988385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875824443154 ↔ P 7882419988385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 875824443154 ≠ iter k 7882419988385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2900: u = 409824419 + 2900*452984832 = 1314065837219, B = 756901922238226, arrivals 297/205. -/
theorem cell28_arrivals :
    iter 297 756901922238226 = 1 ∧ iter 205 6812117300144033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756901922238226 ↔ P 6812117300144033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 756901922238226 = iter 296 6812117300144033 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2900: [2, 4, 5, 6, 8, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13367314 ≠ iter k 120305825 ∧
    iter k 53463826 ≠ iter k 481174433 ∧
    iter k 106907410 ≠ iter k 962166689 ∧
    iter k 213868306 ≠ iter k 1924814753 ∧
    iter k 855486226 ≠ iter k 7699376033 ∧
    iter k 1710878482 ≠ iter k 15397906337 ∧
    iter k 13688139538 ≠ iter k 123193255841 ∧
    iter k 875824443154 ≠ iter k 7882419988385 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2900
