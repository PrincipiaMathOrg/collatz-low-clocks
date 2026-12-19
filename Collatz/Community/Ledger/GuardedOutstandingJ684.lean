set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 684.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 684, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 684 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 684.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ684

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










/-- Cell 0 at j = 684: u = 0 + 684*2 = 1368, B = 788050, arrivals 61/145. -/
theorem cell0_arrivals :
    iter 61 788050 = 1 ∧ iter 145 7092449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788050 ↔ P 7092449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 788050 = iter 144 7092449 := by
  decide +kernel
/-- Cell 1 at j = 684: u = 1 + 684*4 = 2737, B = 1576594, arrivals 62/84. -/
theorem cell1_arrivals :
    iter 62 1576594 = 1 ∧ iter 84 14189345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1576594 ↔ P 14189345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 1576594 = iter 83 14189345 := by
  decide +kernel
/-- Cell 2 at j = 684: u = 7 + 684*8 = 5479, B = 3155986, arrivals 109/166. -/
theorem cell2_arrivals :
    iter 109 3155986 = 1 ∧ iter 166 28403873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3155986 ↔ P 28403873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3155986 ≠ iter k 28403873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 684: u = 11 + 684*16 = 10955, B = 6310162, arrivals 156/118. -/
theorem cell3_arrivals :
    iter 156 6310162 = 1 ∧ iter 118 56791457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6310162 ↔ P 56791457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 6310162 = iter 155 56791457 := by
  decide +kernel
/-- Cell 4 at j = 684: u = 19 + 684*32 = 21907, B = 12618514, arrivals 119/157. -/
theorem cell4_arrivals :
    iter 119 12618514 = 1 ∧ iter 157 113566625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12618514 ↔ P 113566625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 12618514 = iter 156 113566625 := by
  decide +kernel
/-- Cell 5 at j = 684: u = 3 + 684*64 = 43779, B = 25216786, arrivals 88/66. -/
theorem cell5_arrivals :
    iter 88 25216786 = 1 ∧ iter 66 226951073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25216786 ↔ P 226951073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 87, value 2. -/
theorem cell5_meet : iter 87 25216786 = iter 87 226951073 := by
  decide +kernel
/-- Cell 6 at j = 684: u = 99 + 684*128 = 87651, B = 50487058, arrivals 105/75. -/
theorem cell6_arrivals :
    iter 105 50487058 = 1 ∧ iter 75 454383521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50487058 ↔ P 454383521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 50487058 = iter 104 454383521 := by
  decide +kernel
/-- Cell 7 at j = 684: u = 35 + 684*256 = 175139, B = 100880146, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 100880146 = 1 ∧ iter 179 907921313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100880146 ↔ P 907921313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10099406. -/
theorem cell7_meet : iter 16 100880146 = iter 16 907921313 := by
  decide +kernel
/-- Cell 8 at j = 684: u = 419 + 684*512 = 350627, B = 201961234, arrivals 172/123. -/
theorem cell8_arrivals :
    iter 172 201961234 = 1 ∧ iter 123 1817651105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201961234 ↔ P 1817651105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 201961234 ≠ iter k 1817651105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 684: u = 675 + 684*1024 = 701091, B = 403828498, arrivals 162/116. -/
theorem cell9_arrivals :
    iter 162 403828498 = 1 ∧ iter 116 3634456481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403828498 ↔ P 3634456481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 403828498 = iter 161 3634456481 := by
  decide +kernel
/-- Cell 10 at j = 684: u = 163 + 684*2048 = 1400995, B = 806973202, arrivals 182/117. -/
theorem cell10_arrivals :
    iter 182 806973202 = 1 ∧ iter 117 7262758817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806973202 ↔ P 7262758817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 806973202 ≠ iter k 7262758817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 684: u = 1187 + 684*4096 = 2802851, B = 1614442258, arrivals 110/72. -/
theorem cell11_arrivals :
    iter 110 1614442258 = 1 ∧ iter 72 14529980321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1614442258 ↔ P 14529980321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 109, value 2. -/
theorem cell11_meet : iter 109 1614442258 = iter 109 14529980321 := by
  decide +kernel
/-- Cell 12 at j = 684: u = 7331 + 684*8192 = 5610659, B = 3231739666, arrivals 127/203. -/
theorem cell12_arrivals :
    iter 127 3231739666 = 1 ∧ iter 203 29085656993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3231739666 ↔ P 29085656993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 202, value 2. -/
theorem cell12_meet : iter 202 3231739666 = iter 202 29085656993 := by
  decide +kernel
/-- Cell 13 at j = 684: u = 3235 + 684*16384 = 11209891, B = 6456897298, arrivals 96/180. -/
theorem cell13_arrivals :
    iter 96 6456897298 = 1 ∧ iter 180 58112075681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6456897298 ↔ P 58112075681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 6456897298 = iter 179 58112075681 := by
  decide +kernel
/-- Cell 14 at j = 684: u = 11427 + 684*32768 = 22424739, B = 12916649746, arrivals 197/97. -/
theorem cell14_arrivals :
    iter 197 12916649746 = 1 ∧ iter 97 116249847713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12916649746 ↔ P 116249847713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 12916649746 = iter 196 116249847713 := by
  decide +kernel
/-- Cell 16 at j = 684: u = 27811 + 684*131072 = 89681059, B = 51656290066, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 51656290066 = 1 ∧ iter 131 464906610593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51656290066 ↔ P 464906610593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 48, value 17277158. -/
theorem cell16_meet : iter 48 51656290066 = iter 48 464906610593 := by
  decide +kernel
/-- Cell 17 at j = 684: u = 224419 + 684*262144 = 179530915, B = 103409807122, arrivals 132/208. -/
theorem cell17_arrivals :
    iter 132 103409807122 = 1 ∧ iter 208 930688264097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103409807122 ↔ P 930688264097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 2. -/
theorem cell17_meet : iter 207 103409807122 = iter 207 930688264097 := by
  decide +kernel
/-- Cell 18 at j = 684: u = 93347 + 684*524288 = 358706339, B = 206614851346, arrivals 190/190. -/
theorem cell18_arrivals :
    iter 190 206614851346 = 1 ∧ iter 190 1859533662113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206614851346 ↔ P 1859533662113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 3251. -/
theorem cell18_meet : iter 102 206614851346 = iter 102 1859533662113 := by
  decide +kernel
/-- Cell 28 at j = 684: u = 409824419 + 684*452984832 = 310251449507, B = 178704834916114, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 178704834916114 = 1 ∧ iter 206 1608343514245025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178704834916114 ↔ P 1608343514245025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 249324086. -/
theorem cell28_meet : iter 67 178704834916114 = iter 67 1608343514245025 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 684: [2, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3155986 ≠ iter k 28403873 ∧
    iter k 201961234 ≠ iter k 1817651105 ∧
    iter k 806973202 ≠ iter k 7262758817 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ684
