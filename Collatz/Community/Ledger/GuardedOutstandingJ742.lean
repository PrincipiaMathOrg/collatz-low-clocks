set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 742.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 742, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 742 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 742.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ742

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










/-- Cell 0 at j = 742: u = 0 + 742*2 = 1484, B = 854866, arrivals 115/137. -/
theorem cell0_arrivals :
    iter 115 854866 = 1 ∧ iter 137 7693793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854866 ↔ P 7693793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 854866 = iter 136 7693793 := by
  decide +kernel
/-- Cell 1 at j = 742: u = 1 + 742*4 = 2969, B = 1710226, arrivals 54/124. -/
theorem cell1_arrivals :
    iter 54 1710226 = 1 ∧ iter 124 15392033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1710226 ↔ P 15392033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 123, value 2. -/
theorem cell1_meet : iter 123 1710226 = iter 123 15392033 := by
  decide +kernel
/-- Cell 2 at j = 742: u = 7 + 742*8 = 5943, B = 3423250, arrivals 87/125. -/
theorem cell2_arrivals :
    iter 87 3423250 = 1 ∧ iter 125 30809249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3423250 ↔ P 30809249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3423250 = iter 124 30809249 := by
  decide +kernel
/-- Cell 3 at j = 742: u = 11 + 742*16 = 11883, B = 6844690, arrivals 126/156. -/
theorem cell3_arrivals :
    iter 126 6844690 = 1 ∧ iter 156 61602209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6844690 ↔ P 61602209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 155, value 2. -/
theorem cell3_meet : iter 155 6844690 = iter 155 61602209 := by
  decide +kernel
/-- Cell 4 at j = 742: u = 19 + 742*32 = 23763, B = 13687570, arrivals 92/157. -/
theorem cell4_arrivals :
    iter 92 13687570 = 1 ∧ iter 157 123188129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13687570 ↔ P 123188129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13687570 ≠ iter k 123188129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 742: u = 3 + 742*64 = 47491, B = 27354898, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 27354898 = 1 ∧ iter 166 246194081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27354898 ↔ P 246194081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 1540451. -/
theorem cell5_meet : iter 20 27354898 = iter 20 246194081 := by
  decide +kernel
/-- Cell 6 at j = 742: u = 99 + 742*128 = 95075, B = 54763282, arrivals 113/129. -/
theorem cell6_arrivals :
    iter 113 54763282 = 1 ∧ iter 129 492869537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54763282 ↔ P 492869537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 54763282 = iter 128 492869537 := by
  decide +kernel
/-- Cell 7 at j = 742: u = 35 + 742*256 = 189987, B = 109432594, arrivals 92/149. -/
theorem cell7_arrivals :
    iter 92 109432594 = 1 ∧ iter 149 984893345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109432594 ↔ P 984893345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 109432594 ≠ iter k 984893345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 742: u = 419 + 742*512 = 380323, B = 219066130, arrivals 115/177. -/
theorem cell8_arrivals :
    iter 115 219066130 = 1 ∧ iter 177 1971595169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219066130 ↔ P 1971595169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 219066130 = iter 176 1971595169 := by
  decide +kernel
/-- Cell 9 at j = 742: u = 675 + 742*1024 = 760483, B = 438038290, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 438038290 = 1 ∧ iter 146 3942344609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438038290 ↔ P 3942344609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 792038. -/
theorem cell9_meet : iter 63 438038290 = iter 63 3942344609 := by
  decide +kernel
/-- Cell 10 at j = 742: u = 163 + 742*2048 = 1519779, B = 875392786, arrivals 125/133. -/
theorem cell10_arrivals :
    iter 125 875392786 = 1 ∧ iter 133 7878535073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 875392786 ↔ P 7878535073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 875392786 = iter 132 7878535073 := by
  decide +kernel
/-- Cell 11 at j = 742: u = 1187 + 742*4096 = 3040419, B = 1751281426, arrivals 115/164. -/
theorem cell11_arrivals :
    iter 115 1751281426 = 1 ∧ iter 164 15761532833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1751281426 ↔ P 15761532833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1751281426 ≠ iter k 15761532833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 742: u = 7331 + 742*8192 = 6085795, B = 3505418002, arrivals 116/219. -/
theorem cell12_arrivals :
    iter 116 3505418002 = 1 ∧ iter 219 31548762017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3505418002 ↔ P 31548762017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3505418002 ≠ iter k 31548762017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 742: u = 3235 + 742*16384 = 12160163, B = 7004253970, arrivals 239/212. -/
theorem cell13_arrivals :
    iter 239 7004253970 = 1 ∧ iter 212 63038285729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7004253970 ↔ P 63038285729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7004253970 ≠ iter k 63038285729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 742: u = 11427 + 742*32768 = 24325283, B = 14011363090, arrivals 151/240. -/
theorem cell14_arrivals :
    iter 151 14011363090 = 1 ∧ iter 240 126102267809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14011363090 ↔ P 126102267809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14011363090 ≠ iter k 126102267809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 742: u = 27811 + 742*131072 = 97283235, B = 56035143442, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 56035143442 = 1 ∧ iter 139 504316290977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56035143442 ↔ P 504316290977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 35101100. -/
theorem cell16_meet : iter 36 56035143442 = iter 36 504316290977 := by
  decide +kernel
/-- Cell 17 at j = 742: u = 224419 + 742*262144 = 194735267, B = 112167513874, arrivals 186/124. -/
theorem cell17_arrivals :
    iter 186 112167513874 = 1 ∧ iter 124 1009507624865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112167513874 ↔ P 1009507624865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 112167513874 = iter 185 1009507624865 := by
  decide +kernel
/-- Cell 18 at j = 742: u = 93347 + 742*524288 = 389115043, B = 224130264850, arrivals 141/122. -/
theorem cell18_arrivals :
    iter 141 224130264850 = 1 ∧ iter 122 2017172383649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224130264850 ↔ P 2017172383649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 224130264850 ≠ iter k 2017172383649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 742: u = 409824419 + 742*452984832 = 336524569763, B = 193838152183570, arrivals 146/195. -/
theorem cell28_arrivals :
    iter 146 193838152183570 = 1 ∧ iter 195 1744543369652129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193838152183570 ↔ P 1744543369652129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 193838152183570 ≠ iter k 1744543369652129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 742: [4, 7, 11, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13687570 ≠ iter k 123188129 ∧
    iter k 109432594 ≠ iter k 984893345 ∧
    iter k 1751281426 ≠ iter k 15761532833 ∧
    iter k 3505418002 ≠ iter k 31548762017 ∧
    iter k 7004253970 ≠ iter k 63038285729 ∧
    iter k 14011363090 ≠ iter k 126102267809 ∧
    iter k 224130264850 ≠ iter k 2017172383649 ∧
    iter k 193838152183570 ≠ iter k 1744543369652129 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ742
