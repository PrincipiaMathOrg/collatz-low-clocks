set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2014.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2014, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2014 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2014.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2014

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










/-- Cell 0 at j = 2014: u = 0 + 2014*2 = 4028, B = 2320210, arrivals 118/118. -/
theorem cell0_arrivals :
    iter 118 2320210 = 1 ∧ iter 118 20881889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2320210 ↔ P 20881889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 348425. -/
theorem cell0_meet : iter 17 2320210 = iter 17 20881889 := by
  decide +kernel
/-- Cell 1 at j = 2014: u = 1 + 2014*4 = 8057, B = 4640914, arrivals 157/119. -/
theorem cell1_arrivals :
    iter 157 4640914 = 1 ∧ iter 119 41768225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4640914 ↔ P 41768225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 156, value 2. -/
theorem cell1_meet : iter 156 4640914 = iter 156 41768225 := by
  decide +kernel
/-- Cell 2 at j = 2014: u = 7 + 2014*8 = 16119, B = 9284626, arrivals 71/212. -/
theorem cell2_arrivals :
    iter 71 9284626 = 1 ∧ iter 212 83561633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9284626 ↔ P 83561633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9284626 ≠ iter k 83561633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2014: u = 11 + 2014*16 = 32235, B = 18567442, arrivals 72/137. -/
theorem cell3_arrivals :
    iter 72 18567442 = 1 ∧ iter 137 167106977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18567442 ↔ P 167106977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18567442 ≠ iter k 167106977 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2014: u = 19 + 2014*32 = 64467, B = 37133074, arrivals 149/73. -/
theorem cell4_arrivals :
    iter 149 37133074 = 1 ∧ iter 73 334197665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37133074 ↔ P 334197665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 37133074 = iter 148 334197665 := by
  decide +kernel
/-- Cell 5 at j = 2014: u = 3 + 2014*64 = 128899, B = 74245906, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 74245906 = 1 ∧ iter 150 668213153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74245906 ↔ P 668213153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 62012. -/
theorem cell5_meet : iter 34 74245906 = iter 34 668213153 := by
  decide +kernel
/-- Cell 6 at j = 2014: u = 99 + 2014*128 = 257891, B = 148545298, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 148545298 = 1 ∧ iter 140 1336907681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148545298 ↔ P 1336907681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 83, value 45380. -/
theorem cell6_meet : iter 83 148545298 = iter 83 1336907681 := by
  decide +kernel
/-- Cell 7 at j = 2014: u = 35 + 2014*256 = 515619, B = 296996626, arrivals 236/76. -/
theorem cell7_arrivals :
    iter 236 296996626 = 1 ∧ iter 76 2672969633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296996626 ↔ P 2672969633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 235, value 2. -/
theorem cell7_meet : iter 235 296996626 = iter 235 2672969633 := by
  decide +kernel
/-- Cell 8 at j = 2014: u = 419 + 2014*512 = 1031587, B = 594194194, arrivals 115/115. -/
theorem cell8_arrivals :
    iter 115 594194194 = 1 ∧ iter 115 5347747745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594194194 ↔ P 5347747745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 66922328. -/
theorem cell8_meet : iter 19 594194194 = iter 19 5347747745 := by
  decide +kernel
/-- Cell 9 at j = 2014: u = 675 + 2014*1024 = 2063011, B = 1188294418, arrivals 135/143. -/
theorem cell9_arrivals :
    iter 135 1188294418 = 1 ∧ iter 143 10694649761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188294418 ↔ P 10694649761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 1188294418 = iter 142 10694649761 := by
  decide +kernel
/-- Cell 10 at j = 2014: u = 163 + 2014*2048 = 4124835, B = 2375905042, arrivals 147/147. -/
theorem cell10_arrivals :
    iter 147 2375905042 = 1 ∧ iter 147 21383145377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2375905042 ↔ P 21383145377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 58, value 1697177. -/
theorem cell10_meet : iter 58 2375905042 = iter 58 21383145377 := by
  decide +kernel
/-- Cell 11 at j = 2014: u = 1187 + 2014*4096 = 8250531, B = 4752305938, arrivals 167/129. -/
theorem cell11_arrivals :
    iter 167 4752305938 = 1 ∧ iter 129 42770753441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4752305938 ↔ P 42770753441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4752305938 = iter 166 42770753441 := by
  decide +kernel
/-- Cell 12 at j = 2014: u = 7331 + 2014*8192 = 16506019, B = 9507467026, arrivals 222/222. -/
theorem cell12_arrivals :
    iter 222 9507467026 = 1 ∧ iter 222 85567203233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9507467026 ↔ P 85567203233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 8595434. -/
theorem cell12_meet : iter 64 9507467026 = iter 64 85567203233 := by
  decide +kernel
/-- Cell 13 at j = 2014: u = 3235 + 2014*16384 = 33000611, B = 19008352018, arrivals 204/169. -/
theorem cell13_arrivals :
    iter 204 19008352018 = 1 ∧ iter 169 171075168161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19008352018 ↔ P 171075168161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19008352018 ≠ iter k 171075168161 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2014: u = 11427 + 2014*32768 = 66006179, B = 38019559186, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 38019559186 = 1 ∧ iter 121 342176032673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38019559186 ↔ P 342176032673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 19892. -/
theorem cell14_meet : iter 70 38019559186 = iter 70 342176032673 := by
  decide +kernel
/-- Cell 16 at j = 2014: u = 27811 + 2014*131072 = 264006819, B = 152067927826, arrivals 123/207. -/
theorem cell16_arrivals :
    iter 123 152067927826 = 1 ∧ iter 207 1368611350433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152067927826 ↔ P 1368611350433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 152067927826 = iter 206 1368611350433 := by
  decide +kernel
/-- Cell 17 at j = 2014: u = 224419 + 2014*262144 = 528182435, B = 304233082642, arrivals 208/181. -/
theorem cell17_arrivals :
    iter 208 304233082642 = 1 ∧ iter 181 2738097743777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304233082642 ↔ P 2738097743777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 304233082642 ≠ iter k 2738097743777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2014: u = 93347 + 2014*524288 = 1056009379, B = 608261402386, arrivals 182/139. -/
theorem cell18_arrivals :
    iter 182 608261402386 = 1 ∧ iter 139 5474352621473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608261402386 ↔ P 5474352621473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 608261402386 ≠ iter k 5474352621473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2014: u = 409824419 + 2014*452984832 = 912721276067, B = 525727455014674, arrivals 214/309. -/
theorem cell28_arrivals :
    iter 214 525727455014674 = 1 ∧ iter 309 4731547095132065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525727455014674 ↔ P 4731547095132065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 525727455014674 ≠ iter k 4731547095132065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2014: [2, 3, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9284626 ≠ iter k 83561633 ∧
    iter k 18567442 ≠ iter k 167106977 ∧
    iter k 19008352018 ≠ iter k 171075168161 ∧
    iter k 304233082642 ≠ iter k 2738097743777 ∧
    iter k 608261402386 ≠ iter k 5474352621473 ∧
    iter k 525727455014674 ≠ iter k 4731547095132065 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2014
