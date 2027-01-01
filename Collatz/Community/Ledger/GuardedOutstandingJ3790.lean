set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3790.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3790, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3790 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3790.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3790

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










/-- Cell 0 at j = 3790: u = 0 + 3790*2 = 7580, B = 4366162, arrivals 100/184. -/
theorem cell0_arrivals :
    iter 100 4366162 = 1 ∧ iter 184 39295457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4366162 ↔ P 39295457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4366162 = iter 183 39295457 := by
  decide +kernel
/-- Cell 1 at j = 3790: u = 1 + 3790*4 = 15161, B = 8732818, arrivals 120/82. -/
theorem cell1_arrivals :
    iter 120 8732818 = 1 ∧ iter 82 78595361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8732818 ↔ P 78595361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8732818 = iter 119 78595361 := by
  decide +kernel
/-- Cell 2 at j = 3790: u = 7 + 3790*8 = 30327, B = 17468434, arrivals 94/200. -/
theorem cell2_arrivals :
    iter 94 17468434 = 1 ∧ iter 200 157215905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17468434 ↔ P 157215905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 199, value 2. -/
theorem cell2_meet : iter 199 17468434 = iter 199 157215905 := by
  decide +kernel
/-- Cell 3 at j = 3790: u = 11 + 3790*16 = 60651, B = 34935058, arrivals 103/206. -/
theorem cell3_arrivals :
    iter 103 34935058 = 1 ∧ iter 206 314415521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34935058 ↔ P 314415521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34935058 ≠ iter k 314415521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3790: u = 19 + 3790*32 = 121299, B = 69868306, arrivals 207/245. -/
theorem cell4_arrivals :
    iter 207 69868306 = 1 ∧ iter 245 628814753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69868306 ↔ P 628814753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 244, value 2. -/
theorem cell4_meet : iter 244 69868306 = iter 244 628814753 := by
  decide +kernel
/-- Cell 5 at j = 3790: u = 3 + 3790*64 = 242563, B = 139716370, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 139716370 = 1 ∧ iter 181 1257447329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139716370 ↔ P 1257447329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1993817. -/
theorem cell5_meet : iter 41 139716370 = iter 41 1257447329 := by
  decide +kernel
/-- Cell 6 at j = 3790: u = 99 + 3790*128 = 485219, B = 279486226, arrivals 106/125. -/
theorem cell6_arrivals :
    iter 106 279486226 = 1 ∧ iter 125 2515376033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279486226 ↔ P 2515376033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 279486226 ≠ iter k 2515376033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3790: u = 35 + 3790*256 = 970275, B = 558878482, arrivals 88/107. -/
theorem cell7_arrivals :
    iter 88 558878482 = 1 ∧ iter 107 5029906337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558878482 ↔ P 5029906337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 558878482 ≠ iter k 5029906337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3790: u = 419 + 3790*512 = 1940899, B = 1117957906, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1117957906 = 1 ∧ iter 100 10061621153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117957906 ↔ P 10061621153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 125912279. -/
theorem cell8_meet : iter 19 1117957906 = iter 19 10061621153 := by
  decide +kernel
/-- Cell 9 at j = 3790: u = 675 + 3790*1024 = 3881635, B = 2235821842, arrivals 212/147. -/
theorem cell9_arrivals :
    iter 212 2235821842 = 1 ∧ iter 147 20122396577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2235821842 ↔ P 20122396577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2235821842 ≠ iter k 20122396577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3790: u = 163 + 3790*2048 = 7762083, B = 4470959890, arrivals 91/213. -/
theorem cell10_arrivals :
    iter 91 4470959890 = 1 ∧ iter 213 40238639009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4470959890 ↔ P 40238639009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4470959890 = iter 212 40238639009 := by
  decide +kernel
/-- Cell 11 at j = 3790: u = 1187 + 3790*4096 = 15525027, B = 8942415634, arrivals 111/225. -/
theorem cell11_arrivals :
    iter 111 8942415634 = 1 ∧ iter 225 80481740705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8942415634 ↔ P 80481740705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8942415634 = iter 224 80481740705 := by
  decide +kernel
/-- Cell 12 at j = 3790: u = 7331 + 3790*8192 = 31055011, B = 17887686418, arrivals 104/215. -/
theorem cell12_arrivals :
    iter 104 17887686418 = 1 ∧ iter 215 160989177761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17887686418 ↔ P 160989177761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17887686418 ≠ iter k 160989177761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3790: u = 3235 + 3790*16384 = 62098595, B = 35768790802, arrivals 151/127. -/
theorem cell13_arrivals :
    iter 151 35768790802 = 1 ∧ iter 127 321919117217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35768790802 ↔ P 321919117217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 150, value 2. -/
theorem cell13_meet : iter 150 35768790802 = iter 150 321919117217 := by
  decide +kernel
/-- Cell 14 at j = 3790: u = 11427 + 3790*32768 = 124202147, B = 71540436754, arrivals 190/209. -/
theorem cell14_arrivals :
    iter 190 71540436754 = 1 ∧ iter 209 643863930785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71540436754 ↔ P 643863930785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71540436754 ≠ iter k 643863930785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3790: u = 27811 + 3790*131072 = 496790691, B = 286151438098, arrivals 146/130. -/
theorem cell16_arrivals :
    iter 146 286151438098 = 1 ∧ iter 130 2575362942881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286151438098 ↔ P 2575362942881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 286151438098 = iter 145 2575362942881 := by
  decide +kernel
/-- Cell 17 at j = 3790: u = 224419 + 3790*262144 = 993750179, B = 572400103186, arrivals 98/215. -/
theorem cell17_arrivals :
    iter 98 572400103186 = 1 ∧ iter 215 5151600928673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572400103186 ↔ P 5151600928673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 572400103186 ≠ iter k 5151600928673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3790: u = 93347 + 3790*524288 = 1987144867, B = 1144595443474, arrivals 156/202. -/
theorem cell18_arrivals :
    iter 156 1144595443474 = 1 ∧ iter 202 10301358991265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144595443474 ↔ P 10301358991265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1144595443474 = iter 201 10301358991265 := by
  decide +kernel
/-- Cell 28 at j = 3790: u = 409824419 + 3790*452984832 = 1717222337699, B = 989120066514706, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 989120066514706 = 1 ∧ iter 264 8902080598632353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989120066514706 ↔ P 8902080598632353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 116, value 56079263. -/
theorem cell28_meet : iter 116 989120066514706 = iter 116 8902080598632353 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3790: [3, 6, 7, 9, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34935058 ≠ iter k 314415521 ∧
    iter k 279486226 ≠ iter k 2515376033 ∧
    iter k 558878482 ≠ iter k 5029906337 ∧
    iter k 2235821842 ≠ iter k 20122396577 ∧
    iter k 17887686418 ≠ iter k 160989177761 ∧
    iter k 71540436754 ≠ iter k 643863930785 ∧
    iter k 572400103186 ≠ iter k 5151600928673 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3790
