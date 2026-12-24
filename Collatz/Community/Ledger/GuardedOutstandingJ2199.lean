set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2199.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2199, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2199 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2199.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2199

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










/-- Cell 0 at j = 2199: u = 0 + 2199*2 = 4398, B = 2533330, arrivals 61/61. -/
theorem cell0_arrivals :
    iter 61 2533330 = 1 ∧ iter 61 22799969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2533330 ↔ P 22799969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 304688. -/
theorem cell0_meet : iter 30 2533330 = iter 30 22799969 := by
  decide +kernel
/-- Cell 1 at j = 2199: u = 1 + 2199*4 = 8797, B = 5067154, arrivals 59/200. -/
theorem cell1_arrivals :
    iter 59 5067154 = 1 ∧ iter 200 45604385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5067154 ↔ P 45604385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5067154 ≠ iter k 45604385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2199: u = 7 + 2199*8 = 17599, B = 10137106, arrivals 163/163. -/
theorem cell2_arrivals :
    iter 163 10137106 = 1 ∧ iter 163 91233953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10137106 ↔ P 91233953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 776. -/
theorem cell2_meet : iter 85 10137106 = iter 85 91233953 := by
  decide +kernel
/-- Cell 3 at j = 2199: u = 11 + 2199*16 = 35195, B = 20272402, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 20272402 = 1 ∧ iter 156 182451617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20272402 ↔ P 182451617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 976376. -/
theorem cell3_meet : iter 44 20272402 = iter 44 182451617 := by
  decide +kernel
/-- Cell 4 at j = 2199: u = 19 + 2199*32 = 70387, B = 40542994, arrivals 203/176. -/
theorem cell4_arrivals :
    iter 203 40542994 = 1 ∧ iter 176 364886945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40542994 ↔ P 364886945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40542994 ≠ iter k 364886945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2199: u = 3 + 2199*64 = 140739, B = 81065746, arrivals 193/109. -/
theorem cell5_arrivals :
    iter 193 81065746 = 1 ∧ iter 109 729591713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81065746 ↔ P 729591713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 192, value 2. -/
theorem cell5_meet : iter 192 81065746 = iter 192 729591713 := by
  decide +kernel
/-- Cell 6 at j = 2199: u = 99 + 2199*128 = 281571, B = 162184978, arrivals 159/167. -/
theorem cell6_arrivals :
    iter 159 162184978 = 1 ∧ iter 167 1459664801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162184978 ↔ P 1459664801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 162184978 = iter 166 1459664801 := by
  decide +kernel
/-- Cell 7 at j = 2199: u = 35 + 2199*256 = 562979, B = 324275986, arrivals 179/263. -/
theorem cell7_arrivals :
    iter 179 324275986 = 1 ∧ iter 263 2918483873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324275986 ↔ P 2918483873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 262, value 2. -/
theorem cell7_meet : iter 262 324275986 = iter 262 2918483873 := by
  decide +kernel
/-- Cell 8 at j = 2199: u = 419 + 2199*512 = 1126307, B = 648752914, arrivals 180/112. -/
theorem cell8_arrivals :
    iter 180 648752914 = 1 ∧ iter 112 5838776225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648752914 ↔ P 5838776225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 648752914 = iter 179 5838776225 := by
  decide +kernel
/-- Cell 9 at j = 2199: u = 675 + 2199*1024 = 2252451, B = 1297411858, arrivals 132/162. -/
theorem cell9_arrivals :
    iter 132 1297411858 = 1 ∧ iter 162 11676706721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1297411858 ↔ P 11676706721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 161, value 2. -/
theorem cell9_meet : iter 161 1297411858 = iter 161 11676706721 := by
  decide +kernel
/-- Cell 10 at j = 2199: u = 163 + 2199*2048 = 4503715, B = 2594139922, arrivals 182/71. -/
theorem cell10_arrivals :
    iter 182 2594139922 = 1 ∧ iter 71 23347259297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2594139922 ↔ P 23347259297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2594139922 ≠ iter k 23347259297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2199: u = 1187 + 2199*4096 = 9008291, B = 5188775698, arrivals 83/210. -/
theorem cell11_arrivals :
    iter 83 5188775698 = 1 ∧ iter 210 46698981281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5188775698 ↔ P 46698981281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5188775698 ≠ iter k 46698981281 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2199: u = 7331 + 2199*8192 = 18021539, B = 10380406546, arrivals 211/184. -/
theorem cell12_arrivals :
    iter 211 10380406546 = 1 ∧ iter 184 93423658913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10380406546 ↔ P 93423658913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10380406546 ≠ iter k 93423658913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2199: u = 3235 + 2199*16384 = 36031651, B = 20754231058, arrivals 258/101. -/
theorem cell13_arrivals :
    iter 258 20754231058 = 1 ∧ iter 101 186788079521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20754231058 ↔ P 186788079521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20754231058 ≠ iter k 186788079521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2199: u = 11427 + 2199*32768 = 72068259, B = 41511317266, arrivals 213/289. -/
theorem cell14_arrivals :
    iter 213 41511317266 = 1 ∧ iter 289 373601855393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41511317266 ↔ P 373601855393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 288, value 2. -/
theorem cell14_meet : iter 288 41511317266 = iter 288 373601855393 := by
  decide +kernel
/-- Cell 16 at j = 2199: u = 27811 + 2199*131072 = 288255139, B = 166034960146, arrivals 88/142. -/
theorem cell16_arrivals :
    iter 88 166034960146 = 1 ∧ iter 142 1494314641313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166034960146 ↔ P 1494314641313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 166034960146 = iter 141 1494314641313 := by
  decide +kernel
/-- Cell 17 at j = 2199: u = 224419 + 2199*262144 = 576679075, B = 332167147282, arrivals 121/197. -/
theorem cell17_arrivals :
    iter 121 332167147282 = 1 ∧ iter 197 2989504325537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332167147282 ↔ P 2989504325537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 332167147282 = iter 196 2989504325537 := by
  decide +kernel
/-- Cell 18 at j = 2199: u = 93347 + 2199*524288 = 1153002659, B = 664129531666, arrivals 144/206. -/
theorem cell18_arrivals :
    iter 144 664129531666 = 1 ∧ iter 206 5977165784993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664129531666 ↔ P 5977165784993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 664129531666 = iter 205 5977165784993 := by
  decide +kernel
/-- Cell 28 at j = 2199: u = 409824419 + 2199*452984832 = 996523469987, B = 573997518712594, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 573997518712594 = 1 ∧ iter 195 5165977668413345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573997518712594 ↔ P 5165977668413345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 5131071056. -/
theorem cell28_meet : iter 77 573997518712594 = iter 77 5165977668413345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2199: [1, 4, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5067154 ≠ iter k 45604385 ∧
    iter k 40542994 ≠ iter k 364886945 ∧
    iter k 2594139922 ≠ iter k 23347259297 ∧
    iter k 5188775698 ≠ iter k 46698981281 ∧
    iter k 10380406546 ≠ iter k 93423658913 ∧
    iter k 20754231058 ≠ iter k 186788079521 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2199
