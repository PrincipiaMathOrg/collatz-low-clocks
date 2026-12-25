set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2198.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2198, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2198 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2198.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2198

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










/-- Cell 0 at j = 2198: u = 0 + 2198*2 = 4396, B = 2532178, arrivals 72/88. -/
theorem cell0_arrivals :
    iter 72 2532178 = 1 ∧ iter 88 22789601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2532178 ↔ P 22789601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 2. -/
theorem cell0_meet : iter 87 2532178 = iter 87 22789601 := by
  decide +kernel
/-- Cell 1 at j = 2198: u = 1 + 2198*4 = 8793, B = 5064850, arrivals 73/73. -/
theorem cell1_arrivals :
    iter 73 5064850 = 1 ∧ iter 73 45583649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5064850 ↔ P 45583649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 106958. -/
theorem cell1_meet : iter 23 5064850 = iter 23 45583649 := by
  decide +kernel
/-- Cell 2 at j = 2198: u = 7 + 2198*8 = 17591, B = 10132498, arrivals 90/128. -/
theorem cell2_arrivals :
    iter 90 10132498 = 1 ∧ iter 128 91192481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10132498 ↔ P 91192481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 10132498 = iter 127 91192481 := by
  decide +kernel
/-- Cell 3 at j = 2198: u = 11 + 2198*16 = 35179, B = 20263186, arrivals 107/129. -/
theorem cell3_arrivals :
    iter 107 20263186 = 1 ∧ iter 129 182368673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20263186 ↔ P 182368673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 20263186 = iter 128 182368673 := by
  decide +kernel
/-- Cell 4 at j = 2198: u = 19 + 2198*32 = 70355, B = 40524562, arrivals 100/92. -/
theorem cell4_arrivals :
    iter 100 40524562 = 1 ∧ iter 92 364721057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40524562 ↔ P 364721057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 2. -/
theorem cell4_meet : iter 99 40524562 = iter 99 364721057 := by
  decide +kernel
/-- Cell 5 at j = 2198: u = 3 + 2198*64 = 140675, B = 81028882, arrivals 139/77. -/
theorem cell5_arrivals :
    iter 139 81028882 = 1 ∧ iter 77 729259937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81028882 ↔ P 729259937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 138, value 2. -/
theorem cell5_meet : iter 138 81028882 = iter 138 729259937 := by
  decide +kernel
/-- Cell 6 at j = 2198: u = 99 + 2198*128 = 281443, B = 162111250, arrivals 178/194. -/
theorem cell6_arrivals :
    iter 178 162111250 = 1 ∧ iter 194 1459001249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162111250 ↔ P 1459001249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 193, value 2. -/
theorem cell6_meet : iter 193 162111250 = iter 193 1459001249 := by
  decide +kernel
/-- Cell 7 at j = 2198: u = 35 + 2198*256 = 562723, B = 324128530, arrivals 133/206. -/
theorem cell7_arrivals :
    iter 133 324128530 = 1 ∧ iter 206 2917156769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324128530 ↔ P 2917156769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 324128530 ≠ iter k 2917156769 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2198: u = 419 + 2198*512 = 1125795, B = 648458002, arrivals 80/112. -/
theorem cell8_arrivals :
    iter 80 648458002 = 1 ∧ iter 112 5836122017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 648458002 ↔ P 5836122017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 111, value 2. -/
theorem cell8_meet : iter 111 648458002 = iter 111 5836122017 := by
  decide +kernel
/-- Cell 9 at j = 2198: u = 675 + 2198*1024 = 2251427, B = 1296822034, arrivals 200/113. -/
theorem cell9_arrivals :
    iter 200 1296822034 = 1 ∧ iter 113 11671398305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1296822034 ↔ P 11671398305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1296822034 ≠ iter k 11671398305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2198: u = 163 + 2198*2048 = 4501667, B = 2592960274, arrivals 209/144. -/
theorem cell10_arrivals :
    iter 209 2592960274 = 1 ∧ iter 144 23336642465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2592960274 ↔ P 23336642465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2592960274 ≠ iter k 23336642465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2198: u = 1187 + 2198*4096 = 9004195, B = 5186416402, arrivals 145/107. -/
theorem cell11_arrivals :
    iter 145 5186416402 = 1 ∧ iter 107 46677747617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5186416402 ↔ P 46677747617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 144, value 2. -/
theorem cell11_meet : iter 144 5186416402 = iter 144 46677747617 := by
  decide +kernel
/-- Cell 12 at j = 2198: u = 7331 + 2198*8192 = 18013347, B = 10375687954, arrivals 84/184. -/
theorem cell12_arrivals :
    iter 84 10375687954 = 1 ∧ iter 184 93381191585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10375687954 ↔ P 93381191585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 10375687954 = iter 183 93381191585 := by
  decide +kernel
/-- Cell 13 at j = 2198: u = 3235 + 2198*16384 = 36015267, B = 20744793874, arrivals 139/277. -/
theorem cell13_arrivals :
    iter 139 20744793874 = 1 ∧ iter 277 186703144865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20744793874 ↔ P 186703144865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 276, value 2. -/
theorem cell13_meet : iter 276 20744793874 = iter 276 186703144865 := by
  decide +kernel
/-- Cell 14 at j = 2198: u = 11427 + 2198*32768 = 72035491, B = 41492442898, arrivals 140/140. -/
theorem cell14_arrivals :
    iter 140 41492442898 = 1 ∧ iter 140 373431986081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41492442898 ↔ P 373431986081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 3530. -/
theorem cell14_meet : iter 117 41492442898 = iter 117 373431986081 := by
  decide +kernel
/-- Cell 16 at j = 2198: u = 27811 + 2198*131072 = 288124067, B = 165959462674, arrivals 142/272. -/
theorem cell16_arrivals :
    iter 142 165959462674 = 1 ∧ iter 272 1493635164065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165959462674 ↔ P 1493635164065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 271, value 2. -/
theorem cell16_meet : iter 271 165959462674 = iter 271 1493635164065 := by
  decide +kernel
/-- Cell 17 at j = 2198: u = 224419 + 2198*262144 = 576416931, B = 332016152338, arrivals 178/173. -/
theorem cell17_arrivals :
    iter 178 332016152338 = 1 ∧ iter 173 2988145371041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332016152338 ↔ P 2988145371041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 332016152338 ≠ iter k 2988145371041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2198: u = 93347 + 2198*524288 = 1152478371, B = 663827541778, arrivals 236/301. -/
theorem cell18_arrivals :
    iter 236 663827541778 = 1 ∧ iter 301 5974447876001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663827541778 ↔ P 5974447876001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 663827541778 ≠ iter k 5974447876001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2198: u = 409824419 + 2198*452984832 = 996070485155, B = 573736599449362, arrivals 211/333. -/
theorem cell28_arrivals :
    iter 211 573736599449362 = 1 ∧ iter 333 5163629395044257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573736599449362 ↔ P 5163629395044257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 332, value 2. -/
theorem cell28_meet : iter 332 573736599449362 = iter 332 5163629395044257 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2198: [7, 9, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 324128530 ≠ iter k 2917156769 ∧
    iter k 1296822034 ≠ iter k 11671398305 ∧
    iter k 2592960274 ≠ iter k 23336642465 ∧
    iter k 332016152338 ≠ iter k 2988145371041 ∧
    iter k 663827541778 ≠ iter k 5974447876001 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2198
