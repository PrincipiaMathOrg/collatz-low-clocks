set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 138.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 138, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 138 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 138.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ138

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










/-- Cell 0 at j = 138: u = 0 + 138*2 = 276, B = 159058, arrivals 111/138. -/
theorem cell0_arrivals :
    iter 111 159058 = 1 ∧ iter 138 1431521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159058 ↔ P 1431521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 159058 ≠ iter k 1431521 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 138: u = 1 + 138*4 = 553, B = 318610, arrivals 55/112. -/
theorem cell1_arrivals :
    iter 55 318610 = 1 ∧ iter 112 2867489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318610 ↔ P 2867489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 318610 ≠ iter k 2867489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 138: u = 7 + 138*8 = 1111, B = 640018, arrivals 51/132. -/
theorem cell2_arrivals :
    iter 51 640018 = 1 ∧ iter 132 5760161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640018 ↔ P 5760161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 640018 ≠ iter k 5760161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 138: u = 11 + 138*16 = 2219, B = 1278226, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 1278226 = 1 ∧ iter 84 11504033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1278226 ↔ P 11504033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 27362. -/
theorem cell3_meet : iter 42 1278226 = iter 42 11504033 := by
  decide +kernel
/-- Cell 4 at j = 138: u = 19 + 138*32 = 4435, B = 2554642, arrivals 58/142. -/
theorem cell4_arrivals :
    iter 58 2554642 = 1 ∧ iter 142 22991777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2554642 ↔ P 22991777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 2554642 = iter 141 22991777 := by
  decide +kernel
/-- Cell 5 at j = 138: u = 3 + 138*64 = 8835, B = 5089042, arrivals 116/89. -/
theorem cell5_arrivals :
    iter 116 5089042 = 1 ∧ iter 89 45801377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5089042 ↔ P 45801377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5089042 ≠ iter k 45801377 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 138: u = 99 + 138*128 = 17763, B = 10231570, arrivals 79/139. -/
theorem cell6_arrivals :
    iter 79 10231570 = 1 ∧ iter 139 92084129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10231570 ↔ P 92084129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 10231570 = iter 138 92084129 := by
  decide +kernel
/-- Cell 7 at j = 138: u = 35 + 138*256 = 35363, B = 20369170, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 20369170 = 1 ∧ iter 88 183322529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20369170 ↔ P 183322529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 430148. -/
theorem cell7_meet : iter 23 20369170 = iter 23 183322529 := by
  decide +kernel
/-- Cell 8 at j = 138: u = 419 + 138*512 = 71075, B = 40939282, arrivals 146/119. -/
theorem cell8_arrivals :
    iter 146 40939282 = 1 ∧ iter 119 368453537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40939282 ↔ P 368453537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 40939282 ≠ iter k 368453537 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 138: u = 675 + 138*1024 = 141987, B = 81784594, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 81784594 = 1 ∧ iter 212 736061345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81784594 ↔ P 736061345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 157916. -/
theorem cell9_meet : iter 74 81784594 = iter 74 736061345 := by
  decide +kernel
/-- Cell 10 at j = 138: u = 163 + 138*2048 = 282787, B = 162885394, arrivals 110/148. -/
theorem cell10_arrivals :
    iter 110 162885394 = 1 ∧ iter 148 1465968545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162885394 ↔ P 1465968545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 162885394 = iter 147 1465968545 := by
  decide +kernel
/-- Cell 11 at j = 138: u = 1187 + 138*4096 = 566435, B = 326266642, arrivals 206/103. -/
theorem cell11_arrivals :
    iter 206 326266642 = 1 ∧ iter 103 2936399777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326266642 ↔ P 2936399777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 326266642 ≠ iter k 2936399777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 138: u = 7331 + 138*8192 = 1137827, B = 655388434, arrivals 96/234. -/
theorem cell12_arrivals :
    iter 96 655388434 = 1 ∧ iter 234 5898495905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655388434 ↔ P 5898495905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 655388434 = iter 233 5898495905 := by
  decide +kernel
/-- Cell 13 at j = 138: u = 3235 + 138*16384 = 2264227, B = 1304194834, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 1304194834 = 1 ∧ iter 151 11737753505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1304194834 ↔ P 11737753505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 133, value 101. -/
theorem cell13_meet : iter 133 1304194834 = iter 133 11737753505 := by
  decide +kernel
/-- Cell 14 at j = 138: u = 11427 + 138*32768 = 4533411, B = 2611244818, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 2611244818 = 1 ∧ iter 133 23501203361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2611244818 ↔ P 23501203361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 209. -/
theorem cell14_meet : iter 106 2611244818 = iter 106 23501203361 := by
  decide +kernel
/-- Cell 16 at j = 138: u = 27811 + 138*131072 = 18115747, B = 10434670354, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 10434670354 = 1 ∧ iter 181 93912033185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10434670354 ↔ P 93912033185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 4357604. -/
theorem cell16_meet : iter 35 10434670354 = iter 35 93912033185 := by
  decide +kernel
/-- Cell 17 at j = 138: u = 224419 + 138*262144 = 36400291, B = 20966567698, arrivals 193/150. -/
theorem cell17_arrivals :
    iter 193 20966567698 = 1 ∧ iter 150 188699109281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20966567698 ↔ P 188699109281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 20966567698 ≠ iter k 188699109281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 138: u = 93347 + 138*524288 = 72445091, B = 41728372498, arrivals 102/213. -/
theorem cell18_arrivals :
    iter 102 41728372498 = 1 ∧ iter 213 375555352481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41728372498 ↔ P 375555352481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 41728372498 ≠ iter k 375555352481 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 138: u = 409824419 + 138*452984832 = 62921731235, B = 36242917191442, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 36242917191442 = 1 ∧ iter 245 326186254722977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36242917191442 ↔ P 326186254722977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 179, value 47. -/
theorem cell28_meet : iter 179 36242917191442 = iter 179 326186254722977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 138: [0, 1, 2, 5, 8, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 159058 ≠ iter k 1431521 ∧
    iter k 318610 ≠ iter k 2867489 ∧
    iter k 640018 ≠ iter k 5760161 ∧
    iter k 5089042 ≠ iter k 45801377 ∧
    iter k 40939282 ≠ iter k 368453537 ∧
    iter k 326266642 ≠ iter k 2936399777 ∧
    iter k 20966567698 ≠ iter k 188699109281 ∧
    iter k 41728372498 ≠ iter k 375555352481 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ138
