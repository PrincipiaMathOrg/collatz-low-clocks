set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2121.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2121, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2121 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2121.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2121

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










/-- Cell 0 at j = 2121: u = 0 + 2121*2 = 4242, B = 2443474, arrivals 69/126. -/
theorem cell0_arrivals :
    iter 69 2443474 = 1 ∧ iter 126 21991265 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2443474 ↔ P 21991265 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2443474 ≠ iter k 21991265 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2121: u = 1 + 2121*4 = 8485, B = 4887442, arrivals 130/78. -/
theorem cell1_arrivals :
    iter 130 4887442 = 1 ∧ iter 78 43986977 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4887442 ↔ P 43986977 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4887442 = iter 129 43986977 := by
  decide +kernel
/-- Cell 2 at j = 2121: u = 7 + 2121*8 = 16975, B = 9777682, arrivals 79/155. -/
theorem cell2_arrivals :
    iter 79 9777682 = 1 ∧ iter 155 87999137 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9777682 ↔ P 87999137 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 9777682 = iter 154 87999137 := by
  decide +kernel
/-- Cell 3 at j = 2121: u = 11 + 2121*16 = 33947, B = 19553554, arrivals 80/80. -/
theorem cell3_arrivals :
    iter 80 19553554 = 1 ∧ iter 80 175981985 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19553554 ↔ P 175981985 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 139520. -/
theorem cell3_meet : iter 42 19553554 = iter 42 175981985 := by
  decide +kernel
/-- Cell 4 at j = 2121: u = 19 + 2121*32 = 67891, B = 39105298, arrivals 146/146. -/
theorem cell4_arrivals :
    iter 146 39105298 = 1 ∧ iter 146 351947681 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39105298 ↔ P 351947681 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 17921. -/
theorem cell4_meet : iter 84 39105298 = iter 84 351947681 := by
  decide +kernel
/-- Cell 5 at j = 2121: u = 3 + 2121*64 = 135747, B = 78190354, arrivals 82/74. -/
theorem cell5_arrivals :
    iter 82 78190354 = 1 ∧ iter 74 703713185 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78190354 ↔ P 703713185 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 81, value 2. -/
theorem cell5_meet : iter 81 78190354 = iter 81 703713185 := by
  decide +kernel
/-- Cell 6 at j = 2121: u = 99 + 2121*128 = 271587, B = 156434194, arrivals 132/132. -/
theorem cell6_arrivals :
    iter 132 156434194 = 1 ∧ iter 132 1407907745 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156434194 ↔ P 1407907745 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 26428079. -/
theorem cell6_meet : iter 20 156434194 = iter 20 1407907745 := by
  decide +kernel
/-- Cell 7 at j = 2121: u = 35 + 2121*256 = 543011, B = 312774418, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 312774418 = 1 ∧ iter 122 2814969761 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312774418 ↔ P 2814969761 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 46969139. -/
theorem cell7_meet : iter 17 312774418 = iter 17 2814969761 := by
  decide +kernel
/-- Cell 8 at j = 2121: u = 419 + 2121*512 = 1086371, B = 625749778, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 625749778 = 1 ∧ iter 134 5631748001 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625749778 ↔ P 5631748001 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 35238170. -/
theorem cell8_meet : iter 20 625749778 = iter 20 5631748001 := by
  decide +kernel
/-- Cell 9 at j = 2121: u = 675 + 2121*1024 = 2172579, B = 1251405586, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1251405586 = 1 ∧ iter 135 11262650273 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1251405586 ↔ P 11262650273 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 35235524. -/
theorem cell9_meet : iter 21 1251405586 = iter 21 11262650273 := by
  decide +kernel
/-- Cell 10 at j = 2121: u = 163 + 2121*2048 = 4343971, B = 2502127378, arrivals 163/171. -/
theorem cell10_arrivals :
    iter 163 2502127378 = 1 ∧ iter 171 22519146401 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2502127378 ↔ P 22519146401 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2502127378 = iter 170 22519146401 := by
  decide +kernel
/-- Cell 11 at j = 2121: u = 1187 + 2121*4096 = 8688803, B = 5004750610, arrivals 156/140. -/
theorem cell11_arrivals :
    iter 156 5004750610 = 1 ∧ iter 140 45042755489 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5004750610 ↔ P 45042755489 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 5004750610 = iter 155 45042755489 := by
  decide +kernel
/-- Cell 12 at j = 2121: u = 7331 + 2121*8192 = 17382563, B = 10012356370, arrivals 127/249. -/
theorem cell12_arrivals :
    iter 127 10012356370 = 1 ∧ iter 249 90111207329 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10012356370 ↔ P 90111207329 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 248, value 2. -/
theorem cell12_meet : iter 248 10012356370 = iter 248 90111207329 := by
  decide +kernel
/-- Cell 13 at j = 2121: u = 3235 + 2121*16384 = 34753699, B = 20018130706, arrivals 158/158. -/
theorem cell13_arrivals :
    iter 158 20018130706 = 1 ∧ iter 158 180163176353 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20018130706 ↔ P 180163176353 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 120926. -/
theorem cell13_meet : iter 95 20018130706 = iter 95 180163176353 := by
  decide +kernel
/-- Cell 14 at j = 2121: u = 11427 + 2121*32768 = 69512355, B = 40039116562, arrivals 186/213. -/
theorem cell14_arrivals :
    iter 186 40039116562 = 1 ∧ iter 213 360352049057 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40039116562 ↔ P 360352049057 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 40039116562 ≠ iter k 360352049057 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2121: u = 27811 + 2121*131072 = 278031523, B = 160146157330, arrivals 93/131. -/
theorem cell16_arrivals :
    iter 93 160146157330 = 1 ∧ iter 131 1441315415969 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160146157330 ↔ P 1441315415969 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 160146157330 = iter 130 1441315415969 := by
  decide +kernel
/-- Cell 17 at j = 2121: u = 224419 + 2121*262144 = 556231843, B = 320389541650, arrivals 159/159. -/
theorem cell17_arrivals :
    iter 159 320389541650 = 1 ∧ iter 159 2883505874849 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320389541650 ↔ P 2883505874849 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 38143892. -/
theorem cell17_meet : iter 59 320389541650 = iter 59 2883505874849 := by
  decide +kernel
/-- Cell 18 at j = 2121: u = 93347 + 2121*524288 = 1112108195, B = 640574320402, arrivals 133/117. -/
theorem cell18_arrivals :
    iter 133 640574320402 = 1 ∧ iter 117 5765168883617 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640574320402 ↔ P 5765168883617 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 132, value 2. -/
theorem cell18_meet : iter 132 640574320402 = iter 132 5765168883617 := by
  decide +kernel
/-- Cell 28 at j = 2121: u = 409824419 + 2121*452984832 = 961190653091, B = 553645816180498, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 553645816180498 = 1 ∧ iter 222 4982812345624481 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553645816180498 ↔ P 4982812345624481 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 877864111112. -/
theorem cell28_meet : iter 41 553645816180498 = iter 41 4982812345624481 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2121: [0, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2443474 ≠ iter k 21991265 ∧
    iter k 40039116562 ≠ iter k 360352049057 :=
  ⟨cell0_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2121
