set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 360.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 360, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 360 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 360.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ360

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










/-- Cell 0 at j = 360: u = 0 + 360*2 = 720, B = 414802, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 414802 = 1 ∧ iter 152 3733217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414802 ↔ P 3733217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 31571. -/
theorem cell0_meet : iter 37 414802 = iter 37 3733217 := by
  decide +kernel
/-- Cell 1 at j = 360: u = 1 + 360*4 = 1441, B = 830098, arrivals 91/107. -/
theorem cell1_arrivals :
    iter 91 830098 = 1 ∧ iter 107 7470881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 830098 ↔ P 7470881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 830098 = iter 106 7470881 := by
  decide +kernel
/-- Cell 2 at j = 360: u = 7 + 360*8 = 2887, B = 1662994, arrivals 135/70. -/
theorem cell2_arrivals :
    iter 135 1662994 = 1 ∧ iter 70 14966945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1662994 ↔ P 14966945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1662994 ≠ iter k 14966945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 360: u = 11 + 360*16 = 5771, B = 3324178, arrivals 79/144. -/
theorem cell3_arrivals :
    iter 79 3324178 = 1 ∧ iter 144 29917601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3324178 ↔ P 29917601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3324178 ≠ iter k 29917601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 360: u = 19 + 360*32 = 11539, B = 6646546, arrivals 118/110. -/
theorem cell4_arrivals :
    iter 118 6646546 = 1 ∧ iter 110 59818913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6646546 ↔ P 59818913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 6646546 = iter 117 59818913 := by
  decide +kernel
/-- Cell 5 at j = 360: u = 3 + 360*64 = 23043, B = 13272850, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 13272850 = 1 ∧ iter 157 119455649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13272850 ↔ P 119455649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 299315. -/
theorem cell5_meet : iter 34 13272850 = iter 34 119455649 := by
  decide +kernel
/-- Cell 6 at j = 360: u = 99 + 360*128 = 46179, B = 26599186, arrivals 120/74. -/
theorem cell6_arrivals :
    iter 120 26599186 = 1 ∧ iter 74 239392673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26599186 ↔ P 239392673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 26599186 = iter 119 239392673 := by
  decide +kernel
/-- Cell 7 at j = 360: u = 35 + 360*256 = 92195, B = 53104402, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 53104402 = 1 ∧ iter 75 477939617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53104402 ↔ P 477939617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5316437. -/
theorem cell7_meet : iter 16 53104402 = iter 16 477939617 := by
  decide +kernel
/-- Cell 8 at j = 360: u = 419 + 360*512 = 184739, B = 106409746, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 106409746 = 1 ∧ iter 130 957687713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106409746 ↔ P 957687713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 7989743. -/
theorem cell8_meet : iter 18 106409746 = iter 18 957687713 := by
  decide +kernel
/-- Cell 9 at j = 360: u = 675 + 360*1024 = 369315, B = 212725522, arrivals 99/131. -/
theorem cell9_arrivals :
    iter 99 212725522 = 1 ∧ iter 131 1914529697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212725522 ↔ P 1914529697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 212725522 = iter 130 1914529697 := by
  decide +kernel
/-- Cell 10 at j = 360: u = 163 + 360*2048 = 737443, B = 424767250, arrivals 86/162. -/
theorem cell10_arrivals :
    iter 86 424767250 = 1 ∧ iter 162 3822905249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424767250 ↔ P 3822905249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 424767250 = iter 161 3822905249 := by
  decide +kernel
/-- Cell 11 at j = 360: u = 1187 + 360*4096 = 1475747, B = 850030354, arrivals 101/190. -/
theorem cell11_arrivals :
    iter 101 850030354 = 1 ∧ iter 190 7650273185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 850030354 ↔ P 7650273185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 850030354 ≠ iter k 7650273185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 360: u = 7331 + 360*8192 = 2956451, B = 1702915858, arrivals 126/118. -/
theorem cell12_arrivals :
    iter 126 1702915858 = 1 ∧ iter 118 15326242721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702915858 ↔ P 15326242721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 1702915858 = iter 125 15326242721 := by
  decide +kernel
/-- Cell 13 at j = 360: u = 3235 + 360*16384 = 5901475, B = 3399249682, arrivals 230/127. -/
theorem cell13_arrivals :
    iter 230 3399249682 = 1 ∧ iter 127 30593247137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3399249682 ↔ P 30593247137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3399249682 ≠ iter k 30593247137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 360: u = 11427 + 360*32768 = 11807907, B = 6801354514, arrivals 82/82. -/
theorem cell14_arrivals :
    iter 82 6801354514 = 1 ∧ iter 82 61212190625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6801354514 ↔ P 61212190625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 22722410. -/
theorem cell14_meet : iter 32 6801354514 = iter 32 61212190625 := by
  decide +kernel
/-- Cell 16 at j = 360: u = 27811 + 360*131072 = 47213731, B = 27195109138, arrivals 111/233. -/
theorem cell16_arrivals :
    iter 111 27195109138 = 1 ∧ iter 233 244755982241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27195109138 ↔ P 244755982241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 27195109138 = iter 232 244755982241 := by
  decide +kernel
/-- Cell 17 at j = 360: u = 224419 + 360*262144 = 94596259, B = 54487445266, arrivals 215/169. -/
theorem cell17_arrivals :
    iter 215 54487445266 = 1 ∧ iter 169 490387007393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54487445266 ↔ P 490387007393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 54487445266 = iter 214 490387007393 := by
  decide +kernel
/-- Cell 18 at j = 360: u = 93347 + 360*524288 = 188837027, B = 108770127634, arrivals 132/132. -/
theorem cell18_arrivals :
    iter 132 108770127634 = 1 ∧ iter 132 978931148705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108770127634 ↔ P 978931148705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 35, value 15141098. -/
theorem cell18_meet : iter 35 108770127634 = iter 35 978931148705 := by
  decide +kernel
/-- Cell 28 at j = 360: u = 409824419 + 360*452984832 = 163484363939, B = 94166993628946, arrivals 286/286. -/
theorem cell28_arrivals :
    iter 286 94166993628946 = 1 ∧ iter 286 847502942660513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94166993628946 ↔ P 847502942660513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 66360776546. -/
theorem cell28_meet : iter 39 94166993628946 = iter 39 847502942660513 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 360: [2, 3, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1662994 ≠ iter k 14966945 ∧
    iter k 3324178 ≠ iter k 29917601 ∧
    iter k 850030354 ≠ iter k 7650273185 ∧
    iter k 3399249682 ≠ iter k 30593247137 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ360
