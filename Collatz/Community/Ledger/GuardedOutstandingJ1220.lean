set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1220.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1220, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1220 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1220.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1220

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










/-- Cell 0 at j = 1220: u = 0 + 1220*2 = 2440, B = 1405522, arrivals 73/111. -/
theorem cell0_arrivals :
    iter 73 1405522 = 1 ∧ iter 111 12649697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1405522 ↔ P 12649697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1405522 = iter 110 12649697 := by
  decide +kernel
/-- Cell 1 at j = 1220: u = 1 + 1220*4 = 4881, B = 2811538, arrivals 104/77. -/
theorem cell1_arrivals :
    iter 104 2811538 = 1 ∧ iter 77 25303841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2811538 ↔ P 25303841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2811538 ≠ iter k 25303841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1220: u = 7 + 1220*8 = 9767, B = 5625874, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 5625874 = 1 ∧ iter 113 50632865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5625874 ↔ P 50632865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 475220. -/
theorem cell2_meet : iter 21 5625874 = iter 21 50632865 := by
  decide +kernel
/-- Cell 3 at j = 1220: u = 11 + 1220*16 = 19531, B = 11249938, arrivals 217/122. -/
theorem cell3_arrivals :
    iter 217 11249938 = 1 ∧ iter 122 101249441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11249938 ↔ P 101249441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11249938 ≠ iter k 101249441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1220: u = 19 + 1220*32 = 39059, B = 22498066, arrivals 77/77. -/
theorem cell4_arrivals :
    iter 77 22498066 = 1 ∧ iter 77 202482593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22498066 ↔ P 202482593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 40133. -/
theorem cell4_meet : iter 44 22498066 = iter 44 202482593 := by
  decide +kernel
/-- Cell 5 at j = 1220: u = 3 + 1220*64 = 78083, B = 44975890, arrivals 208/124. -/
theorem cell5_arrivals :
    iter 208 44975890 = 1 ∧ iter 124 404783009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44975890 ↔ P 404783009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 207, value 2. -/
theorem cell5_meet : iter 207 44975890 = iter 207 404783009 := by
  decide +kernel
/-- Cell 6 at j = 1220: u = 99 + 1220*128 = 156259, B = 90005266, arrivals 109/182. -/
theorem cell6_arrivals :
    iter 109 90005266 = 1 ∧ iter 182 810047393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90005266 ↔ P 810047393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 90005266 ≠ iter k 810047393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1220: u = 35 + 1220*256 = 312355, B = 179916562, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 179916562 = 1 ∧ iter 118 1619249057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179916562 ↔ P 1619249057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18011972. -/
theorem cell7_meet : iter 16 179916562 = iter 16 1619249057 := by
  decide +kernel
/-- Cell 8 at j = 1220: u = 419 + 1220*512 = 625059, B = 360034066, arrivals 146/184. -/
theorem cell8_arrivals :
    iter 146 360034066 = 1 ∧ iter 184 3240306593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360034066 ↔ P 3240306593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 360034066 = iter 183 3240306593 := by
  decide +kernel
/-- Cell 9 at j = 1220: u = 675 + 1220*1024 = 1249955, B = 719974162, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 719974162 = 1 ∧ iter 196 6479767457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 719974162 ↔ P 6479767457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 8668991. -/
theorem cell9_meet : iter 46 719974162 = iter 46 6479767457 := by
  decide +kernel
/-- Cell 10 at j = 1220: u = 163 + 1220*2048 = 2498723, B = 1439264530, arrivals 113/197. -/
theorem cell10_arrivals :
    iter 113 1439264530 = 1 ∧ iter 197 12953380769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1439264530 ↔ P 12953380769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1439264530 = iter 196 12953380769 := by
  decide +kernel
/-- Cell 11 at j = 1220: u = 1187 + 1220*4096 = 4998307, B = 2879024914, arrivals 187/152. -/
theorem cell11_arrivals :
    iter 187 2879024914 = 1 ∧ iter 152 25911224225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2879024914 ↔ P 25911224225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2879024914 ≠ iter k 25911224225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1220: u = 7331 + 1220*8192 = 10001571, B = 5760904978, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 5760904978 = 1 ∧ iter 131 51848144801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5760904978 ↔ P 51848144801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 81380. -/
theorem cell12_meet : iter 70 5760904978 = iter 70 51848144801 := by
  decide +kernel
/-- Cell 13 at j = 1220: u = 3235 + 1220*16384 = 19991715, B = 11515227922, arrivals 216/216. -/
theorem cell13_arrivals :
    iter 216 11515227922 = 1 ∧ iter 216 103637051297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11515227922 ↔ P 103637051297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 3827. -/
theorem cell13_meet : iter 161 11515227922 = iter 161 103637051297 := by
  decide +kernel
/-- Cell 14 at j = 1220: u = 11427 + 1220*32768 = 39988387, B = 23033310994, arrivals 228/155. -/
theorem cell14_arrivals :
    iter 228 23033310994 = 1 ∧ iter 155 207299798945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23033310994 ↔ P 207299798945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23033310994 ≠ iter k 207299798945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1220: u = 27811 + 1220*131072 = 159935651, B = 92122935058, arrivals 219/157. -/
theorem cell16_arrivals :
    iter 219 92122935058 = 1 ∧ iter 157 829106415521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92122935058 ↔ P 829106415521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 92122935058 = iter 218 829106415521 := by
  decide +kernel
/-- Cell 17 at j = 1220: u = 224419 + 1220*262144 = 320040099, B = 184343097106, arrivals 155/212. -/
theorem cell17_arrivals :
    iter 155 184343097106 = 1 ∧ iter 212 1659087873953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184343097106 ↔ P 1659087873953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 184343097106 ≠ iter k 1659087873953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1220: u = 93347 + 1220*524288 = 639724707, B = 368481431314, arrivals 137/175. -/
theorem cell18_arrivals :
    iter 137 368481431314 = 1 ∧ iter 175 3316332881825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368481431314 ↔ P 3316332881825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 368481431314 = iter 174 3316332881825 := by
  decide +kernel
/-- Cell 28 at j = 1220: u = 409824419 + 1220*452984832 = 553051319459, B = 318557560008466, arrivals 207/278. -/
theorem cell28_arrivals :
    iter 207 318557560008466 = 1 ∧ iter 278 2867018040076193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318557560008466 ↔ P 2867018040076193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 318557560008466 ≠ iter k 2867018040076193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1220: [1, 3, 6, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2811538 ≠ iter k 25303841 ∧
    iter k 11249938 ≠ iter k 101249441 ∧
    iter k 90005266 ≠ iter k 810047393 ∧
    iter k 2879024914 ≠ iter k 25911224225 ∧
    iter k 23033310994 ≠ iter k 207299798945 ∧
    iter k 184343097106 ≠ iter k 1659087873953 ∧
    iter k 318557560008466 ≠ iter k 2867018040076193 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1220
