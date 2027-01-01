set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3989.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3989, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3989 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3989.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3989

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










/-- Cell 0 at j = 3989: u = 0 + 3989*2 = 7978, B = 4595410, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 4595410 = 1 ∧ iter 165 41358689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4595410 ↔ P 41358689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4595410 ≠ iter k 41358689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3989: u = 1 + 3989*4 = 15957, B = 9191314, arrivals 120/231. -/
theorem cell1_arrivals :
    iter 120 9191314 = 1 ∧ iter 231 82721825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9191314 ↔ P 82721825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9191314 ≠ iter k 82721825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3989: u = 7 + 3989*8 = 31919, B = 18385426, arrivals 110/129. -/
theorem cell2_arrivals :
    iter 110 18385426 = 1 ∧ iter 129 165468833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18385426 ↔ P 165468833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18385426 ≠ iter k 165468833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3989: u = 11 + 3989*16 = 63835, B = 36769042, arrivals 141/111. -/
theorem cell3_arrivals :
    iter 141 36769042 = 1 ∧ iter 111 330921377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36769042 ↔ P 330921377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 36769042 = iter 140 330921377 := by
  decide +kernel
/-- Cell 4 at j = 3989: u = 19 + 3989*32 = 127667, B = 73536274, arrivals 150/112. -/
theorem cell4_arrivals :
    iter 150 73536274 = 1 ∧ iter 112 661826465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73536274 ↔ P 661826465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 73536274 = iter 149 661826465 := by
  decide +kernel
/-- Cell 5 at j = 3989: u = 3 + 3989*64 = 255299, B = 147052306, arrivals 151/97. -/
theorem cell5_arrivals :
    iter 151 147052306 = 1 ∧ iter 97 1323470753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147052306 ↔ P 1323470753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 147052306 = iter 150 1323470753 := by
  decide +kernel
/-- Cell 6 at j = 3989: u = 99 + 3989*128 = 510691, B = 294158098, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 294158098 = 1 ∧ iter 171 2647422881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294158098 ↔ P 2647422881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 159204305. -/
theorem cell6_meet : iter 31 294158098 = iter 31 2647422881 := by
  decide +kernel
/-- Cell 7 at j = 3989: u = 35 + 3989*256 = 1021219, B = 588222226, arrivals 218/218. -/
theorem cell7_arrivals :
    iter 218 588222226 = 1 ∧ iter 218 5294000033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588222226 ↔ P 5294000033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 52, value 2987975. -/
theorem cell7_meet : iter 52 588222226 = iter 52 5294000033 := by
  decide +kernel
/-- Cell 8 at j = 3989: u = 419 + 3989*512 = 2042787, B = 1176645394, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1176645394 = 1 ∧ iter 127 10589808545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1176645394 ↔ P 10589808545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 49695779. -/
theorem cell8_meet : iter 22 1176645394 = iter 22 10589808545 := by
  decide +kernel
/-- Cell 9 at j = 3989: u = 675 + 3989*1024 = 4085411, B = 2353196818, arrivals 277/277. -/
theorem cell9_arrivals :
    iter 277 2353196818 = 1 ∧ iter 277 21178771361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2353196818 ↔ P 21178771361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 5241143. -/
theorem cell9_meet : iter 31 2353196818 = iter 31 21178771361 := by
  decide +kernel
/-- Cell 10 at j = 3989: u = 163 + 3989*2048 = 8169635, B = 4705709842, arrivals 194/240. -/
theorem cell10_arrivals :
    iter 194 4705709842 = 1 ∧ iter 240 42351388577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4705709842 ↔ P 42351388577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 239, value 2. -/
theorem cell10_meet : iter 239 4705709842 = iter 239 42351388577 := by
  decide +kernel
/-- Cell 11 at j = 3989: u = 1187 + 3989*4096 = 16340131, B = 9411915538, arrivals 241/103. -/
theorem cell11_arrivals :
    iter 241 9411915538 = 1 ∧ iter 103 84707239841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9411915538 ↔ P 84707239841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 9411915538 = iter 240 84707239841 := by
  decide +kernel
/-- Cell 12 at j = 3989: u = 7331 + 3989*8192 = 32685219, B = 18826686226, arrivals 120/223. -/
theorem cell12_arrivals :
    iter 120 18826686226 = 1 ∧ iter 223 169440176033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18826686226 ↔ P 169440176033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18826686226 ≠ iter k 169440176033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3989: u = 3235 + 3989*16384 = 65359011, B = 37646790418, arrivals 121/167. -/
theorem cell13_arrivals :
    iter 121 37646790418 = 1 ∧ iter 167 338821113761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37646790418 ↔ P 338821113761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 37646790418 = iter 166 338821113761 := by
  decide +kernel
/-- Cell 14 at j = 3989: u = 11427 + 3989*32768 = 130722979, B = 75296435986, arrivals 225/160. -/
theorem cell14_arrivals :
    iter 225 75296435986 = 1 ∧ iter 160 677667923873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75296435986 ↔ P 677667923873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75296435986 ≠ iter k 677667923873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3989: u = 27811 + 3989*131072 = 522874019, B = 301175435026, arrivals 135/227. -/
theorem cell16_arrivals :
    iter 135 301175435026 = 1 ∧ iter 227 2710578915233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301175435026 ↔ P 2710578915233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 226, value 2. -/
theorem cell16_meet : iter 226 301175435026 = iter 226 2710578915233 := by
  decide +kernel
/-- Cell 17 at j = 3989: u = 224419 + 3989*262144 = 1045916835, B = 602448097042, arrivals 255/201. -/
theorem cell17_arrivals :
    iter 255 602448097042 = 1 ∧ iter 201 5422032873377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602448097042 ↔ P 5422032873377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 254, value 2. -/
theorem cell17_meet : iter 254 602448097042 = iter 254 5422032873377 := by
  decide +kernel
/-- Cell 18 at j = 3989: u = 93347 + 3989*524288 = 2091478179, B = 1204691431186, arrivals 145/172. -/
theorem cell18_arrivals :
    iter 145 1204691431186 = 1 ∧ iter 172 10842222880673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1204691431186 ↔ P 10842222880673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1204691431186 ≠ iter k 10842222880673 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3989: u = 409824419 + 3989*452984832 = 1807366319267, B = 1041042999897874, arrivals 215/245. -/
theorem cell28_arrivals :
    iter 215 1041042999897874 = 1 ∧ iter 245 9369386999080865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041042999897874 ↔ P 9369386999080865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 1041042999897874 = iter 244 9369386999080865 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3989: [0, 1, 2, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4595410 ≠ iter k 41358689 ∧
    iter k 9191314 ≠ iter k 82721825 ∧
    iter k 18385426 ≠ iter k 165468833 ∧
    iter k 18826686226 ≠ iter k 169440176033 ∧
    iter k 75296435986 ≠ iter k 677667923873 ∧
    iter k 1204691431186 ≠ iter k 10842222880673 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3989
