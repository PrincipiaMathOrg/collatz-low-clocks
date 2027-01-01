set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3643.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3643, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3643 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3643.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3643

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










/-- Cell 0 at j = 3643: u = 0 + 3643*2 = 7286, B = 4196818, arrivals 73/92. -/
theorem cell0_arrivals :
    iter 73 4196818 = 1 ∧ iter 92 37771361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4196818 ↔ P 37771361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4196818 ≠ iter k 37771361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3643: u = 1 + 3643*4 = 14573, B = 8394130, arrivals 58/150. -/
theorem cell1_arrivals :
    iter 58 8394130 = 1 ∧ iter 150 75547169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8394130 ↔ P 75547169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8394130 = iter 149 75547169 := by
  decide +kernel
/-- Cell 2 at j = 3643: u = 7 + 3643*8 = 29151, B = 16791058, arrivals 94/124. -/
theorem cell2_arrivals :
    iter 94 16791058 = 1 ∧ iter 124 151119521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16791058 ↔ P 151119521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16791058 = iter 123 151119521 := by
  decide +kernel
/-- Cell 3 at j = 3643: u = 11 + 3643*16 = 58299, B = 33580306, arrivals 236/236. -/
theorem cell3_arrivals :
    iter 236 33580306 = 1 ∧ iter 236 302222753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33580306 ↔ P 302222753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 3589994. -/
theorem cell3_meet : iter 27 33580306 = iter 27 302222753 := by
  decide +kernel
/-- Cell 4 at j = 3643: u = 19 + 3643*32 = 116595, B = 67158802, arrivals 77/180. -/
theorem cell4_arrivals :
    iter 77 67158802 = 1 ∧ iter 180 604429217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67158802 ↔ P 604429217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67158802 ≠ iter k 604429217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3643: u = 3 + 3643*64 = 233155, B = 134297362, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 134297362 = 1 ∧ iter 97 1208676257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134297362 ↔ P 1208676257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 539012. -/
theorem cell5_meet : iter 46 134297362 = iter 46 1208676257 := by
  decide +kernel
/-- Cell 6 at j = 3643: u = 99 + 3643*128 = 466403, B = 268648210, arrivals 163/209. -/
theorem cell6_arrivals :
    iter 163 268648210 = 1 ∧ iter 209 2417833889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268648210 ↔ P 2417833889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 268648210 = iter 208 2417833889 := by
  decide +kernel
/-- Cell 7 at j = 3643: u = 35 + 3643*256 = 932643, B = 537202450, arrivals 183/202. -/
theorem cell7_arrivals :
    iter 183 537202450 = 1 ∧ iter 202 4834822049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537202450 ↔ P 4834822049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 537202450 ≠ iter k 4834822049 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3643: u = 419 + 3643*512 = 1865635, B = 1074605842, arrivals 130/157. -/
theorem cell8_arrivals :
    iter 130 1074605842 = 1 ∧ iter 157 9671452577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074605842 ↔ P 9671452577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1074605842 ≠ iter k 9671452577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3643: u = 675 + 3643*1024 = 3731107, B = 2149117714, arrivals 166/250. -/
theorem cell9_arrivals :
    iter 166 2149117714 = 1 ∧ iter 250 19342059425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2149117714 ↔ P 19342059425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 249, value 2. -/
theorem cell9_meet : iter 249 2149117714 = iter 249 19342059425 := by
  decide +kernel
/-- Cell 10 at j = 3643: u = 163 + 3643*2048 = 7461027, B = 4297551634, arrivals 205/205. -/
theorem cell10_arrivals :
    iter 205 4297551634 = 1 ∧ iter 205 38677964705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4297551634 ↔ P 38677964705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 695. -/
theorem cell10_meet : iter 124 4297551634 = iter 124 38677964705 := by
  decide +kernel
/-- Cell 11 at j = 3643: u = 1187 + 3643*4096 = 14922915, B = 8595599122, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8595599122 = 1 ∧ iter 130 77360392097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8595599122 ↔ P 77360392097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 2874917. -/
theorem cell11_meet : iter 48 8595599122 = iter 48 77360392097 := by
  decide +kernel
/-- Cell 12 at j = 3643: u = 7331 + 3643*8192 = 29850787, B = 17194053394, arrivals 142/104. -/
theorem cell12_arrivals :
    iter 142 17194053394 = 1 ∧ iter 104 154746480545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17194053394 ↔ P 154746480545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 141, value 2. -/
theorem cell12_meet : iter 141 17194053394 = iter 141 154746480545 := by
  decide +kernel
/-- Cell 13 at j = 3643: u = 3235 + 3643*16384 = 59690147, B = 34381524754, arrivals 208/189. -/
theorem cell13_arrivals :
    iter 208 34381524754 = 1 ∧ iter 189 309433722785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34381524754 ↔ P 309433722785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34381524754 ≠ iter k 309433722785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3643: u = 11427 + 3643*32768 = 119385251, B = 68765904658, arrivals 209/255. -/
theorem cell14_arrivals :
    iter 209 68765904658 = 1 ∧ iter 255 618893141921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68765904658 ↔ P 618893141921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 254, value 2. -/
theorem cell14_meet : iter 254 68765904658 = iter 254 618893141921 := by
  decide +kernel
/-- Cell 16 at j = 3643: u = 27811 + 3643*131072 = 477523107, B = 275053309714, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 275053309714 = 1 ∧ iter 192 2475479787425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275053309714 ↔ P 2475479787425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 544542842. -/
theorem cell16_meet : iter 28 275053309714 = iter 28 2475479787425 := by
  decide +kernel
/-- Cell 17 at j = 3643: u = 224419 + 3643*262144 = 955215011, B = 550203846418, arrivals 188/174. -/
theorem cell17_arrivals :
    iter 188 550203846418 = 1 ∧ iter 174 4951834617761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 550203846418 ↔ P 4951834617761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 550203846418 = iter 187 4951834617761 := by
  decide +kernel
/-- Cell 18 at j = 3643: u = 93347 + 3643*524288 = 1910074531, B = 1100202929938, arrivals 110/213. -/
theorem cell18_arrivals :
    iter 110 1100202929938 = 1 ∧ iter 213 9901826369441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100202929938 ↔ P 9901826369441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1100202929938 ≠ iter k 9901826369441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3643: u = 409824419 + 3643*452984832 = 1650633567395, B = 950764934819602, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 950764934819602 = 1 ∧ iter 256 8556884413376417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950764934819602 ↔ P 8556884413376417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 150924079397. -/
theorem cell28_meet : iter 57 950764934819602 = iter 57 8556884413376417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3643: [0, 4, 7, 8, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4196818 ≠ iter k 37771361 ∧
    iter k 67158802 ≠ iter k 604429217 ∧
    iter k 537202450 ≠ iter k 4834822049 ∧
    iter k 1074605842 ≠ iter k 9671452577 ∧
    iter k 34381524754 ≠ iter k 309433722785 ∧
    iter k 1100202929938 ≠ iter k 9901826369441 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3643
