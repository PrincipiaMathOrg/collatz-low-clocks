set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2830.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2830, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2830 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2830.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2830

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










/-- Cell 0 at j = 2830: u = 0 + 2830*2 = 5660, B = 3260242, arrivals 98/128. -/
theorem cell0_arrivals :
    iter 98 3260242 = 1 ∧ iter 128 29342177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3260242 ↔ P 29342177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3260242 = iter 127 29342177 := by
  decide +kernel
/-- Cell 1 at j = 2830: u = 1 + 2830*4 = 11321, B = 6520978, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 6520978 = 1 ∧ iter 72 58688801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6520978 ↔ P 58688801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 367220. -/
theorem cell1_meet : iter 20 6520978 = iter 20 58688801 := by
  decide +kernel
/-- Cell 2 at j = 2830: u = 7 + 2830*8 = 22647, B = 13044754, arrivals 100/260. -/
theorem cell2_arrivals :
    iter 100 13044754 = 1 ∧ iter 260 117402785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13044754 ↔ P 117402785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 259, value 2. -/
theorem cell2_meet : iter 259 13044754 = iter 259 117402785 := by
  decide +kernel
/-- Cell 3 at j = 2830: u = 11 + 2830*16 = 45291, B = 26087698, arrivals 169/223. -/
theorem cell3_arrivals :
    iter 169 26087698 = 1 ∧ iter 223 234789281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26087698 ↔ P 234789281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 222, value 2. -/
theorem cell3_meet : iter 222 26087698 = iter 222 234789281 := by
  decide +kernel
/-- Cell 4 at j = 2830: u = 19 + 2830*32 = 90579, B = 52173586, arrivals 121/121. -/
theorem cell4_arrivals :
    iter 121 52173586 = 1 ∧ iter 121 469562273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52173586 ↔ P 469562273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 99, value 533. -/
theorem cell4_meet : iter 99 52173586 = iter 99 469562273 := by
  decide +kernel
/-- Cell 5 at j = 2830: u = 3 + 2830*64 = 181123, B = 104326930, arrivals 160/160. -/
theorem cell5_arrivals :
    iter 160 104326930 = 1 ∧ iter 160 938942369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104326930 ↔ P 938942369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 983. -/
theorem cell5_meet : iter 69 104326930 = iter 69 938942369 := by
  decide +kernel
/-- Cell 6 at j = 2830: u = 99 + 2830*128 = 362339, B = 208707346, arrivals 104/123. -/
theorem cell6_arrivals :
    iter 104 208707346 = 1 ∧ iter 123 1878366113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208707346 ↔ P 1878366113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208707346 ≠ iter k 1878366113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2830: u = 35 + 2830*256 = 724515, B = 417320722, arrivals 227/227. -/
theorem cell7_arrivals :
    iter 227 417320722 = 1 ∧ iter 227 3755886497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417320722 ↔ P 3755886497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 508190456. -/
theorem cell7_meet : iter 33 417320722 = iter 33 3755886497 := by
  decide +kernel
/-- Cell 8 at j = 2830: u = 419 + 2830*512 = 1449379, B = 834842386, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 834842386 = 1 ∧ iter 125 7513581473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834842386 ↔ P 7513581473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 94025819. -/
theorem cell8_meet : iter 19 834842386 = iter 19 7513581473 := by
  decide +kernel
/-- Cell 9 at j = 2830: u = 675 + 2830*1024 = 2898595, B = 1669590802, arrivals 145/126. -/
theorem cell9_arrivals :
    iter 145 1669590802 = 1 ∧ iter 126 15026317217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1669590802 ↔ P 15026317217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1669590802 ≠ iter k 15026317217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2830: u = 163 + 2830*2048 = 5796003, B = 3338497810, arrivals 89/127. -/
theorem cell10_arrivals :
    iter 89 3338497810 = 1 ∧ iter 127 30046480289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3338497810 ↔ P 30046480289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 2. -/
theorem cell10_meet : iter 126 3338497810 = iter 126 30046480289 := by
  decide +kernel
/-- Cell 11 at j = 2830: u = 1187 + 2830*4096 = 11592867, B = 6677491474, arrivals 185/128. -/
theorem cell11_arrivals :
    iter 185 6677491474 = 1 ∧ iter 128 60097423265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6677491474 ↔ P 60097423265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6677491474 ≠ iter k 60097423265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2830: u = 7331 + 2830*8192 = 23190691, B = 13357838098, arrivals 110/140. -/
theorem cell12_arrivals :
    iter 110 13357838098 = 1 ∧ iter 140 120220542881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13357838098 ↔ P 120220542881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 13357838098 = iter 139 120220542881 := by
  decide +kernel
/-- Cell 13 at j = 2830: u = 3235 + 2830*16384 = 46369955, B = 26709094162, arrivals 130/214. -/
theorem cell13_arrivals :
    iter 130 26709094162 = 1 ∧ iter 214 240381847457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26709094162 ↔ P 240381847457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 26709094162 = iter 213 240381847457 := by
  decide +kernel
/-- Cell 14 at j = 2830: u = 11427 + 2830*32768 = 92744867, B = 53421043474, arrivals 131/226. -/
theorem cell14_arrivals :
    iter 131 53421043474 = 1 ∧ iter 226 480789391265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53421043474 ↔ P 480789391265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53421043474 ≠ iter k 480789391265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2830: u = 27811 + 2830*131072 = 370961571, B = 213673864978, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 213673864978 = 1 ∧ iter 160 1923064784801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213673864978 ↔ P 1923064784801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 1290755. -/
theorem cell16_meet : iter 95 213673864978 = iter 95 1923064784801 := by
  decide +kernel
/-- Cell 17 at j = 2830: u = 224419 + 2830*262144 = 742091939, B = 427444956946, arrivals 153/302. -/
theorem cell17_arrivals :
    iter 153 427444956946 = 1 ∧ iter 302 3847004612513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427444956946 ↔ P 3847004612513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 427444956946 ≠ iter k 3847004612513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2830: u = 93347 + 2830*524288 = 1483828387, B = 854685150994, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 854685150994 = 1 ∧ iter 135 7692166358945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854685150994 ↔ P 7692166358945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 2099. -/
theorem cell18_meet : iter 92 854685150994 = iter 92 7692166358945 := by
  decide +kernel
/-- Cell 28 at j = 2830: u = 409824419 + 2830*452984832 = 1282356898979, B = 738637573811986, arrivals 308/224. -/
theorem cell28_arrivals :
    iter 308 738637573811986 = 1 ∧ iter 224 6647738164307873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738637573811986 ↔ P 6647738164307873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 738637573811986 = iter 307 6647738164307873 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2830: [6, 9, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 208707346 ≠ iter k 1878366113 ∧
    iter k 1669590802 ≠ iter k 15026317217 ∧
    iter k 6677491474 ≠ iter k 60097423265 ∧
    iter k 53421043474 ≠ iter k 480789391265 ∧
    iter k 427444956946 ≠ iter k 3847004612513 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2830
