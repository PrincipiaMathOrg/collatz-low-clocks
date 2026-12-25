set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2183.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2183, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2183 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2183.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2183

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










/-- Cell 0 at j = 2183: u = 0 + 2183*2 = 4366, B = 2514898, arrivals 77/134. -/
theorem cell0_arrivals :
    iter 77 2514898 = 1 ∧ iter 134 22634081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2514898 ↔ P 22634081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2514898 ≠ iter k 22634081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2183: u = 1 + 2183*4 = 8733, B = 5030290, arrivals 89/78. -/
theorem cell1_arrivals :
    iter 89 5030290 = 1 ∧ iter 78 45272609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5030290 ↔ P 45272609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5030290 ≠ iter k 45272609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2183: u = 7 + 2183*8 = 17471, B = 10063378, arrivals 144/155. -/
theorem cell2_arrivals :
    iter 144 10063378 = 1 ∧ iter 155 90570401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10063378 ↔ P 90570401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10063378 ≠ iter k 90570401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2183: u = 11 + 2183*16 = 34939, B = 20124946, arrivals 156/183. -/
theorem cell3_arrivals :
    iter 156 20124946 = 1 ∧ iter 183 181124513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20124946 ↔ P 181124513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20124946 ≠ iter k 181124513 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2183: u = 19 + 2183*32 = 69875, B = 40248082, arrivals 157/249. -/
theorem cell4_arrivals :
    iter 157 40248082 = 1 ∧ iter 249 362232737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40248082 ↔ P 362232737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 248, value 2. -/
theorem cell4_meet : iter 248 40248082 = iter 248 362232737 := by
  decide +kernel
/-- Cell 5 at j = 2183: u = 3 + 2183*64 = 139715, B = 80475922, arrivals 223/223. -/
theorem cell5_arrivals :
    iter 223 80475922 = 1 ∧ iter 223 724283297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80475922 ↔ P 724283297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 3679121. -/
theorem cell5_meet : iter 52 80475922 = iter 52 724283297 := by
  decide +kernel
/-- Cell 6 at j = 2183: u = 99 + 2183*128 = 279523, B = 161005330, arrivals 83/83. -/
theorem cell6_arrivals :
    iter 83 161005330 = 1 ∧ iter 83 1449047969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161005330 ↔ P 1449047969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 161552. -/
theorem cell6_meet : iter 48 161005330 = iter 48 1449047969 := by
  decide +kernel
/-- Cell 7 at j = 2183: u = 35 + 2183*256 = 558883, B = 321916690, arrivals 160/141. -/
theorem cell7_arrivals :
    iter 160 321916690 = 1 ∧ iter 141 2897250209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321916690 ↔ P 2897250209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 321916690 ≠ iter k 2897250209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2183: u = 419 + 2183*512 = 1118115, B = 644034322, arrivals 150/169. -/
theorem cell8_arrivals :
    iter 150 644034322 = 1 ∧ iter 169 5796308897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 644034322 ↔ P 5796308897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 644034322 ≠ iter k 5796308897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2183: u = 675 + 2183*1024 = 2236067, B = 1287974674, arrivals 151/86. -/
theorem cell9_arrivals :
    iter 151 1287974674 = 1 ∧ iter 86 11591772065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1287974674 ↔ P 11591772065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1287974674 ≠ iter k 11591772065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2183: u = 163 + 2183*2048 = 4470947, B = 2575265554, arrivals 163/117. -/
theorem cell10_arrivals :
    iter 163 2575265554 = 1 ∧ iter 117 23177389985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2575265554 ↔ P 23177389985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2575265554 = iter 162 23177389985 := by
  decide +kernel
/-- Cell 11 at j = 2183: u = 1187 + 2183*4096 = 8942755, B = 5151026962, arrivals 137/118. -/
theorem cell11_arrivals :
    iter 137 5151026962 = 1 ∧ iter 118 46359242657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5151026962 ↔ P 46359242657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5151026962 ≠ iter k 46359242657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2183: u = 7331 + 2183*8192 = 17890467, B = 10304909074, arrivals 154/154. -/
theorem cell12_arrivals :
    iter 154 10304909074 = 1 ∧ iter 154 92744181665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10304909074 ↔ P 92744181665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 727022. -/
theorem cell12_meet : iter 55 10304909074 = iter 55 92744181665 := by
  decide +kernel
/-- Cell 13 at j = 2183: u = 3235 + 2183*16384 = 35769507, B = 20603236114, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 20603236114 = 1 ∧ iter 147 185429125025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20603236114 ↔ P 185429125025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 242264. -/
theorem cell13_meet : iter 56 20603236114 = iter 56 185429125025 := by
  decide +kernel
/-- Cell 14 at j = 2183: u = 11427 + 2183*32768 = 71543971, B = 41209327378, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 41209327378 = 1 ∧ iter 175 370883946401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41209327378 ↔ P 370883946401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2531. -/
theorem cell14_meet : iter 146 41209327378 = iter 146 370883946401 := by
  decide +kernel
/-- Cell 16 at j = 2183: u = 27811 + 2183*131072 = 286157987, B = 164827000594, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 164827000594 = 1 ∧ iter 131 1483443005345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164827000594 ↔ P 1483443005345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 367109867. -/
theorem cell16_meet : iter 31 164827000594 = iter 31 1483443005345 := by
  decide +kernel
/-- Cell 17 at j = 2183: u = 224419 + 2183*262144 = 572484771, B = 329751228178, arrivals 159/216. -/
theorem cell17_arrivals :
    iter 159 329751228178 = 1 ∧ iter 216 2967761053601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 329751228178 ↔ P 2967761053601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 329751228178 ≠ iter k 2967761053601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2183: u = 93347 + 2183*524288 = 1144614051, B = 659297693458, arrivals 198/171. -/
theorem cell18_arrivals :
    iter 198 659297693458 = 1 ∧ iter 171 5933679241121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659297693458 ↔ P 5933679241121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 659297693458 ≠ iter k 5933679241121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2183: u = 409824419 + 2183*452984832 = 989275712675, B = 569822810500882, arrivals 184/241. -/
theorem cell28_arrivals :
    iter 184 569822810500882 = 1 ∧ iter 241 5128405294507937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569822810500882 ↔ P 5128405294507937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 569822810500882 ≠ iter k 5128405294507937 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2183: [0, 1, 2, 3, 7, 8, 9, 11, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2514898 ≠ iter k 22634081 ∧
    iter k 5030290 ≠ iter k 45272609 ∧
    iter k 10063378 ≠ iter k 90570401 ∧
    iter k 20124946 ≠ iter k 181124513 ∧
    iter k 321916690 ≠ iter k 2897250209 ∧
    iter k 644034322 ≠ iter k 5796308897 ∧
    iter k 1287974674 ≠ iter k 11591772065 ∧
    iter k 5151026962 ≠ iter k 46359242657 ∧
    iter k 329751228178 ≠ iter k 2967761053601 ∧
    iter k 659297693458 ≠ iter k 5933679241121 ∧
    iter k 569822810500882 ≠ iter k 5128405294507937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2183
