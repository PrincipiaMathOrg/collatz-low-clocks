set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2705.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2705, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2705 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2705.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2705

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










/-- Cell 0 at j = 2705: u = 0 + 2705*2 = 5410, B = 3116242, arrivals 128/120. -/
theorem cell0_arrivals :
    iter 128 3116242 = 1 ∧ iter 120 28046177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3116242 ↔ P 28046177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3116242 = iter 127 28046177 := by
  decide +kernel
/-- Cell 1 at j = 2705: u = 1 + 2705*4 = 10821, B = 6232978, arrivals 102/148. -/
theorem cell1_arrivals :
    iter 102 6232978 = 1 ∧ iter 148 56096801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6232978 ↔ P 56096801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6232978 = iter 147 56096801 := by
  decide +kernel
/-- Cell 2 at j = 2705: u = 7 + 2705*8 = 21647, B = 12468754, arrivals 103/195. -/
theorem cell2_arrivals :
    iter 103 12468754 = 1 ∧ iter 195 112218785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12468754 ↔ P 112218785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 194, value 2. -/
theorem cell2_meet : iter 194 12468754 = iter 194 112218785 := by
  decide +kernel
/-- Cell 3 at j = 2705: u = 11 + 2705*16 = 43291, B = 24935698, arrivals 107/131. -/
theorem cell3_arrivals :
    iter 107 24935698 = 1 ∧ iter 131 224421281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24935698 ↔ P 224421281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 24935698 = iter 130 224421281 := by
  decide +kernel
/-- Cell 4 at j = 2705: u = 19 + 2705*32 = 86579, B = 49869586, arrivals 59/151. -/
theorem cell4_arrivals :
    iter 59 49869586 = 1 ∧ iter 151 448826273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49869586 ↔ P 448826273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 49869586 = iter 150 448826273 := by
  decide +kernel
/-- Cell 5 at j = 2705: u = 3 + 2705*64 = 173123, B = 99718930, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 99718930 = 1 ∧ iter 125 897470369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99718930 ↔ P 897470369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 11993312. -/
theorem cell5_meet : iter 30 99718930 = iter 30 897470369 := by
  decide +kernel
/-- Cell 6 at j = 2705: u = 99 + 2705*128 = 346339, B = 199491346, arrivals 199/199. -/
theorem cell6_arrivals :
    iter 199 199491346 = 1 ∧ iter 199 1795422113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199491346 ↔ P 1795422113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 16851089. -/
theorem cell6_meet : iter 21 199491346 = iter 21 1795422113 := by
  decide +kernel
/-- Cell 7 at j = 2705: u = 35 + 2705*256 = 692515, B = 398888722, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 398888722 = 1 ∧ iter 135 3589998497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398888722 ↔ P 3589998497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59900870. -/
theorem cell7_meet : iter 17 398888722 = iter 17 3589998497 := by
  decide +kernel
/-- Cell 8 at j = 2705: u = 419 + 2705*512 = 1385379, B = 797978386, arrivals 201/201. -/
theorem cell8_arrivals :
    iter 201 797978386 = 1 ∧ iter 201 7181805473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797978386 ↔ P 7181805473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 22853. -/
theorem cell8_meet : iter 88 797978386 = iter 88 7181805473 := by
  decide +kernel
/-- Cell 9 at j = 2705: u = 675 + 2705*1024 = 2770595, B = 1595862802, arrivals 129/137. -/
theorem cell9_arrivals :
    iter 129 1595862802 = 1 ∧ iter 137 14362765217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1595862802 ↔ P 14362765217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 136, value 2. -/
theorem cell9_meet : iter 136 1595862802 = iter 136 14362765217 := by
  decide +kernel
/-- Cell 10 at j = 2705: u = 163 + 2705*2048 = 5540003, B = 3191041810, arrivals 138/130. -/
theorem cell10_arrivals :
    iter 138 3191041810 = 1 ∧ iter 130 28719376289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3191041810 ↔ P 28719376289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3191041810 = iter 137 28719376289 := by
  decide +kernel
/-- Cell 11 at j = 2705: u = 1187 + 2705*4096 = 11080867, B = 6382579474, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6382579474 = 1 ∧ iter 185 57443215265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6382579474 ↔ P 57443215265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 113724470. -/
theorem cell11_meet : iter 28 6382579474 = iter 28 57443215265 := by
  decide +kernel
/-- Cell 12 at j = 2705: u = 7331 + 2705*8192 = 22166691, B = 12768014098, arrivals 205/200. -/
theorem cell12_arrivals :
    iter 205 12768014098 = 1 ∧ iter 200 114912126881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12768014098 ↔ P 114912126881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12768014098 ≠ iter k 114912126881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2705: u = 3235 + 2705*16384 = 44321955, B = 25529446162, arrivals 133/187. -/
theorem cell13_arrivals :
    iter 133 25529446162 = 1 ∧ iter 187 229765015457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25529446162 ↔ P 229765015457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25529446162 = iter 186 229765015457 := by
  decide +kernel
/-- Cell 14 at j = 2705: u = 11427 + 2705*32768 = 88648867, B = 51061747474, arrivals 134/207. -/
theorem cell14_arrivals :
    iter 134 51061747474 = 1 ∧ iter 207 459555727265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51061747474 ↔ P 459555727265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51061747474 ≠ iter k 459555727265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2705: u = 27811 + 2705*131072 = 354577571, B = 204236680978, arrivals 182/228. -/
theorem cell16_arrivals :
    iter 182 204236680978 = 1 ∧ iter 228 1838130128801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204236680978 ↔ P 1838130128801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 227, value 2. -/
theorem cell16_meet : iter 227 204236680978 = iter 227 1838130128801 := by
  decide +kernel
/-- Cell 17 at j = 2705: u = 224419 + 2705*262144 = 709323939, B = 408570588946, arrivals 210/229. -/
theorem cell17_arrivals :
    iter 210 408570588946 = 1 ∧ iter 229 3677135300513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408570588946 ↔ P 3677135300513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 408570588946 ≠ iter k 3677135300513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2705: u = 93347 + 2705*524288 = 1418292387, B = 816936414994, arrivals 230/154. -/
theorem cell18_arrivals :
    iter 230 816936414994 = 1 ∧ iter 154 7352427734945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816936414994 ↔ P 7352427734945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 816936414994 = iter 229 7352427734945 := by
  decide +kernel
/-- Cell 28 at j = 2705: u = 409824419 + 2705*452984832 = 1225733794979, B = 706022665907986, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 706022665907986 = 1 ∧ iter 197 6354203993171873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706022665907986 ↔ P 6354203993171873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 82923981752. -/
theorem cell28_meet : iter 40 706022665907986 = iter 40 6354203993171873 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2705: [12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12768014098 ≠ iter k 114912126881 ∧
    iter k 51061747474 ≠ iter k 459555727265 ∧
    iter k 408570588946 ≠ iter k 3677135300513 :=
  ⟨cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2705
