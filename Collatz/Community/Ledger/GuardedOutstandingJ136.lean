set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 136.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 136, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 136 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 136.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ136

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










/-- Cell 0 at j = 136: u = 0 + 136*2 = 272, B = 156754, arrivals 130/111. -/
theorem cell0_arrivals :
    iter 130 156754 = 1 ∧ iter 111 1410785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156754 ↔ P 1410785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 156754 ≠ iter k 1410785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 136: u = 1 + 136*4 = 545, B = 314002, arrivals 112/101. -/
theorem cell1_arrivals :
    iter 112 314002 = 1 ∧ iter 101 2826017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314002 ↔ P 2826017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 314002 ≠ iter k 2826017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 136: u = 7 + 136*8 = 1095, B = 630802, arrivals 86/132. -/
theorem cell2_arrivals :
    iter 86 630802 = 1 ∧ iter 132 5677217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630802 ↔ P 5677217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 630802 = iter 131 5677217 := by
  decide +kernel
/-- Cell 3 at j = 136: u = 11 + 136*16 = 2187, B = 1259794, arrivals 133/152. -/
theorem cell3_arrivals :
    iter 133 1259794 = 1 ∧ iter 152 11338145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1259794 ↔ P 11338145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1259794 ≠ iter k 11338145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 136: u = 19 + 136*32 = 4371, B = 2517778, arrivals 172/88. -/
theorem cell4_arrivals :
    iter 172 2517778 = 1 ∧ iter 88 22660001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2517778 ↔ P 22660001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 2517778 = iter 171 22660001 := by
  decide +kernel
/-- Cell 5 at j = 136: u = 3 + 136*64 = 8707, B = 5015314, arrivals 135/108. -/
theorem cell5_arrivals :
    iter 135 5015314 = 1 ∧ iter 108 45137825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5015314 ↔ P 45137825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5015314 ≠ iter k 45137825 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 136: u = 99 + 136*128 = 17507, B = 10084114, arrivals 106/136. -/
theorem cell6_arrivals :
    iter 106 10084114 = 1 ∧ iter 136 90757025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10084114 ↔ P 90757025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 10084114 = iter 135 90757025 := by
  decide +kernel
/-- Cell 7 at j = 136: u = 35 + 136*256 = 34851, B = 20074258, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 20074258 = 1 ∧ iter 107 180668321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20074258 ↔ P 180668321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2009693. -/
theorem cell7_meet : iter 16 20074258 = iter 16 180668321 := by
  decide +kernel
/-- Cell 8 at j = 136: u = 419 + 136*512 = 70051, B = 40349458, arrivals 81/81. -/
theorem cell8_arrivals :
    iter 81 40349458 = 1 ∧ iter 81 363145121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40349458 ↔ P 363145121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3029627. -/
theorem cell8_meet : iter 18 40349458 = iter 18 363145121 := by
  decide +kernel
/-- Cell 9 at j = 136: u = 675 + 136*1024 = 139939, B = 80604946, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 80604946 = 1 ∧ iter 112 725444513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80604946 ↔ P 725444513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 1702181. -/
theorem cell9_meet : iter 23 80604946 = iter 23 725444513 := by
  decide +kernel
/-- Cell 10 at j = 136: u = 163 + 136*2048 = 278691, B = 160526098, arrivals 186/83. -/
theorem cell10_arrivals :
    iter 186 160526098 = 1 ∧ iter 83 1444734881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160526098 ↔ P 1444734881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 160526098 ≠ iter k 1444734881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 136: u = 1187 + 136*4096 = 558243, B = 321548050, arrivals 168/84. -/
theorem cell11_arrivals :
    iter 168 321548050 = 1 ∧ iter 84 2893932449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321548050 ↔ P 2893932449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 321548050 = iter 167 2893932449 := by
  decide +kernel
/-- Cell 12 at j = 136: u = 7331 + 136*8192 = 1121443, B = 645951250, arrivals 142/207. -/
theorem cell12_arrivals :
    iter 142 645951250 = 1 ∧ iter 207 5813561249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645951250 ↔ P 5813561249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 645951250 ≠ iter k 5813561249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 136: u = 3235 + 136*16384 = 2231459, B = 1285320466, arrivals 143/189. -/
theorem cell13_arrivals :
    iter 143 1285320466 = 1 ∧ iter 189 11567884193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1285320466 ↔ P 11567884193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 1285320466 = iter 188 11567884193 := by
  decide +kernel
/-- Cell 14 at j = 136: u = 11427 + 136*32768 = 4467875, B = 2573496082, arrivals 117/117. -/
theorem cell14_arrivals :
    iter 117 2573496082 = 1 ∧ iter 117 23161464737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2573496082 ↔ P 23161464737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 38689670. -/
theorem cell14_meet : iter 33 2573496082 = iter 33 23161464737 := by
  decide +kernel
/-- Cell 16 at j = 136: u = 27811 + 136*131072 = 17853603, B = 10283675410, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 10283675410 = 1 ∧ iter 119 92553078689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10283675410 ↔ P 92553078689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 161228. -/
theorem cell16_meet : iter 54 10283675410 = iter 54 92553078689 := by
  decide +kernel
/-- Cell 17 at j = 136: u = 224419 + 136*262144 = 35876003, B = 20664577810, arrivals 169/201. -/
theorem cell17_arrivals :
    iter 169 20664577810 = 1 ∧ iter 201 185981200289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20664577810 ↔ P 185981200289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 20664577810 = iter 200 185981200289 := by
  decide +kernel
/-- Cell 18 at j = 136: u = 93347 + 136*524288 = 71396515, B = 41124392722, arrivals 194/137. -/
theorem cell18_arrivals :
    iter 194 41124392722 = 1 ∧ iter 137 370119534497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41124392722 ↔ P 370119534497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 41124392722 ≠ iter k 370119534497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 136: u = 409824419 + 136*452984832 = 62015761571, B = 35721078664978, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 35721078664978 = 1 ∧ iter 191 321489707984801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35721078664978 ↔ P 321489707984801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 49837070. -/
theorem cell28_meet : iter 67 35721078664978 = iter 67 321489707984801 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 136: [0, 1, 3, 5, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 156754 ≠ iter k 1410785 ∧
    iter k 314002 ≠ iter k 2826017 ∧
    iter k 1259794 ≠ iter k 11338145 ∧
    iter k 5015314 ≠ iter k 45137825 ∧
    iter k 160526098 ≠ iter k 1444734881 ∧
    iter k 645951250 ≠ iter k 5813561249 ∧
    iter k 41124392722 ≠ iter k 370119534497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ136
