set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1286.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1286, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1286 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1286.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1286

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










/-- Cell 0 at j = 1286: u = 0 + 1286*2 = 2572, B = 1481554, arrivals 81/111. -/
theorem cell0_arrivals :
    iter 81 1481554 = 1 ∧ iter 111 13333985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1481554 ↔ P 13333985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1481554 = iter 110 13333985 := by
  decide +kernel
/-- Cell 1 at j = 1286: u = 1 + 1286*4 = 5145, B = 2963602, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 2963602 = 1 ∧ iter 96 26672417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2963602 ↔ P 26672417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 31, value 178220. -/
theorem cell1_meet : iter 31 2963602 = iter 31 26672417 := by
  decide +kernel
/-- Cell 2 at j = 1286: u = 7 + 1286*8 = 10295, B = 5930002, arrivals 83/289. -/
theorem cell2_arrivals :
    iter 83 5930002 = 1 ∧ iter 289 53370017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5930002 ↔ P 53370017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 288, value 2. -/
theorem cell2_meet : iter 288 5930002 = iter 288 53370017 := by
  decide +kernel
/-- Cell 3 at j = 1286: u = 11 + 1286*16 = 20587, B = 11858194, arrivals 84/130. -/
theorem cell3_arrivals :
    iter 84 11858194 = 1 ∧ iter 130 106723745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11858194 ↔ P 106723745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 11858194 = iter 129 106723745 := by
  decide +kernel
/-- Cell 4 at j = 1286: u = 19 + 1286*32 = 41171, B = 23714578, arrivals 123/153. -/
theorem cell4_arrivals :
    iter 123 23714578 = 1 ∧ iter 153 213431201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23714578 ↔ P 213431201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 23714578 = iter 152 213431201 := by
  decide +kernel
/-- Cell 5 at j = 1286: u = 3 + 1286*64 = 82307, B = 47408914, arrivals 100/132. -/
theorem cell5_arrivals :
    iter 100 47408914 = 1 ∧ iter 132 426680225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47408914 ↔ P 426680225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 47408914 = iter 131 426680225 := by
  decide +kernel
/-- Cell 6 at j = 1286: u = 99 + 1286*128 = 164707, B = 94871314, arrivals 117/163. -/
theorem cell6_arrivals :
    iter 117 94871314 = 1 ∧ iter 163 853841825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94871314 ↔ P 853841825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 94871314 = iter 162 853841825 := by
  decide +kernel
/-- Cell 7 at j = 1286: u = 35 + 1286*256 = 329251, B = 189648658, arrivals 118/126. -/
theorem cell7_arrivals :
    iter 118 189648658 = 1 ∧ iter 126 1706837921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189648658 ↔ P 1706837921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 125, value 2. -/
theorem cell7_meet : iter 125 189648658 = iter 125 1706837921 := by
  decide +kernel
/-- Cell 8 at j = 1286: u = 419 + 1286*512 = 658851, B = 379498258, arrivals 103/127. -/
theorem cell8_arrivals :
    iter 103 379498258 = 1 ∧ iter 127 3415484321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379498258 ↔ P 3415484321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 379498258 = iter 126 3415484321 := by
  decide +kernel
/-- Cell 9 at j = 1286: u = 675 + 1286*1024 = 1317539, B = 758902546, arrivals 239/104. -/
theorem cell9_arrivals :
    iter 239 758902546 = 1 ∧ iter 104 6830122913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758902546 ↔ P 6830122913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 758902546 ≠ iter k 6830122913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1286: u = 163 + 1286*2048 = 2633891, B = 1517121298, arrivals 175/91. -/
theorem cell10_arrivals :
    iter 175 1517121298 = 1 ∧ iter 91 13654091681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1517121298 ↔ P 13654091681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 1517121298 = iter 174 13654091681 := by
  decide +kernel
/-- Cell 11 at j = 1286: u = 1187 + 1286*4096 = 5268643, B = 3034738450, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 3034738450 = 1 ∧ iter 138 27312646049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3034738450 ↔ P 27312646049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 309008. -/
theorem cell11_meet : iter 83 3034738450 = iter 83 27312646049 := by
  decide +kernel
/-- Cell 12 at j = 1286: u = 7331 + 1286*8192 = 10542243, B = 6072332050, arrivals 123/215. -/
theorem cell12_arrivals :
    iter 123 6072332050 = 1 ∧ iter 215 54650988449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6072332050 ↔ P 54650988449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 6072332050 = iter 214 54650988449 := by
  decide +kernel
/-- Cell 13 at j = 1286: u = 3235 + 1286*16384 = 21073059, B = 12138082066, arrivals 97/205. -/
theorem cell13_arrivals :
    iter 97 12138082066 = 1 ∧ iter 205 109242738593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12138082066 ↔ P 109242738593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 12138082066 = iter 204 109242738593 := by
  decide +kernel
/-- Cell 14 at j = 1286: u = 11427 + 1286*32768 = 42151075, B = 24279019282, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 24279019282 = 1 ∧ iter 179 218511173537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24279019282 ↔ P 218511173537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 24279019282 = iter 178 218511173537 := by
  decide +kernel
/-- Cell 16 at j = 1286: u = 27811 + 1286*131072 = 168586403, B = 97105768210, arrivals 143/238. -/
theorem cell16_arrivals :
    iter 143 97105768210 = 1 ∧ iter 238 873951913889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97105768210 ↔ P 873951913889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 97105768210 ≠ iter k 873951913889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1286: u = 224419 + 1286*262144 = 337341603, B = 194308763410, arrivals 112/201. -/
theorem cell17_arrivals :
    iter 112 194308763410 = 1 ∧ iter 201 1748778870689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194308763410 ↔ P 1748778870689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 194308763410 ≠ iter k 1748778870689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1286: u = 93347 + 1286*524288 = 674327715, B = 388412763922, arrivals 113/102. -/
theorem cell18_arrivals :
    iter 113 388412763922 = 1 ∧ iter 102 3495714875297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388412763922 ↔ P 3495714875297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 388412763922 ≠ iter k 3495714875297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1286: u = 409824419 + 1286*452984832 = 582948318371, B = 335778231381778, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 335778231381778 = 1 ∧ iter 234 3022004082436001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335778231381778 ↔ P 3022004082436001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 160, value 2750672. -/
theorem cell28_meet : iter 160 335778231381778 = iter 160 3022004082436001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1286: [9, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 758902546 ≠ iter k 6830122913 ∧
    iter k 97105768210 ≠ iter k 873951913889 ∧
    iter k 194308763410 ≠ iter k 1748778870689 ∧
    iter k 388412763922 ≠ iter k 3495714875297 :=
  ⟨cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1286
