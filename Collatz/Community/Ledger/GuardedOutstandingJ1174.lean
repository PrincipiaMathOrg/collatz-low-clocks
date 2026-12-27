set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1174.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1174, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1174 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1174.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1174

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










/-- Cell 0 at j = 1174: u = 0 + 1174*2 = 2348, B = 1352530, arrivals 149/144. -/
theorem cell0_arrivals :
    iter 149 1352530 = 1 ∧ iter 144 12172769 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1352530 ↔ P 12172769 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1352530 ≠ iter k 12172769 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1174: u = 1 + 1174*4 = 4697, B = 2705554, arrivals 150/93. -/
theorem cell1_arrivals :
    iter 150 2705554 = 1 ∧ iter 93 24349985 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2705554 ↔ P 24349985 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2705554 ≠ iter k 24349985 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1174: u = 7 + 1174*8 = 9399, B = 5413906, arrivals 94/113. -/
theorem cell2_arrivals :
    iter 94 5413906 = 1 ∧ iter 113 48725153 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5413906 ↔ P 48725153 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5413906 ≠ iter k 48725153 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1174: u = 11 + 1174*16 = 18795, B = 10826002, arrivals 63/114. -/
theorem cell3_arrivals :
    iter 63 10826002 = 1 ∧ iter 114 97434017 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10826002 ↔ P 97434017 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10826002 ≠ iter k 97434017 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1174: u = 19 + 1174*32 = 37587, B = 21650194, arrivals 115/80. -/
theorem cell4_arrivals :
    iter 115 21650194 = 1 ∧ iter 80 194851745 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21650194 ↔ P 194851745 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21650194 ≠ iter k 194851745 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1174: u = 3 + 1174*64 = 75139, B = 43280146, arrivals 97/89. -/
theorem cell5_arrivals :
    iter 97 43280146 = 1 ∧ iter 89 389521313 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43280146 ↔ P 389521313 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 2. -/
theorem cell5_meet : iter 96 43280146 = iter 96 389521313 := by
  decide +kernel
/-- Cell 6 at j = 1174: u = 99 + 1174*128 = 150371, B = 86613778, arrivals 182/117. -/
theorem cell6_arrivals :
    iter 182 86613778 = 1 ∧ iter 117 779524001 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86613778 ↔ P 779524001 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 86613778 ≠ iter k 779524001 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1174: u = 35 + 1174*256 = 300579, B = 173133586, arrivals 183/156. -/
theorem cell7_arrivals :
    iter 183 173133586 = 1 ∧ iter 156 1558202273 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173133586 ↔ P 1558202273 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 173133586 ≠ iter k 1558202273 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1174: u = 419 + 1174*512 = 601507, B = 346468114, arrivals 176/119. -/
theorem cell8_arrivals :
    iter 176 346468114 = 1 ∧ iter 119 3118213025 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346468114 ↔ P 3118213025 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 346468114 ≠ iter k 3118213025 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1174: u = 675 + 1174*1024 = 1202851, B = 692842258, arrivals 185/169. -/
theorem cell9_arrivals :
    iter 185 692842258 = 1 ∧ iter 169 6235580321 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692842258 ↔ P 6235580321 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 692842258 = iter 184 6235580321 := by
  decide +kernel
/-- Cell 10 at j = 1174: u = 163 + 1174*2048 = 2404515, B = 1385000722, arrivals 102/186. -/
theorem cell10_arrivals :
    iter 102 1385000722 = 1 ∧ iter 186 12465006497 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385000722 ↔ P 12465006497 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 1385000722 = iter 185 12465006497 := by
  decide +kernel
/-- Cell 11 at j = 1174: u = 1187 + 1174*4096 = 4809891, B = 2770497298, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 2770497298 = 1 ∧ iter 198 24934475681 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2770497298 ↔ P 24934475681 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 366077. -/
theorem cell11_meet : iter 43 2770497298 = iter 43 24934475681 := by
  decide +kernel
/-- Cell 12 at j = 1174: u = 7331 + 1174*8192 = 9624739, B = 5543849746, arrivals 142/264. -/
theorem cell12_arrivals :
    iter 142 5543849746 = 1 ∧ iter 264 49894647713 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5543849746 ↔ P 49894647713 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 5543849746 = iter 263 49894647713 := by
  decide +kernel
/-- Cell 13 at j = 1174: u = 3235 + 1174*16384 = 19238051, B = 11081117458, arrivals 127/257. -/
theorem cell13_arrivals :
    iter 127 11081117458 = 1 ∧ iter 257 99730057121 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11081117458 ↔ P 99730057121 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 11081117458 = iter 256 99730057121 := by
  decide +kernel
/-- Cell 14 at j = 1174: u = 11427 + 1174*32768 = 38481059, B = 22165090066, arrivals 190/228. -/
theorem cell14_arrivals :
    iter 190 22165090066 = 1 ∧ iter 228 199485810593 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22165090066 ↔ P 199485810593 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 22165090066 = iter 227 199485810593 := by
  decide +kernel
/-- Cell 16 at j = 1174: u = 27811 + 1174*131072 = 153906339, B = 88650051346, arrivals 333/184. -/
theorem cell16_arrivals :
    iter 333 88650051346 = 1 ∧ iter 184 797850462113 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88650051346 ↔ P 797850462113 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 88650051346 ≠ iter k 797850462113 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1174: u = 224419 + 1174*262144 = 307981475, B = 177397329682, arrivals 185/193. -/
theorem cell17_arrivals :
    iter 185 177397329682 = 1 ∧ iter 193 1596575967137 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177397329682 ↔ P 1596575967137 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 177397329682 = iter 192 1596575967137 := by
  decide +kernel
/-- Cell 18 at j = 1174: u = 93347 + 1174*524288 = 615607459, B = 354589896466, arrivals 194/167. -/
theorem cell18_arrivals :
    iter 194 354589896466 = 1 ∧ iter 167 3191309068193 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354589896466 ↔ P 3191309068193 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 354589896466 ≠ iter k 3191309068193 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1174: u = 409824419 + 1174*452984832 = 532214017187, B = 306555273899794, arrivals 229/321. -/
theorem cell28_arrivals :
    iter 229 306555273899794 = 1 ∧ iter 321 2758997465098145 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306555273899794 ↔ P 2758997465098145 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 320, value 2. -/
theorem cell28_meet : iter 320 306555273899794 = iter 320 2758997465098145 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1174: [0, 1, 2, 3, 4, 6, 7, 8, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1352530 ≠ iter k 12172769 ∧
    iter k 2705554 ≠ iter k 24349985 ∧
    iter k 5413906 ≠ iter k 48725153 ∧
    iter k 10826002 ≠ iter k 97434017 ∧
    iter k 21650194 ≠ iter k 194851745 ∧
    iter k 86613778 ≠ iter k 779524001 ∧
    iter k 173133586 ≠ iter k 1558202273 ∧
    iter k 346468114 ≠ iter k 3118213025 ∧
    iter k 88650051346 ≠ iter k 797850462113 ∧
    iter k 354589896466 ≠ iter k 3191309068193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1174
