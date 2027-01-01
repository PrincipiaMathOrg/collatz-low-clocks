set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1598.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1598, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1598 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1598.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1598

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










/-- Cell 0 at j = 1598: u = 0 + 1598*2 = 3196, B = 1840978, arrivals 132/216. -/
theorem cell0_arrivals :
    iter 132 1840978 = 1 ∧ iter 216 16568801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1840978 ↔ P 16568801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 215, value 2. -/
theorem cell0_meet : iter 215 1840978 = iter 215 16568801 := by
  decide +kernel
/-- Cell 1 at j = 1598: u = 1 + 1598*4 = 6393, B = 3682450, arrivals 133/60. -/
theorem cell1_arrivals :
    iter 133 3682450 = 1 ∧ iter 60 33142049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3682450 ↔ P 33142049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3682450 ≠ iter k 33142049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1598: u = 7 + 1598*8 = 12791, B = 7367698, arrivals 180/145. -/
theorem cell2_arrivals :
    iter 180 7367698 = 1 ∧ iter 145 66309281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7367698 ↔ P 66309281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7367698 ≠ iter k 66309281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1598: u = 11 + 1598*16 = 25579, B = 14733586, arrivals 127/111. -/
theorem cell3_arrivals :
    iter 127 14733586 = 1 ∧ iter 111 132602273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14733586 ↔ P 132602273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 14733586 = iter 126 132602273 := by
  decide +kernel
/-- Cell 4 at j = 1598: u = 19 + 1598*32 = 51155, B = 29465362, arrivals 90/220. -/
theorem cell4_arrivals :
    iter 90 29465362 = 1 ∧ iter 220 265188257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29465362 ↔ P 265188257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 219, value 2. -/
theorem cell4_meet : iter 219 29465362 = iter 219 265188257 := by
  decide +kernel
/-- Cell 5 at j = 1598: u = 3 + 1598*64 = 102275, B = 58910482, arrivals 202/110. -/
theorem cell5_arrivals :
    iter 202 58910482 = 1 ∧ iter 110 530194337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58910482 ↔ P 530194337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 201, value 2. -/
theorem cell5_meet : iter 201 58910482 = iter 201 530194337 := by
  decide +kernel
/-- Cell 6 at j = 1598: u = 99 + 1598*128 = 204643, B = 117874450, arrivals 92/114. -/
theorem cell6_arrivals :
    iter 92 117874450 = 1 ∧ iter 114 1060870049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117874450 ↔ P 1060870049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 113, value 2. -/
theorem cell6_meet : iter 113 117874450 = iter 113 1060870049 := by
  decide +kernel
/-- Cell 7 at j = 1598: u = 35 + 1598*256 = 409123, B = 235654930, arrivals 131/185. -/
theorem cell7_arrivals :
    iter 131 235654930 = 1 ∧ iter 185 2120894369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235654930 ↔ P 2120894369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 235654930 = iter 184 2120894369 := by
  decide +kernel
/-- Cell 8 at j = 1598: u = 419 + 1598*512 = 818595, B = 471510802, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 471510802 = 1 ∧ iter 121 4243597217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471510802 ↔ P 4243597217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 53104862. -/
theorem cell8_meet : iter 19 471510802 = iter 19 4243597217 := by
  decide +kernel
/-- Cell 9 at j = 1598: u = 675 + 1598*1024 = 1637027, B = 942927634, arrivals 117/179. -/
theorem cell9_arrivals :
    iter 117 942927634 = 1 ∧ iter 179 8486348705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942927634 ↔ P 8486348705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 178, value 2. -/
theorem cell9_meet : iter 178 942927634 = iter 178 8486348705 := by
  decide +kernel
/-- Cell 10 at j = 1598: u = 163 + 1598*2048 = 3272867, B = 1885171474, arrivals 142/134. -/
theorem cell10_arrivals :
    iter 142 1885171474 = 1 ∧ iter 134 16966543265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1885171474 ↔ P 16966543265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1885171474 = iter 141 16966543265 := by
  decide +kernel
/-- Cell 11 at j = 1598: u = 1187 + 1598*4096 = 6546595, B = 3770838802, arrivals 154/246. -/
theorem cell11_arrivals :
    iter 154 3770838802 = 1 ∧ iter 246 33937549217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3770838802 ↔ P 33937549217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 245, value 2. -/
theorem cell11_meet : iter 245 3770838802 = iter 245 33937549217 := by
  decide +kernel
/-- Cell 12 at j = 1598: u = 7331 + 1598*8192 = 13098147, B = 7544532754, arrivals 98/190. -/
theorem cell12_arrivals :
    iter 98 7544532754 = 1 ∧ iter 190 67900794785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7544532754 ↔ P 67900794785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7544532754 = iter 189 67900794785 := by
  decide +kernel
/-- Cell 13 at j = 1598: u = 3235 + 1598*16384 = 26184867, B = 15082483474, arrivals 210/210. -/
theorem cell13_arrivals :
    iter 210 15082483474 = 1 ∧ iter 210 135742351265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15082483474 ↔ P 135742351265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 114, value 3422. -/
theorem cell13_meet : iter 114 15082483474 = iter 114 135742351265 := by
  decide +kernel
/-- Cell 14 at j = 1598: u = 11427 + 1598*32768 = 52374691, B = 30167822098, arrivals 184/238. -/
theorem cell14_arrivals :
    iter 184 30167822098 = 1 ∧ iter 238 271510398881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30167822098 ↔ P 271510398881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 30167822098 = iter 237 271510398881 := by
  decide +kernel
/-- Cell 16 at j = 1598: u = 27811 + 1598*131072 = 209480867, B = 120660979474, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 120660979474 = 1 ∧ iter 186 1085948815265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120660979474 ↔ P 1085948815265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 182. -/
theorem cell16_meet : iter 126 120660979474 = iter 126 1085948815265 := by
  decide +kernel
/-- Cell 17 at j = 1598: u = 224419 + 1598*262144 = 419130531, B = 241419185938, arrivals 195/252. -/
theorem cell17_arrivals :
    iter 195 241419185938 = 1 ∧ iter 252 2172772673441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241419185938 ↔ P 2172772673441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 241419185938 ≠ iter k 2172772673441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1598: u = 93347 + 1598*524288 = 837905571, B = 482633608978, arrivals 142/210. -/
theorem cell18_arrivals :
    iter 142 482633608978 = 1 ∧ iter 210 4343702480801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482633608978 ↔ P 4343702480801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 482633608978 = iter 209 4343702480801 := by
  decide +kernel
/-- Cell 28 at j = 1598: u = 409824419 + 1598*452984832 = 724279585955, B = 417185041510162, arrivals 239/231. -/
theorem cell28_arrivals :
    iter 239 417185041510162 = 1 ∧ iter 231 3754665373591457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417185041510162 ↔ P 3754665373591457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 238, value 2. -/
theorem cell28_meet : iter 238 417185041510162 = iter 238 3754665373591457 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1598: [1, 2, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3682450 ≠ iter k 33142049 ∧
    iter k 7367698 ≠ iter k 66309281 ∧
    iter k 241419185938 ≠ iter k 2172772673441 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1598
