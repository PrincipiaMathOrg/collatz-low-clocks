set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2221.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2221, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2221 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2221.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2221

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










/-- Cell 0 at j = 2221: u = 0 + 2221*2 = 4442, B = 2558674, arrivals 77/69. -/
theorem cell0_arrivals :
    iter 77 2558674 = 1 ∧ iter 69 23028065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2558674 ↔ P 23028065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 2. -/
theorem cell0_meet : iter 76 2558674 = iter 76 23028065 := by
  decide +kernel
/-- Cell 1 at j = 2221: u = 1 + 2221*4 = 8885, B = 5117842, arrivals 89/89. -/
theorem cell1_arrivals :
    iter 89 5117842 = 1 ∧ iter 89 46060577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5117842 ↔ P 46060577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 10271. -/
theorem cell1_meet : iter 47 5117842 = iter 47 46060577 := by
  decide +kernel
/-- Cell 2 at j = 2221: u = 7 + 2221*8 = 17775, B = 10238482, arrivals 87/163. -/
theorem cell2_arrivals :
    iter 87 10238482 = 1 ∧ iter 163 92146337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10238482 ↔ P 92146337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10238482 = iter 162 92146337 := by
  decide +kernel
/-- Cell 3 at j = 2221: u = 11 + 2221*16 = 35547, B = 20475154, arrivals 137/140. -/
theorem cell3_arrivals :
    iter 137 20475154 = 1 ∧ iter 140 184276385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20475154 ↔ P 184276385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20475154 ≠ iter k 184276385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2221: u = 19 + 2221*32 = 71091, B = 40948498, arrivals 73/165. -/
theorem cell4_arrivals :
    iter 73 40948498 = 1 ∧ iter 165 368536481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40948498 ↔ P 368536481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 40948498 = iter 164 368536481 := by
  decide +kernel
/-- Cell 5 at j = 2221: u = 3 + 2221*64 = 142147, B = 81876754, arrivals 193/158. -/
theorem cell5_arrivals :
    iter 193 81876754 = 1 ∧ iter 158 736890785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81876754 ↔ P 736890785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81876754 ≠ iter k 736890785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2221: u = 99 + 2221*128 = 284387, B = 163806994, arrivals 186/186. -/
theorem cell6_arrivals :
    iter 186 163806994 = 1 ∧ iter 186 1474262945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163806994 ↔ P 1474262945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 88655654. -/
theorem cell6_meet : iter 31 163806994 = iter 31 1474262945 := by
  decide +kernel
/-- Cell 7 at j = 2221: u = 35 + 2221*256 = 568611, B = 327520018, arrivals 187/149. -/
theorem cell7_arrivals :
    iter 187 327520018 = 1 ∧ iter 149 2947680161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327520018 ↔ P 2947680161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 186, value 2. -/
theorem cell7_meet : iter 186 327520018 = iter 186 2947680161 := by
  decide +kernel
/-- Cell 8 at j = 2221: u = 419 + 2221*512 = 1137571, B = 655240978, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 655240978 = 1 ∧ iter 161 5897168801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655240978 ↔ P 5897168801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 78, value 79076. -/
theorem cell8_meet : iter 78 655240978 = iter 78 5897168801 := by
  decide +kernel
/-- Cell 9 at j = 2221: u = 675 + 2221*1024 = 2274979, B = 1310387986, arrivals 143/151. -/
theorem cell9_arrivals :
    iter 143 1310387986 = 1 ∧ iter 151 11793491873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1310387986 ↔ P 11793491873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1310387986 = iter 150 11793491873 := by
  decide +kernel
/-- Cell 10 at j = 2221: u = 163 + 2221*2048 = 4548771, B = 2620092178, arrivals 79/190. -/
theorem cell10_arrivals :
    iter 79 2620092178 = 1 ∧ iter 190 23580829601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2620092178 ↔ P 23580829601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2620092178 ≠ iter k 23580829601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2221: u = 1187 + 2221*4096 = 9098403, B = 5240680210, arrivals 134/264. -/
theorem cell11_arrivals :
    iter 134 5240680210 = 1 ∧ iter 264 47166121889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5240680210 ↔ P 47166121889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 263, value 2. -/
theorem cell11_meet : iter 263 5240680210 = iter 263 47166121889 := by
  decide +kernel
/-- Cell 12 at j = 2221: u = 7331 + 2221*8192 = 18201763, B = 10484215570, arrivals 165/165. -/
theorem cell12_arrivals :
    iter 165 10484215570 = 1 ∧ iter 165 94357940129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10484215570 ↔ P 94357940129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 444305. -/
theorem cell12_meet : iter 70 10484215570 = iter 70 94357940129 := by
  decide +kernel
/-- Cell 13 at j = 2221: u = 3235 + 2221*16384 = 36392099, B = 20961849106, arrivals 193/136. -/
theorem cell13_arrivals :
    iter 193 20961849106 = 1 ∧ iter 136 188656641953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20961849106 ↔ P 188656641953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20961849106 ≠ iter k 188656641953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2221: u = 11427 + 2221*32768 = 72789155, B = 41926553362, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 41926553362 = 1 ∧ iter 175 377338980257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41926553362 ↔ P 377338980257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 52706. -/
theorem cell14_meet : iter 83 41926553362 = iter 83 377338980257 := by
  decide +kernel
/-- Cell 16 at j = 2221: u = 27811 + 2221*131072 = 291138723, B = 167695904530, arrivals 196/104. -/
theorem cell16_arrivals :
    iter 196 167695904530 = 1 ∧ iter 104 1509263140769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167695904530 ↔ P 1509263140769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 167695904530 = iter 195 1509263140769 := by
  decide +kernel
/-- Cell 17 at j = 2221: u = 224419 + 2221*262144 = 582446243, B = 335489036050, arrivals 197/170. -/
theorem cell17_arrivals :
    iter 197 335489036050 = 1 ∧ iter 170 3019401324449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335489036050 ↔ P 3019401324449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 335489036050 ≠ iter k 3019401324449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2221: u = 93347 + 2221*524288 = 1164536995, B = 670773309202, arrivals 160/217. -/
theorem cell18_arrivals :
    iter 160 670773309202 = 1 ∧ iter 217 6036959782817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670773309202 ↔ P 6036959782817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 670773309202 ≠ iter k 6036959782817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2221: u = 409824419 + 2221*452984832 = 1006489136291, B = 579737742503698, arrivals 176/230. -/
theorem cell28_arrivals :
    iter 176 579737742503698 = 1 ∧ iter 230 5217639682533281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579737742503698 ↔ P 5217639682533281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 2. -/
theorem cell28_meet : iter 229 579737742503698 = iter 229 5217639682533281 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2221: [3, 5, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 20475154 ≠ iter k 184276385 ∧
    iter k 81876754 ≠ iter k 736890785 ∧
    iter k 2620092178 ≠ iter k 23580829601 ∧
    iter k 20961849106 ≠ iter k 188656641953 ∧
    iter k 335489036050 ≠ iter k 3019401324449 ∧
    iter k 670773309202 ≠ iter k 6036959782817 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2221
