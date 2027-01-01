set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3884.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3884, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3884 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3884.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3884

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










/-- Cell 0 at j = 3884: u = 0 + 3884*2 = 7768, B = 4474450, arrivals 81/146. -/
theorem cell0_arrivals :
    iter 81 4474450 = 1 ∧ iter 146 40270049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4474450 ↔ P 40270049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4474450 ≠ iter k 40270049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3884: u = 1 + 3884*4 = 15537, B = 8949394, arrivals 82/288. -/
theorem cell1_arrivals :
    iter 82 8949394 = 1 ∧ iter 288 80544545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8949394 ↔ P 80544545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 287, value 2. -/
theorem cell1_meet : iter 287 8949394 = iter 287 80544545 := by
  decide +kernel
/-- Cell 2 at j = 3884: u = 7 + 3884*8 = 31079, B = 17901586, arrivals 121/113. -/
theorem cell2_arrivals :
    iter 121 17901586 = 1 ∧ iter 113 161114273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17901586 ↔ P 161114273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17901586 = iter 120 161114273 := by
  decide +kernel
/-- Cell 3 at j = 3884: u = 11 + 3884*16 = 62155, B = 35801362, arrivals 111/187. -/
theorem cell3_arrivals :
    iter 111 35801362 = 1 ∧ iter 187 322212257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35801362 ↔ P 322212257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 35801362 = iter 186 322212257 := by
  decide +kernel
/-- Cell 4 at j = 3884: u = 19 + 3884*32 = 124307, B = 71600914, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 71600914 = 1 ∧ iter 104 644408225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71600914 ↔ P 644408225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 425261. -/
theorem cell4_meet : iter 28 71600914 = iter 28 644408225 := by
  decide +kernel
/-- Cell 5 at j = 3884: u = 3 + 3884*64 = 248579, B = 143181586, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 143181586 = 1 ∧ iter 113 1288634273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143181586 ↔ P 1288634273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 4535471. -/
theorem cell5_meet : iter 24 143181586 = iter 24 1288634273 := by
  decide +kernel
/-- Cell 6 at j = 3884: u = 99 + 3884*128 = 497251, B = 286416658, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 286416658 = 1 ∧ iter 117 2577749921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286416658 ↔ P 2577749921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 24193694. -/
theorem cell6_meet : iter 21 286416658 = iter 21 2577749921 := by
  decide +kernel
/-- Cell 7 at j = 3884: u = 35 + 3884*256 = 994339, B = 572739346, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 572739346 = 1 ∧ iter 115 5154654113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572739346 ↔ P 5154654113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57338606. -/
theorem cell7_meet : iter 16 572739346 = iter 16 5154654113 := by
  decide +kernel
/-- Cell 8 at j = 3884: u = 419 + 3884*512 = 1989027, B = 1145679634, arrivals 200/116. -/
theorem cell8_arrivals :
    iter 200 1145679634 = 1 ∧ iter 116 10311116705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1145679634 ↔ P 10311116705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 199, value 2. -/
theorem cell8_meet : iter 199 1145679634 = iter 199 10311116705 := by
  decide +kernel
/-- Cell 9 at j = 3884: u = 675 + 3884*1024 = 3977891, B = 2291265298, arrivals 231/117. -/
theorem cell9_arrivals :
    iter 231 2291265298 = 1 ∧ iter 117 20621387681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2291265298 ↔ P 20621387681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 230, value 2. -/
theorem cell9_meet : iter 230 2291265298 = iter 230 20621387681 := by
  decide +kernel
/-- Cell 10 at j = 3884: u = 163 + 3884*2048 = 7954595, B = 4581846802, arrivals 156/232. -/
theorem cell10_arrivals :
    iter 156 4581846802 = 1 ∧ iter 232 41236621217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4581846802 ↔ P 41236621217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 231, value 2. -/
theorem cell10_meet : iter 231 4581846802 = iter 231 41236621217 := by
  decide +kernel
/-- Cell 11 at j = 3884: u = 1187 + 3884*4096 = 15910051, B = 9164189458, arrivals 92/149. -/
theorem cell11_arrivals :
    iter 92 9164189458 = 1 ∧ iter 149 82477705121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9164189458 ↔ P 82477705121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9164189458 ≠ iter k 82477705121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3884: u = 7331 + 3884*8192 = 31825059, B = 18331234066, arrivals 93/123. -/
theorem cell12_arrivals :
    iter 93 18331234066 = 1 ∧ iter 123 164981106593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18331234066 ↔ P 164981106593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 18331234066 = iter 122 164981106593 := by
  decide +kernel
/-- Cell 13 at j = 3884: u = 3235 + 3884*16384 = 63638691, B = 36655886098, arrivals 159/262. -/
theorem cell13_arrivals :
    iter 159 36655886098 = 1 ∧ iter 262 329902974881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36655886098 ↔ P 329902974881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36655886098 ≠ iter k 329902974881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3884: u = 11427 + 3884*32768 = 127282339, B = 73314627346, arrivals 198/190. -/
theorem cell14_arrivals :
    iter 198 73314627346 = 1 ∧ iter 190 659831646113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73314627346 ↔ P 659831646113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 73314627346 = iter 197 659831646113 := by
  decide +kernel
/-- Cell 16 at j = 3884: u = 27811 + 3884*131072 = 509111459, B = 293248200466, arrivals 200/127. -/
theorem cell16_arrivals :
    iter 200 293248200466 = 1 ∧ iter 127 2639233804193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293248200466 ↔ P 2639233804193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 293248200466 ≠ iter k 2639233804193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3884: u = 224419 + 3884*262144 = 1018391715, B = 586593627922, arrivals 201/293. -/
theorem cell17_arrivals :
    iter 201 586593627922 = 1 ∧ iter 293 5279342651297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586593627922 ↔ P 5279342651297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 292, value 2. -/
theorem cell17_meet : iter 292 586593627922 = iter 292 5279342651297 := by
  decide +kernel
/-- Cell 18 at j = 3884: u = 93347 + 3884*524288 = 2036427939, B = 1172982492946, arrivals 156/164. -/
theorem cell18_arrivals :
    iter 156 1172982492946 = 1 ∧ iter 164 10556842436513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1172982492946 ↔ P 10556842436513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1172982492946 = iter 163 10556842436513 := by
  decide +kernel
/-- Cell 28 at j = 3884: u = 409824419 + 3884*452984832 = 1759802911907, B = 1013646477258514, arrivals 245/207. -/
theorem cell28_arrivals :
    iter 245 1013646477258514 = 1 ∧ iter 207 9122818295326625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1013646477258514 ↔ P 9122818295326625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 1013646477258514 = iter 244 9122818295326625 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3884: [0, 11, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4474450 ≠ iter k 40270049 ∧
    iter k 9164189458 ≠ iter k 82477705121 ∧
    iter k 36655886098 ≠ iter k 329902974881 ∧
    iter k 293248200466 ≠ iter k 2639233804193 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3884
