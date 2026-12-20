set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 846.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 846, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 846 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 846.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ846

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










/-- Cell 0 at j = 846: u = 0 + 846*2 = 1692, B = 974674, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 974674 = 1 ∧ iter 131 8772065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974674 ↔ P 8772065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 911. -/
theorem cell0_meet : iter 102 974674 = iter 102 8772065 := by
  decide +kernel
/-- Cell 1 at j = 846: u = 1 + 846*4 = 3385, B = 1949842, arrivals 121/67. -/
theorem cell1_arrivals :
    iter 121 1949842 = 1 ∧ iter 67 17548577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1949842 ↔ P 17548577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1949842 = iter 120 17548577 := by
  decide +kernel
/-- Cell 2 at j = 846: u = 7 + 846*8 = 6775, B = 3902482, arrivals 68/117. -/
theorem cell2_arrivals :
    iter 68 3902482 = 1 ∧ iter 117 35122337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3902482 ↔ P 35122337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3902482 ≠ iter k 35122337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 846: u = 11 + 846*16 = 13547, B = 7803154, arrivals 215/104. -/
theorem cell3_arrivals :
    iter 215 7803154 = 1 ∧ iter 104 70228385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7803154 ↔ P 70228385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7803154 ≠ iter k 70228385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 846: u = 19 + 846*32 = 27091, B = 15604498, arrivals 70/105. -/
theorem cell4_arrivals :
    iter 70 15604498 = 1 ∧ iter 105 140440481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15604498 ↔ P 140440481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15604498 ≠ iter k 140440481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 846: u = 3 + 846*64 = 54147, B = 31188754, arrivals 228/144. -/
theorem cell5_arrivals :
    iter 228 31188754 = 1 ∧ iter 144 280698785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31188754 ↔ P 280698785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 31188754 = iter 227 280698785 := by
  decide +kernel
/-- Cell 6 at j = 846: u = 99 + 846*128 = 108387, B = 62430994, arrivals 118/88. -/
theorem cell6_arrivals :
    iter 118 62430994 = 1 ∧ iter 88 561878945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62430994 ↔ P 561878945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 62430994 = iter 117 561878945 := by
  decide +kernel
/-- Cell 7 at j = 846: u = 35 + 846*256 = 216611, B = 124768018, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 124768018 = 1 ∧ iter 108 1122912161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124768018 ↔ P 1122912161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 1756532. -/
theorem cell7_meet : iter 22 124768018 = iter 22 1122912161 := by
  decide +kernel
/-- Cell 8 at j = 846: u = 419 + 846*512 = 433571, B = 249736978, arrivals 139/139. -/
theorem cell8_arrivals :
    iter 139 249736978 = 1 ∧ iter 139 2247632801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249736978 ↔ P 2247632801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 28127135. -/
theorem cell8_meet : iter 19 249736978 = iter 19 2247632801 := by
  decide +kernel
/-- Cell 9 at j = 846: u = 675 + 846*1024 = 866979, B = 499379986, arrivals 140/232. -/
theorem cell9_arrivals :
    iter 140 499379986 = 1 ∧ iter 232 4494419873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499379986 ↔ P 4494419873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 231, value 2. -/
theorem cell9_meet : iter 231 499379986 = iter 231 4494419873 := by
  decide +kernel
/-- Cell 10 at j = 846: u = 163 + 846*2048 = 1732771, B = 998076178, arrivals 260/176. -/
theorem cell10_arrivals :
    iter 260 998076178 = 1 ∧ iter 176 8982685601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998076178 ↔ P 8982685601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 259, value 2. -/
theorem cell10_meet : iter 259 998076178 = iter 259 8982685601 := by
  decide +kernel
/-- Cell 11 at j = 846: u = 1187 + 846*4096 = 3466403, B = 1996648210, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 1996648210 = 1 ∧ iter 150 17969833889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1996648210 ↔ P 17969833889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 3335267. -/
theorem cell11_meet : iter 33 1996648210 = iter 33 17969833889 := by
  decide +kernel
/-- Cell 12 at j = 846: u = 7331 + 846*8192 = 6937763, B = 3996151570, arrivals 78/124. -/
theorem cell12_arrivals :
    iter 78 3996151570 = 1 ∧ iter 124 35965364129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3996151570 ↔ P 35965364129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 2. -/
theorem cell12_meet : iter 123 3996151570 = iter 123 35965364129 := by
  decide +kernel
/-- Cell 13 at j = 846: u = 3235 + 846*16384 = 13864099, B = 7985721106, arrivals 114/217. -/
theorem cell13_arrivals :
    iter 114 7985721106 = 1 ∧ iter 217 71871489953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7985721106 ↔ P 71871489953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7985721106 ≠ iter k 71871489953 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 846: u = 11427 + 846*32768 = 27733155, B = 15974297362, arrivals 129/237. -/
theorem cell14_arrivals :
    iter 129 15974297362 = 1 ∧ iter 237 143768676257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15974297362 ↔ P 143768676257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 15974297362 = iter 236 143768676257 := by
  decide +kernel
/-- Cell 16 at j = 846: u = 27811 + 846*131072 = 110914723, B = 63886880530, arrivals 117/193. -/
theorem cell16_arrivals :
    iter 117 63886880530 = 1 ∧ iter 193 574981924769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63886880530 ↔ P 574981924769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 63886880530 = iter 192 574981924769 := by
  decide +kernel
/-- Cell 17 at j = 846: u = 224419 + 846*262144 = 221998243, B = 127870988050, arrivals 99/132. -/
theorem cell17_arrivals :
    iter 99 127870988050 = 1 ∧ iter 132 1150838892449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127870988050 ↔ P 1150838892449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 127870988050 ≠ iter k 1150838892449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 846: u = 93347 + 846*524288 = 443640995, B = 255537213202, arrivals 149/133. -/
theorem cell18_arrivals :
    iter 149 255537213202 = 1 ∧ iter 133 2299834918817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255537213202 ↔ P 2299834918817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 255537213202 = iter 148 2299834918817 := by
  decide +kernel
/-- Cell 28 at j = 846: u = 409824419 + 846*452984832 = 383634992291, B = 220973755559698, arrivals 208/254. -/
theorem cell28_arrivals :
    iter 208 220973755559698 = 1 ∧ iter 254 1988763800037281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220973755559698 ↔ P 1988763800037281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 220973755559698 = iter 253 1988763800037281 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 846: [2, 3, 4, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3902482 ≠ iter k 35122337 ∧
    iter k 7803154 ≠ iter k 70228385 ∧
    iter k 15604498 ≠ iter k 140440481 ∧
    iter k 7985721106 ≠ iter k 71871489953 ∧
    iter k 127870988050 ≠ iter k 1150838892449 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ846
