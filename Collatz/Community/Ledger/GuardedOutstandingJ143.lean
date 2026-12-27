set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 143.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 143, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 143 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 143.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ143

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










/-- Cell 0 at j = 143: u = 0 + 143*2 = 286, B = 164818, arrivals 46/81. -/
theorem cell0_arrivals :
    iter 46 164818 = 1 ∧ iter 81 1483361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164818 ↔ P 1483361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 164818 ≠ iter k 1483361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 143: u = 1 + 143*4 = 573, B = 330130, arrivals 120/204. -/
theorem cell1_arrivals :
    iter 120 330130 = 1 ∧ iter 204 2971169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330130 ↔ P 2971169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 203, value 2. -/
theorem cell1_meet : iter 203 330130 = iter 203 2971169 := by
  decide +kernel
/-- Cell 2 at j = 143: u = 7 + 143*8 = 1151, B = 663058, arrivals 83/110. -/
theorem cell2_arrivals :
    iter 83 663058 = 1 ∧ iter 110 5967521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663058 ↔ P 5967521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 663058 ≠ iter k 5967521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 143: u = 11 + 143*16 = 2299, B = 1324306, arrivals 87/65. -/
theorem cell3_arrivals :
    iter 87 1324306 = 1 ∧ iter 65 11918753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1324306 ↔ P 11918753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 86, value 2. -/
theorem cell3_meet : iter 86 1324306 = iter 86 11918753 := by
  decide +kernel
/-- Cell 4 at j = 143: u = 19 + 143*32 = 4595, B = 2646802, arrivals 123/85. -/
theorem cell4_arrivals :
    iter 123 2646802 = 1 ∧ iter 85 23821217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2646802 ↔ P 23821217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 2646802 = iter 122 23821217 := by
  decide +kernel
/-- Cell 5 at j = 143: u = 3 + 143*64 = 9155, B = 5273362, arrivals 86/86. -/
theorem cell5_arrivals :
    iter 86 5273362 = 1 ∧ iter 86 47460257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5273362 ↔ P 47460257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 76, value 11. -/
theorem cell5_meet : iter 76 5273362 = iter 76 47460257 := by
  decide +kernel
/-- Cell 6 at j = 143: u = 99 + 143*128 = 18403, B = 10600210, arrivals 152/87. -/
theorem cell6_arrivals :
    iter 152 10600210 = 1 ∧ iter 87 95401889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10600210 ↔ P 95401889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 10600210 ≠ iter k 95401889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 143: u = 35 + 143*256 = 36643, B = 21106450, arrivals 191/191. -/
theorem cell7_arrivals :
    iter 191 21106450 = 1 ∧ iter 191 189958049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21106450 ↔ P 189958049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 4754315. -/
theorem cell7_meet : iter 18 21106450 = iter 18 189958049 := by
  decide +kernel
/-- Cell 8 at j = 143: u = 419 + 143*512 = 73635, B = 42413842, arrivals 92/89. -/
theorem cell8_arrivals :
    iter 92 42413842 = 1 ∧ iter 89 381724577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42413842 ↔ P 381724577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 42413842 ≠ iter k 381724577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 143: u = 675 + 143*1024 = 147107, B = 84733714, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 84733714 = 1 ∧ iter 147 762603425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84733714 ↔ P 762603425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 67, value 9578. -/
theorem cell9_meet : iter 67 84733714 = iter 67 762603425 := by
  decide +kernel
/-- Cell 10 at j = 143: u = 163 + 143*2048 = 293027, B = 168783634, arrivals 148/121. -/
theorem cell10_arrivals :
    iter 148 168783634 = 1 ∧ iter 121 1519052705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168783634 ↔ P 1519052705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 168783634 ≠ iter k 1519052705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 143: u = 1187 + 143*4096 = 586915, B = 338063122, arrivals 130/92. -/
theorem cell11_arrivals :
    iter 130 338063122 = 1 ∧ iter 92 3042568097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338063122 ↔ P 3042568097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 338063122 = iter 129 3042568097 := by
  decide +kernel
/-- Cell 12 at j = 143: u = 7331 + 143*8192 = 1178787, B = 678981394, arrivals 93/93. -/
theorem cell12_arrivals :
    iter 93 678981394 = 1 ∧ iter 93 6110832545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678981394 ↔ P 6110832545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 70, value 119. -/
theorem cell12_meet : iter 70 678981394 = iter 70 6110832545 := by
  decide +kernel
/-- Cell 13 at j = 143: u = 3235 + 143*16384 = 2346147, B = 1351380754, arrivals 94/124. -/
theorem cell13_arrivals :
    iter 94 1351380754 = 1 ∧ iter 124 12162426785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1351380754 ↔ P 12162426785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 123, value 2. -/
theorem cell13_meet : iter 123 1351380754 = iter 123 12162426785 := by
  decide +kernel
/-- Cell 14 at j = 143: u = 11427 + 143*32768 = 4697251, B = 2705616658, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 2705616658 = 1 ∧ iter 141 24350549921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2705616658 ↔ P 24350549921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 4581218. -/
theorem cell14_meet : iter 52 2705616658 = iter 52 24350549921 := by
  decide +kernel
/-- Cell 16 at j = 143: u = 27811 + 143*131072 = 18771107, B = 10812157714, arrivals 124/219. -/
theorem cell16_arrivals :
    iter 124 10812157714 = 1 ∧ iter 219 97309419425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10812157714 ↔ P 97309419425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 10812157714 ≠ iter k 97309419425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 143: u = 224419 + 143*262144 = 37711011, B = 21721542418, arrivals 247/201. -/
theorem cell17_arrivals :
    iter 247 21721542418 = 1 ∧ iter 201 195493881761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21721542418 ↔ P 195493881761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 246, value 2. -/
theorem cell17_meet : iter 246 21721542418 = iter 246 195493881761 := by
  decide +kernel
/-- Cell 18 at j = 143: u = 93347 + 143*524288 = 75066531, B = 43238321938, arrivals 129/137. -/
theorem cell18_arrivals :
    iter 129 43238321938 = 1 ∧ iter 137 389144897441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43238321938 ↔ P 389144897441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 136, value 2. -/
theorem cell18_meet : iter 136 43238321938 = iter 136 389144897441 := by
  decide +kernel
/-- Cell 28 at j = 143: u = 409824419 + 143*452984832 = 65186655395, B = 37547513507602, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 37547513507602 = 1 ∧ iter 183 337927621568417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37547513507602 ↔ P 337927621568417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 3580205204. -/
theorem cell28_meet : iter 72 37547513507602 = iter 72 337927621568417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 143: [0, 2, 6, 8, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 164818 ≠ iter k 1483361 ∧
    iter k 663058 ≠ iter k 5967521 ∧
    iter k 10600210 ≠ iter k 95401889 ∧
    iter k 42413842 ≠ iter k 381724577 ∧
    iter k 168783634 ≠ iter k 1519052705 ∧
    iter k 10812157714 ≠ iter k 97309419425 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ143
