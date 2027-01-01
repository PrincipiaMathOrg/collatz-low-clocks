set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3759.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3759, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3759 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3759.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3759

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










/-- Cell 0 at j = 3759: u = 0 + 3759*2 = 7518, B = 4330450, arrivals 165/119. -/
theorem cell0_arrivals :
    iter 165 4330450 = 1 ∧ iter 119 38974049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4330450 ↔ P 38974049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4330450 = iter 164 38974049 := by
  decide +kernel
/-- Cell 1 at j = 3759: u = 1 + 3759*4 = 15037, B = 8661394, arrivals 150/150. -/
theorem cell1_arrivals :
    iter 150 8661394 = 1 ∧ iter 150 77952545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8661394 ↔ P 77952545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 911. -/
theorem cell1_meet : iter 121 8661394 = iter 121 77952545 := by
  decide +kernel
/-- Cell 2 at j = 3759: u = 7 + 3759*8 = 30079, B = 17325586, arrivals 140/102. -/
theorem cell2_arrivals :
    iter 140 17325586 = 1 ∧ iter 102 155930273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17325586 ↔ P 155930273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17325586 = iter 139 155930273 := by
  decide +kernel
/-- Cell 3 at j = 3759: u = 11 + 3759*16 = 60155, B = 34649362, arrivals 114/141. -/
theorem cell3_arrivals :
    iter 114 34649362 = 1 ∧ iter 141 311844257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34649362 ↔ P 311844257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34649362 ≠ iter k 311844257 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3759: u = 19 + 3759*32 = 120307, B = 69296914, arrivals 115/88. -/
theorem cell4_arrivals :
    iter 115 69296914 = 1 ∧ iter 88 623672225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69296914 ↔ P 623672225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69296914 ≠ iter k 623672225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3759: u = 3 + 3759*64 = 240579, B = 138573586, arrivals 124/105. -/
theorem cell5_arrivals :
    iter 124 138573586 = 1 ∧ iter 105 1247162273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138573586 ↔ P 1247162273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138573586 ≠ iter k 1247162273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3759: u = 99 + 3759*128 = 481251, B = 277200658, arrivals 239/117. -/
theorem cell6_arrivals :
    iter 239 277200658 = 1 ∧ iter 117 2494805921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277200658 ↔ P 2494805921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 238, value 2. -/
theorem cell6_meet : iter 238 277200658 = iter 238 2494805921 := by
  decide +kernel
/-- Cell 7 at j = 3759: u = 35 + 3759*256 = 962339, B = 554307346, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 554307346 = 1 ∧ iter 107 4988766113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554307346 ↔ P 4988766113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 124859981. -/
theorem cell7_meet : iter 18 554307346 = iter 18 4988766113 := by
  decide +kernel
/-- Cell 8 at j = 3759: u = 419 + 3759*512 = 1925027, B = 1108815634, arrivals 92/141. -/
theorem cell8_arrivals :
    iter 92 1108815634 = 1 ∧ iter 141 9979340705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108815634 ↔ P 9979340705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1108815634 ≠ iter k 9979340705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3759: u = 675 + 3759*1024 = 3849891, B = 2217537298, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 2217537298 = 1 ∧ iter 185 19957835681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2217537298 ↔ P 19957835681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 7911317. -/
theorem cell9_meet : iter 43 2217537298 = iter 43 19957835681 := by
  decide +kernel
/-- Cell 10 at j = 3759: u = 163 + 3759*2048 = 7698595, B = 4434390802, arrivals 175/213. -/
theorem cell10_arrivals :
    iter 175 4434390802 = 1 ∧ iter 213 39909517217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4434390802 ↔ P 39909517217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4434390802 = iter 212 39909517217 := by
  decide +kernel
/-- Cell 11 at j = 3759: u = 1187 + 3759*4096 = 15398051, B = 8869277458, arrivals 141/111. -/
theorem cell11_arrivals :
    iter 141 8869277458 = 1 ∧ iter 111 79823497121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8869277458 ↔ P 79823497121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8869277458 = iter 140 79823497121 := by
  decide +kernel
/-- Cell 12 at j = 3759: u = 7331 + 3759*8192 = 30801059, B = 17741410066, arrivals 115/131. -/
theorem cell12_arrivals :
    iter 115 17741410066 = 1 ∧ iter 131 159672690593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17741410066 ↔ P 159672690593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 17741410066 = iter 130 159672690593 := by
  decide +kernel
/-- Cell 13 at j = 3759: u = 3235 + 3759*16384 = 61590691, B = 35476238098, arrivals 143/113. -/
theorem cell13_arrivals :
    iter 143 35476238098 = 1 ∧ iter 113 319286142881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35476238098 ↔ P 319286142881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 35476238098 = iter 142 319286142881 := by
  decide +kernel
/-- Cell 14 at j = 3759: u = 11427 + 3759*32768 = 123186339, B = 70955331346, arrivals 144/236. -/
theorem cell14_arrivals :
    iter 144 70955331346 = 1 ∧ iter 236 638597982113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70955331346 ↔ P 638597982113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 235, value 2. -/
theorem cell14_meet : iter 235 70955331346 = iter 235 638597982113 := by
  decide +kernel
/-- Cell 16 at j = 3759: u = 27811 + 3759*131072 = 492727459, B = 283811016466, arrivals 219/135. -/
theorem cell16_arrivals :
    iter 219 283811016466 = 1 ∧ iter 135 2554299148193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283811016466 ↔ P 2554299148193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 283811016466 = iter 218 2554299148193 := by
  decide +kernel
/-- Cell 17 at j = 3759: u = 224419 + 3759*262144 = 985623715, B = 567719259922, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 567719259922 = 1 ∧ iter 193 5109473339297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567719259922 ↔ P 5109473339297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 40, value 200039789. -/
theorem cell17_meet : iter 40 567719259922 = iter 40 5109473339297 := by
  decide +kernel
/-- Cell 18 at j = 3759: u = 93347 + 3759*524288 = 1970891939, B = 1135233756946, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 1135233756946 = 1 ∧ iter 118 10217103812513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135233756946 ↔ P 10217103812513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 102, value 74. -/
theorem cell18_meet : iter 102 1135233756946 = iter 102 10217103812513 := by
  decide +kernel
/-- Cell 28 at j = 3759: u = 409824419 + 3759*452984832 = 1703179807907, B = 981031569354514, arrivals 156/226. -/
theorem cell28_arrivals :
    iter 156 981031569354514 = 1 ∧ iter 226 8829284124190625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981031569354514 ↔ P 8829284124190625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 981031569354514 = iter 225 8829284124190625 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3759: [3, 4, 5, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34649362 ≠ iter k 311844257 ∧
    iter k 69296914 ≠ iter k 623672225 ∧
    iter k 138573586 ≠ iter k 1247162273 ∧
    iter k 1108815634 ≠ iter k 9979340705 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ3759
