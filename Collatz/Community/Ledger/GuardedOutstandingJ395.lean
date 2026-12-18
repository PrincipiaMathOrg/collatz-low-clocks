set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 395.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 395, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 395 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 395.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ395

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










/-- Cell 0 at j = 395: u = 0 + 395*2 = 790, B = 455122, arrivals 46/76. -/
theorem cell0_arrivals :
    iter 46 455122 = 1 ∧ iter 76 4096097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455122 ↔ P 4096097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 75, value 2. -/
theorem cell0_meet : iter 75 455122 = iter 75 4096097 := by
  decide +kernel
/-- Cell 1 at j = 395: u = 1 + 395*4 = 1581, B = 910738, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 910738 = 1 ∧ iter 104 8196641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910738 ↔ P 8196641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 910738 = iter 103 8196641 := by
  decide +kernel
/-- Cell 2 at j = 395: u = 7 + 395*8 = 3167, B = 1824274, arrivals 132/75. -/
theorem cell2_arrivals :
    iter 132 1824274 = 1 ∧ iter 75 16418465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1824274 ↔ P 16418465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1824274 ≠ iter k 16418465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 395: u = 11 + 395*16 = 6331, B = 3646738, arrivals 76/60. -/
theorem cell3_arrivals :
    iter 76 3646738 = 1 ∧ iter 60 32820641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3646738 ↔ P 32820641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 2. -/
theorem cell3_meet : iter 75 3646738 = iter 75 32820641 := by
  decide +kernel
/-- Cell 4 at j = 395: u = 19 + 395*32 = 12659, B = 7291666, arrivals 145/218. -/
theorem cell4_arrivals :
    iter 145 7291666 = 1 ∧ iter 218 65624993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7291666 ↔ P 65624993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7291666 ≠ iter k 65624993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 395: u = 3 + 395*64 = 25283, B = 14563090, arrivals 173/154. -/
theorem cell5_arrivals :
    iter 173 14563090 = 1 ∧ iter 154 131067809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14563090 ↔ P 131067809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 14563090 ≠ iter k 131067809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 395: u = 99 + 395*128 = 50659, B = 29179666, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 29179666 = 1 ∧ iter 155 262616993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29179666 ↔ P 262616993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 6239063. -/
theorem cell6_meet : iter 26 29179666 = iter 26 262616993 := by
  decide +kernel
/-- Cell 7 at j = 395: u = 35 + 395*256 = 101155, B = 58265362, arrivals 80/194. -/
theorem cell7_arrivals :
    iter 80 58265362 = 1 ∧ iter 194 524388257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58265362 ↔ P 524388257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 193, value 2. -/
theorem cell7_meet : iter 193 58265362 = iter 193 524388257 := by
  decide +kernel
/-- Cell 8 at j = 395: u = 419 + 395*512 = 202659, B = 116731666, arrivals 130/100. -/
theorem cell8_arrivals :
    iter 130 116731666 = 1 ∧ iter 100 1050584993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116731666 ↔ P 1050584993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 116731666 = iter 129 1050584993 := by
  decide +kernel
/-- Cell 9 at j = 395: u = 675 + 395*1024 = 405155, B = 233369362, arrivals 150/139. -/
theorem cell9_arrivals :
    iter 150 233369362 = 1 ∧ iter 139 2100324257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233369362 ↔ P 2100324257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 233369362 ≠ iter k 2100324257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 395: u = 163 + 395*2048 = 809123, B = 466054930, arrivals 86/346. -/
theorem cell10_arrivals :
    iter 86 466054930 = 1 ∧ iter 346 4194494369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466054930 ↔ P 4194494369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 345, value 2. -/
theorem cell10_meet : iter 345 466054930 = iter 345 4194494369 := by
  decide +kernel
/-- Cell 11 at j = 395: u = 1187 + 395*4096 = 1619107, B = 932605714, arrivals 133/179. -/
theorem cell11_arrivals :
    iter 133 932605714 = 1 ∧ iter 179 8393451425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 932605714 ↔ P 8393451425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 932605714 = iter 178 8393451425 := by
  decide +kernel
/-- Cell 12 at j = 395: u = 7331 + 395*8192 = 3243171, B = 1868066578, arrivals 96/169. -/
theorem cell12_arrivals :
    iter 96 1868066578 = 1 ∧ iter 169 16812599201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1868066578 ↔ P 16812599201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1868066578 ≠ iter k 16812599201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 395: u = 3235 + 395*16384 = 6474915, B = 3729551122, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 3729551122 = 1 ∧ iter 154 33565960097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3729551122 ↔ P 33565960097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 20. -/
theorem cell13_meet : iter 148 3729551122 = iter 148 33565960097 := by
  decide +kernel
/-- Cell 14 at j = 395: u = 11427 + 395*32768 = 12954787, B = 7461957394, arrivals 136/163. -/
theorem cell14_arrivals :
    iter 136 7461957394 = 1 ∧ iter 163 67157616545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7461957394 ↔ P 67157616545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 7461957394 ≠ iter k 67157616545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 395: u = 27811 + 395*131072 = 51801251, B = 29837520658, arrivals 141/119. -/
theorem cell16_arrivals :
    iter 141 29837520658 = 1 ∧ iter 119 268537685921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29837520658 ↔ P 268537685921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 140, value 2. -/
theorem cell16_meet : iter 140 29837520658 = iter 140 268537685921 := by
  decide +kernel
/-- Cell 17 at j = 395: u = 224419 + 395*262144 = 103771299, B = 59772268306, arrivals 177/131. -/
theorem cell17_arrivals :
    iter 177 59772268306 = 1 ∧ iter 131 537950414753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59772268306 ↔ P 537950414753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 59772268306 = iter 176 537950414753 := by
  decide +kernel
/-- Cell 18 at j = 395: u = 93347 + 395*524288 = 207187107, B = 119339773714, arrivals 94/143. -/
theorem cell18_arrivals :
    iter 94 119339773714 = 1 ∧ iter 143 1074057963425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119339773714 ↔ P 1074057963425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 119339773714 ≠ iter k 1074057963425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 395: u = 409824419 + 395*452984832 = 179338833059, B = 103299167842066, arrivals 275/137. -/
theorem cell28_arrivals :
    iter 275 103299167842066 = 1 ∧ iter 137 929692510578593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103299167842066 ↔ P 929692510578593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 103299167842066 = iter 274 929692510578593 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 395: [2, 4, 5, 9, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1824274 ≠ iter k 16418465 ∧
    iter k 7291666 ≠ iter k 65624993 ∧
    iter k 14563090 ≠ iter k 131067809 ∧
    iter k 233369362 ≠ iter k 2100324257 ∧
    iter k 1868066578 ≠ iter k 16812599201 ∧
    iter k 7461957394 ≠ iter k 67157616545 ∧
    iter k 119339773714 ≠ iter k 1074057963425 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ395
