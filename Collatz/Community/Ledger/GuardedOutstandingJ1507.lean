set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1507.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1507, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1507 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1507.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1507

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










/-- Cell 0 at j = 1507: u = 0 + 1507*2 = 3014, B = 1736146, arrivals 86/70. -/
theorem cell0_arrivals :
    iter 86 1736146 = 1 ∧ iter 70 15625313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1736146 ↔ P 15625313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 2. -/
theorem cell0_meet : iter 85 1736146 = iter 85 15625313 := by
  decide +kernel
/-- Cell 1 at j = 1507: u = 1 + 1507*4 = 6029, B = 3472786, arrivals 87/163. -/
theorem cell1_arrivals :
    iter 87 3472786 = 1 ∧ iter 163 31255073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3472786 ↔ P 31255073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 162, value 2. -/
theorem cell1_meet : iter 162 3472786 = iter 162 31255073 := by
  decide +kernel
/-- Cell 2 at j = 1507: u = 7 + 1507*8 = 12063, B = 6948370, arrivals 145/145. -/
theorem cell2_arrivals :
    iter 145 6948370 = 1 ∧ iter 145 62535329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6948370 ↔ P 62535329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 125. -/
theorem cell2_meet : iter 76 6948370 = iter 76 62535329 := by
  decide +kernel
/-- Cell 3 at j = 1507: u = 11 + 1507*16 = 24123, B = 13894930, arrivals 89/108. -/
theorem cell3_arrivals :
    iter 89 13894930 = 1 ∧ iter 108 125054369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13894930 ↔ P 125054369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13894930 ≠ iter k 125054369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1507: u = 19 + 1507*32 = 48243, B = 27788050, arrivals 109/90. -/
theorem cell4_arrivals :
    iter 109 27788050 = 1 ∧ iter 90 250092449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27788050 ↔ P 250092449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 27788050 ≠ iter k 250092449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1507: u = 3 + 1507*64 = 96451, B = 55555858, arrivals 91/156. -/
theorem cell5_arrivals :
    iter 91 55555858 = 1 ∧ iter 156 500002721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55555858 ↔ P 500002721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55555858 ≠ iter k 500002721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1507: u = 99 + 1507*128 = 192995, B = 111165202, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 111165202 = 1 ∧ iter 149 1000486817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111165202 ↔ P 1000486817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 15845888. -/
theorem cell6_meet : iter 25 111165202 = iter 25 1000486817 := by
  decide +kernel
/-- Cell 7 at j = 1507: u = 35 + 1507*256 = 385827, B = 222236434, arrivals 112/77. -/
theorem cell7_arrivals :
    iter 112 222236434 = 1 ∧ iter 77 2000127905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222236434 ↔ P 2000127905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 222236434 ≠ iter k 2000127905 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1507: u = 419 + 1507*512 = 772003, B = 444673810, arrivals 113/235. -/
theorem cell8_arrivals :
    iter 113 444673810 = 1 ∧ iter 235 4002064289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444673810 ↔ P 4002064289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 234, value 2. -/
theorem cell8_meet : iter 234 444673810 = iter 234 4002064289 := by
  decide +kernel
/-- Cell 9 at j = 1507: u = 675 + 1507*1024 = 1543843, B = 889253650, arrivals 133/225. -/
theorem cell9_arrivals :
    iter 133 889253650 = 1 ∧ iter 225 8003282849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889253650 ↔ P 8003282849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 224, value 2. -/
theorem cell9_meet : iter 224 889253650 = iter 224 8003282849 := by
  decide +kernel
/-- Cell 10 at j = 1507: u = 163 + 1507*2048 = 3086499, B = 1777823506, arrivals 161/218. -/
theorem cell10_arrivals :
    iter 161 1777823506 = 1 ∧ iter 218 16000411553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1777823506 ↔ P 16000411553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1777823506 ≠ iter k 16000411553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1507: u = 1187 + 1507*4096 = 6173859, B = 3556142866, arrivals 143/154. -/
theorem cell11_arrivals :
    iter 143 3556142866 = 1 ∧ iter 154 32005285793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3556142866 ↔ P 32005285793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3556142866 ≠ iter k 32005285793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1507: u = 7331 + 1507*8192 = 12352675, B = 7115140882, arrivals 155/228. -/
theorem cell12_arrivals :
    iter 155 7115140882 = 1 ∧ iter 228 64036267937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7115140882 ↔ P 64036267937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7115140882 ≠ iter k 64036267937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1507: u = 3235 + 1507*16384 = 24693923, B = 14223699730, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 14223699730 = 1 ∧ iter 164 128013297569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14223699730 ↔ P 128013297569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 100, value 1957412. -/
theorem cell13_meet : iter 100 14223699730 = iter 100 128013297569 := by
  decide +kernel
/-- Cell 14 at j = 1507: u = 11427 + 1507*32768 = 49392803, B = 28450254610, arrivals 184/184. -/
theorem cell14_arrivals :
    iter 184 28450254610 = 1 ∧ iter 184 256052291489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28450254610 ↔ P 256052291489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 6021578. -/
theorem cell14_meet : iter 55 28450254610 = iter 55 256052291489 := by
  decide +kernel
/-- Cell 16 at j = 1507: u = 27811 + 1507*131072 = 197553315, B = 113790709522, arrivals 243/243. -/
theorem cell16_arrivals :
    iter 243 113790709522 = 1 ∧ iter 243 1024116385697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113790709522 ↔ P 1024116385697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 337919492. -/
theorem cell16_meet : iter 29 113790709522 = iter 29 1024116385697 := by
  decide +kernel
/-- Cell 17 at j = 1507: u = 224419 + 1507*262144 = 395275427, B = 227678646034, arrivals 168/168. -/
theorem cell17_arrivals :
    iter 168 227678646034 = 1 ∧ iter 168 2049107814305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227678646034 ↔ P 2049107814305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 47702. -/
theorem cell17_meet : iter 84 227678646034 = iter 84 2049107814305 := by
  decide +kernel
/-- Cell 18 at j = 1507: u = 93347 + 1507*524288 = 790195363, B = 455152529170, arrivals 88/169. -/
theorem cell18_arrivals :
    iter 88 455152529170 = 1 ∧ iter 169 4096372762529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455152529170 ↔ P 4096372762529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 455152529170 ≠ iter k 4096372762529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1507: u = 409824419 + 1507*452984832 = 683057966243, B = 393441388556050, arrivals 147/147. -/
theorem cell28_arrivals :
    iter 147 393441388556050 = 1 ∧ iter 147 3540972497004449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393441388556050 ↔ P 3540972497004449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 14621320649. -/
theorem cell28_meet : iter 48 393441388556050 = iter 48 3540972497004449 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1507: [3, 4, 5, 7, 10, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13894930 ≠ iter k 125054369 ∧
    iter k 27788050 ≠ iter k 250092449 ∧
    iter k 55555858 ≠ iter k 500002721 ∧
    iter k 222236434 ≠ iter k 2000127905 ∧
    iter k 1777823506 ≠ iter k 16000411553 ∧
    iter k 3556142866 ≠ iter k 32005285793 ∧
    iter k 7115140882 ≠ iter k 64036267937 ∧
    iter k 455152529170 ≠ iter k 4096372762529 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1507
