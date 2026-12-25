set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1161.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1161, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1161 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1161.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1161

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










/-- Cell 0 at j = 1161: u = 0 + 1161*2 = 2322, B = 1337554, arrivals 95/103. -/
theorem cell0_arrivals :
    iter 95 1337554 = 1 ∧ iter 103 12037985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1337554 ↔ P 12037985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 1337554 = iter 102 12037985 := by
  decide +kernel
/-- Cell 1 at j = 1161: u = 1 + 1161*4 = 4645, B = 2675602, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 2675602 = 1 ∧ iter 112 24080417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2675602 ↔ P 24080417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 12728. -/
theorem cell1_meet : iter 41 2675602 = iter 41 24080417 := by
  decide +kernel
/-- Cell 2 at j = 1161: u = 7 + 1161*8 = 9295, B = 5354002, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 5354002 = 1 ∧ iter 86 48186017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5354002 ↔ P 48186017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5354002 ≠ iter k 48186017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1161: u = 11 + 1161*16 = 18587, B = 10706194, arrivals 179/179. -/
theorem cell3_arrivals :
    iter 179 10706194 = 1 ∧ iter 179 96355745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10706194 ↔ P 96355745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 1808711. -/
theorem cell3_meet : iter 20 10706194 = iter 20 96355745 := by
  decide +kernel
/-- Cell 4 at j = 1161: u = 19 + 1161*32 = 37171, B = 21410578, arrivals 115/134. -/
theorem cell4_arrivals :
    iter 115 21410578 = 1 ∧ iter 134 192695201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21410578 ↔ P 192695201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21410578 ≠ iter k 192695201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1161: u = 3 + 1161*64 = 74307, B = 42800914, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 42800914 = 1 ∧ iter 100 385208225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42800914 ↔ P 385208225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 1525250. -/
theorem cell5_meet : iter 27 42800914 = iter 27 385208225 := by
  decide +kernel
/-- Cell 6 at j = 1161: u = 99 + 1161*128 = 148707, B = 85655314, arrivals 90/55. -/
theorem cell6_arrivals :
    iter 90 85655314 = 1 ∧ iter 55 770897825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85655314 ↔ P 770897825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 85655314 ≠ iter k 770897825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1161: u = 35 + 1161*256 = 297251, B = 171216658, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 171216658 = 1 ∧ iter 86 1540949921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171216658 ↔ P 1540949921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 25711499. -/
theorem cell7_meet : iter 17 171216658 = iter 17 1540949921 := by
  decide +kernel
/-- Cell 8 at j = 1161: u = 419 + 1161*512 = 594851, B = 342634258, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 342634258 = 1 ∧ iter 92 3083708321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342634258 ↔ P 3083708321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 19294940. -/
theorem cell8_meet : iter 20 342634258 = iter 20 3083708321 := by
  decide +kernel
/-- Cell 9 at j = 1161: u = 675 + 1161*1024 = 1189539, B = 685174546, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 685174546 = 1 ∧ iter 104 6166570913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685174546 ↔ P 6166570913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 19292294. -/
theorem cell9_meet : iter 21 685174546 = iter 21 6166570913 := by
  decide +kernel
/-- Cell 10 at j = 1161: u = 163 + 1161*2048 = 2377891, B = 1369665298, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1369665298 = 1 ∧ iter 105 12326987681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369665298 ↔ P 12326987681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 7721777. -/
theorem cell10_meet : iter 36 1369665298 = iter 36 12326987681 := by
  decide +kernel
/-- Cell 11 at j = 1161: u = 1187 + 1161*4096 = 4756643, B = 2739826450, arrivals 122/190. -/
theorem cell11_arrivals :
    iter 122 2739826450 = 1 ∧ iter 190 24658438049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2739826450 ↔ P 24658438049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 2739826450 = iter 189 24658438049 := by
  decide +kernel
/-- Cell 12 at j = 1161: u = 7331 + 1161*8192 = 9518243, B = 5482508050, arrivals 96/199. -/
theorem cell12_arrivals :
    iter 96 5482508050 = 1 ∧ iter 199 49342572449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5482508050 ↔ P 49342572449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5482508050 ≠ iter k 49342572449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1161: u = 3235 + 1161*16384 = 19025059, B = 10958434066, arrivals 265/162. -/
theorem cell13_arrivals :
    iter 265 10958434066 = 1 ∧ iter 162 98625906593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10958434066 ↔ P 98625906593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10958434066 ≠ iter k 98625906593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1161: u = 11427 + 1161*32768 = 38055075, B = 21919723282, arrivals 125/163. -/
theorem cell14_arrivals :
    iter 125 21919723282 = 1 ∧ iter 163 197277509537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21919723282 ↔ P 197277509537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 21919723282 = iter 162 197277509537 := by
  decide +kernel
/-- Cell 16 at j = 1161: u = 27811 + 1161*131072 = 152202403, B = 87668584210, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 87668584210 = 1 ∧ iter 119 789017257889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87668584210 ↔ P 789017257889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 13729169. -/
theorem cell16_meet : iter 38 87668584210 = iter 38 789017257889 := by
  decide +kernel
/-- Cell 17 at j = 1161: u = 224419 + 1161*262144 = 304573603, B = 175434395410, arrivals 204/193. -/
theorem cell17_arrivals :
    iter 204 175434395410 = 1 ∧ iter 193 1578909558689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175434395410 ↔ P 1578909558689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 175434395410 ≠ iter k 1578909558689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1161: u = 93347 + 1161*524288 = 608791715, B = 350664027922, arrivals 197/167. -/
theorem cell18_arrivals :
    iter 197 350664027922 = 1 ∧ iter 167 3155976251297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350664027922 ↔ P 3155976251297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 350664027922 = iter 196 3155976251297 := by
  decide +kernel
/-- Cell 28 at j = 1161: u = 409824419 + 1161*452984832 = 526325214371, B = 303163323477778, arrivals 218/218. -/
theorem cell28_arrivals :
    iter 218 303163323477778 = 1 ∧ iter 218 2728469911300001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303163323477778 ↔ P 2728469911300001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 142428911240. -/
theorem cell28_meet : iter 38 303163323477778 = iter 38 2728469911300001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1161: [2, 4, 6, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5354002 ≠ iter k 48186017 ∧
    iter k 21410578 ≠ iter k 192695201 ∧
    iter k 85655314 ≠ iter k 770897825 ∧
    iter k 5482508050 ≠ iter k 49342572449 ∧
    iter k 10958434066 ≠ iter k 98625906593 ∧
    iter k 175434395410 ≠ iter k 1578909558689 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1161
