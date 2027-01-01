set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 887.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 887, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 887 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 887.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ887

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










/-- Cell 0 at j = 887: u = 0 + 887*2 = 1774, B = 1021906, arrivals 63/109. -/
theorem cell0_arrivals :
    iter 63 1021906 = 1 ∧ iter 109 9197153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021906 ↔ P 9197153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 1021906 = iter 108 9197153 := by
  decide +kernel
/-- Cell 1 at j = 887: u = 1 + 887*4 = 3549, B = 2044306, arrivals 129/186. -/
theorem cell1_arrivals :
    iter 129 2044306 = 1 ∧ iter 186 18398753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2044306 ↔ P 18398753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2044306 ≠ iter k 18398753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 887: u = 7 + 887*8 = 7103, B = 4091410, arrivals 125/73. -/
theorem cell2_arrivals :
    iter 125 4091410 = 1 ∧ iter 73 36822689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4091410 ↔ P 36822689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 4091410 = iter 124 36822689 := by
  decide +kernel
/-- Cell 3 at j = 887: u = 11 + 887*16 = 14203, B = 8181010, arrivals 131/126. -/
theorem cell3_arrivals :
    iter 131 8181010 = 1 ∧ iter 126 73629089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8181010 ↔ P 73629089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8181010 ≠ iter k 73629089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 887: u = 19 + 887*32 = 28403, B = 16360210, arrivals 78/105. -/
theorem cell4_arrivals :
    iter 78 16360210 = 1 ∧ iter 105 147241889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16360210 ↔ P 147241889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16360210 ≠ iter k 147241889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 887: u = 3 + 887*64 = 56771, B = 32700178, arrivals 198/114. -/
theorem cell5_arrivals :
    iter 198 32700178 = 1 ∧ iter 114 294301601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32700178 ↔ P 294301601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 32700178 = iter 197 294301601 := by
  decide +kernel
/-- Cell 6 at j = 887: u = 99 + 887*128 = 113635, B = 65453842, arrivals 80/145. -/
theorem cell6_arrivals :
    iter 80 65453842 = 1 ∧ iter 145 589084577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65453842 ↔ P 589084577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 65453842 ≠ iter k 589084577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 887: u = 35 + 887*256 = 227107, B = 130813714, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 130813714 = 1 ∧ iter 154 1177323425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130813714 ↔ P 1177323425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 13984994. -/
theorem cell7_meet : iter 27 130813714 = iter 27 1177323425 := by
  decide +kernel
/-- Cell 8 at j = 887: u = 419 + 887*512 = 454563, B = 261828370, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 261828370 = 1 ∧ iter 117 2356455329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261828370 ↔ P 2356455329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 5529179. -/
theorem cell8_meet : iter 23 261828370 = iter 23 2356455329 := by
  decide +kernel
/-- Cell 9 at j = 887: u = 675 + 887*1024 = 908963, B = 523562770, arrivals 110/129. -/
theorem cell9_arrivals :
    iter 110 523562770 = 1 ∧ iter 129 4712064929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523562770 ↔ P 4712064929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 523562770 ≠ iter k 4712064929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 887: u = 163 + 887*2048 = 1816739, B = 1046441746, arrivals 157/157. -/
theorem cell10_arrivals :
    iter 157 1046441746 = 1 ∧ iter 157 9417975713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046441746 ↔ P 9417975713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 974. -/
theorem cell10_meet : iter 66 1046441746 = iter 66 9417975713 := by
  decide +kernel
/-- Cell 11 at j = 887: u = 1187 + 887*4096 = 3634339, B = 2093379346, arrivals 134/112. -/
theorem cell11_arrivals :
    iter 134 2093379346 = 1 ∧ iter 112 18840414113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2093379346 ↔ P 18840414113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 2. -/
theorem cell11_meet : iter 133 2093379346 = iter 133 18840414113 := by
  decide +kernel
/-- Cell 12 at j = 887: u = 7331 + 887*8192 = 7273635, B = 4189613842, arrivals 140/308. -/
theorem cell12_arrivals :
    iter 140 4189613842 = 1 ∧ iter 308 37706524577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4189613842 ↔ P 37706524577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 307, value 2. -/
theorem cell12_meet : iter 307 4189613842 = iter 307 37706524577 := by
  decide +kernel
/-- Cell 13 at j = 887: u = 3235 + 887*16384 = 14535843, B = 8372645650, arrivals 152/290. -/
theorem cell13_arrivals :
    iter 152 8372645650 = 1 ∧ iter 290 75353810849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8372645650 ↔ P 75353810849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 289, value 2. -/
theorem cell13_meet : iter 289 8372645650 = iter 289 75353810849 := by
  decide +kernel
/-- Cell 14 at j = 887: u = 11427 + 887*32768 = 29076643, B = 16748146450, arrivals 221/123. -/
theorem cell14_arrivals :
    iter 221 16748146450 = 1 ∧ iter 123 150733318049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16748146450 ↔ P 150733318049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 220, value 2. -/
theorem cell14_meet : iter 220 16748146450 = iter 220 150733318049 := by
  decide +kernel
/-- Cell 16 at j = 887: u = 27811 + 887*131072 = 116288675, B = 66982276882, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 66982276882 = 1 ∧ iter 209 602840491937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66982276882 ↔ P 602840491937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 2100296. -/
theorem cell16_meet : iter 53 66982276882 = iter 53 602840491937 := by
  decide +kernel
/-- Cell 17 at j = 887: u = 224419 + 887*262144 = 232746147, B = 134061780754, arrivals 248/137. -/
theorem cell17_arrivals :
    iter 248 134061780754 = 1 ∧ iter 137 1206556026785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134061780754 ↔ P 1206556026785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 134061780754 ≠ iter k 1206556026785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 887: u = 93347 + 887*524288 = 465136803, B = 267918798610, arrivals 127/157. -/
theorem cell18_arrivals :
    iter 127 267918798610 = 1 ∧ iter 157 2411269187489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267918798610 ↔ P 2411269187489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 156, value 2. -/
theorem cell18_meet : iter 156 267918798610 = iter 156 2411269187489 := by
  decide +kernel
/-- Cell 28 at j = 887: u = 409824419 + 887*452984832 = 402207370403, B = 231671445352210, arrivals 124/254. -/
theorem cell28_arrivals :
    iter 124 231671445352210 = 1 ∧ iter 254 2085043008169889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231671445352210 ↔ P 2085043008169889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 231671445352210 = iter 253 2085043008169889 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 887: [1, 3, 4, 6, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2044306 ≠ iter k 18398753 ∧
    iter k 8181010 ≠ iter k 73629089 ∧
    iter k 16360210 ≠ iter k 147241889 ∧
    iter k 65453842 ≠ iter k 589084577 ∧
    iter k 523562770 ≠ iter k 4712064929 ∧
    iter k 134061780754 ≠ iter k 1206556026785 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ887
