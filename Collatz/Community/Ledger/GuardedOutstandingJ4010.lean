set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4010.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4010, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4010 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4010.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4010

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










/-- Cell 0 at j = 4010: u = 0 + 4010*2 = 8020, B = 4619602, arrivals 138/108. -/
theorem cell0_arrivals :
    iter 138 4619602 = 1 ∧ iter 108 41576417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4619602 ↔ P 41576417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4619602 = iter 137 41576417 := by
  decide +kernel
/-- Cell 1 at j = 4010: u = 1 + 4010*4 = 16041, B = 9239698, arrivals 109/166. -/
theorem cell1_arrivals :
    iter 109 9239698 = 1 ∧ iter 166 83157281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9239698 ↔ P 83157281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9239698 ≠ iter k 83157281 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4010: u = 7 + 4010*8 = 32087, B = 18482194, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18482194 = 1 ∧ iter 110 166339745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18482194 ↔ P 166339745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 76, value 8930. -/
theorem cell2_meet : iter 76 18482194 = iter 76 166339745 := by
  decide +kernel
/-- Cell 3 at j = 4010: u = 11 + 4010*16 = 64171, B = 36962578, arrivals 92/111. -/
theorem cell3_arrivals :
    iter 92 36962578 = 1 ∧ iter 111 332663201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36962578 ↔ P 332663201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36962578 ≠ iter k 332663201 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4010: u = 19 + 4010*32 = 128339, B = 73923346, arrivals 112/215. -/
theorem cell4_arrivals :
    iter 112 73923346 = 1 ∧ iter 215 665310113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73923346 ↔ P 665310113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73923346 ≠ iter k 665310113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4010: u = 3 + 4010*64 = 256643, B = 147826450, arrivals 178/216. -/
theorem cell5_arrivals :
    iter 178 147826450 = 1 ∧ iter 216 1330438049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147826450 ↔ P 1330438049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 215, value 2. -/
theorem cell5_meet : iter 215 147826450 = iter 215 1330438049 := by
  decide +kernel
/-- Cell 6 at j = 4010: u = 99 + 4010*128 = 513379, B = 295706386, arrivals 114/128. -/
theorem cell6_arrivals :
    iter 114 295706386 = 1 ∧ iter 128 2661357473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295706386 ↔ P 2661357473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 295706386 = iter 127 2661357473 := by
  decide +kernel
/-- Cell 7 at j = 4010: u = 35 + 4010*256 = 1026595, B = 591318802, arrivals 126/115. -/
theorem cell7_arrivals :
    iter 126 591318802 = 1 ∧ iter 115 5321869217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591318802 ↔ P 5321869217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 591318802 ≠ iter k 5321869217 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4010: u = 419 + 4010*512 = 2053539, B = 1182838546, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1182838546 = 1 ∧ iter 116 10645546913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182838546 ↔ P 10645546913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 299744084. -/
theorem cell8_meet : iter 21 1182838546 = iter 21 10645546913 := by
  decide +kernel
/-- Cell 9 at j = 4010: u = 675 + 4010*1024 = 4106915, B = 2365583122, arrivals 163/166. -/
theorem cell9_arrivals :
    iter 163 2365583122 = 1 ∧ iter 166 21290248097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2365583122 ↔ P 21290248097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2365583122 ≠ iter k 21290248097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4010: u = 163 + 4010*2048 = 8212643, B = 4730482450, arrivals 259/221. -/
theorem cell10_arrivals :
    iter 259 4730482450 = 1 ∧ iter 221 42574342049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4730482450 ↔ P 42574342049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4730482450 = iter 258 42574342049 := by
  decide +kernel
/-- Cell 11 at j = 4010: u = 1187 + 4010*4096 = 16426147, B = 9461460754, arrivals 176/157. -/
theorem cell11_arrivals :
    iter 176 9461460754 = 1 ∧ iter 157 85153146785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9461460754 ↔ P 85153146785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9461460754 ≠ iter k 85153146785 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4010: u = 7331 + 4010*8192 = 32857251, B = 18925776658, arrivals 231/158. -/
theorem cell12_arrivals :
    iter 231 18925776658 = 1 ∧ iter 158 170331989921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18925776658 ↔ P 170331989921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18925776658 ≠ iter k 170331989921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4010: u = 3235 + 4010*16384 = 65703075, B = 37844971282, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 37844971282 = 1 ∧ iter 159 340604741537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37844971282 ↔ P 340604741537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 120014426. -/
theorem cell13_meet : iter 40 37844971282 = iter 40 340604741537 := by
  decide +kernel
/-- Cell 14 at j = 4010: u = 11427 + 4010*32768 = 131411107, B = 75692797714, arrivals 122/136. -/
theorem cell14_arrivals :
    iter 122 75692797714 = 1 ∧ iter 136 681235179425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75692797714 ↔ P 681235179425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 135, value 2. -/
theorem cell14_meet : iter 135 75692797714 = iter 135 681235179425 := by
  decide +kernel
/-- Cell 16 at j = 4010: u = 27811 + 4010*131072 = 525626531, B = 302760881938, arrivals 124/162. -/
theorem cell16_arrivals :
    iter 124 302760881938 = 1 ∧ iter 162 2724847937441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302760881938 ↔ P 2724847937441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 302760881938 = iter 161 2724847937441 := by
  decide +kernel
/-- Cell 17 at j = 4010: u = 224419 + 4010*262144 = 1051421859, B = 605618990866, arrivals 139/128. -/
theorem cell17_arrivals :
    iter 139 605618990866 = 1 ∧ iter 128 5450570917793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605618990866 ↔ P 5450570917793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 605618990866 ≠ iter k 5450570917793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4010: u = 93347 + 4010*524288 = 2102488227, B = 1211033218834, arrivals 164/229. -/
theorem cell18_arrivals :
    iter 164 1211033218834 = 1 ∧ iter 229 10899298969505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211033218834 ↔ P 10899298969505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1211033218834 ≠ iter k 10899298969505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4010: u = 409824419 + 4010*452984832 = 1816879000739, B = 1046522304425746, arrivals 215/180. -/
theorem cell28_arrivals :
    iter 215 1046522304425746 = 1 ∧ iter 180 9418700739831713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046522304425746 ↔ P 9418700739831713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1046522304425746 ≠ iter k 9418700739831713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4010: [1, 3, 4, 7, 9, 11, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9239698 ≠ iter k 83157281 ∧
    iter k 36962578 ≠ iter k 332663201 ∧
    iter k 73923346 ≠ iter k 665310113 ∧
    iter k 591318802 ≠ iter k 5321869217 ∧
    iter k 2365583122 ≠ iter k 21290248097 ∧
    iter k 9461460754 ≠ iter k 85153146785 ∧
    iter k 18925776658 ≠ iter k 170331989921 ∧
    iter k 605618990866 ≠ iter k 5450570917793 ∧
    iter k 1211033218834 ≠ iter k 10899298969505 ∧
    iter k 1046522304425746 ≠ iter k 9418700739831713 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4010
