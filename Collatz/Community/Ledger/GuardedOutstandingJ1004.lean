set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1004.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1004, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1004 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1004.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1004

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










/-- Cell 0 at j = 1004: u = 0 + 1004*2 = 2008, B = 1156690, arrivals 60/90. -/
theorem cell0_arrivals :
    iter 60 1156690 = 1 ∧ iter 90 10410209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156690 ↔ P 10410209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 1156690 = iter 89 10410209 := by
  decide +kernel
/-- Cell 1 at j = 1004: u = 1 + 1004*4 = 4017, B = 2313874, arrivals 61/126. -/
theorem cell1_arrivals :
    iter 61 2313874 = 1 ∧ iter 126 20824865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2313874 ↔ P 20824865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2313874 ≠ iter k 20824865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1004: u = 7 + 1004*8 = 8039, B = 4630546, arrivals 89/108. -/
theorem cell2_arrivals :
    iter 89 4630546 = 1 ∧ iter 108 41674913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4630546 ↔ P 41674913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4630546 ≠ iter k 41674913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1004: u = 11 + 1004*16 = 16075, B = 9259282, arrivals 155/109. -/
theorem cell3_arrivals :
    iter 155 9259282 = 1 ∧ iter 109 83333537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9259282 ↔ P 83333537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 9259282 = iter 154 83333537 := by
  decide +kernel
/-- Cell 4 at j = 1004: u = 19 + 1004*32 = 32147, B = 18516754, arrivals 94/167. -/
theorem cell4_arrivals :
    iter 94 18516754 = 1 ∧ iter 167 166650785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18516754 ↔ P 166650785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18516754 ≠ iter k 166650785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1004: u = 3 + 1004*64 = 64259, B = 37013266, arrivals 95/195. -/
theorem cell5_arrivals :
    iter 95 37013266 = 1 ∧ iter 195 333119393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37013266 ↔ P 333119393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 37013266 = iter 194 333119393 := by
  decide +kernel
/-- Cell 6 at j = 1004: u = 99 + 1004*128 = 128611, B = 74080018, arrivals 150/93. -/
theorem cell6_arrivals :
    iter 150 74080018 = 1 ∧ iter 93 666720161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74080018 ↔ P 666720161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74080018 ≠ iter k 666720161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1004: u = 35 + 1004*256 = 257059, B = 148066066, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 148066066 = 1 ∧ iter 159 1332594593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148066066 ↔ P 1332594593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14823326. -/
theorem cell7_meet : iter 16 148066066 = iter 16 1332594593 := by
  decide +kernel
/-- Cell 8 at j = 1004: u = 419 + 1004*512 = 514467, B = 296333074, arrivals 141/95. -/
theorem cell8_arrivals :
    iter 141 296333074 = 1 ∧ iter 95 2666997665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296333074 ↔ P 2666997665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 296333074 = iter 140 2666997665 := by
  decide +kernel
/-- Cell 9 at j = 1004: u = 675 + 1004*1024 = 1028771, B = 592572178, arrivals 161/142. -/
theorem cell9_arrivals :
    iter 161 592572178 = 1 ∧ iter 142 5333149601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592572178 ↔ P 5333149601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 592572178 ≠ iter k 5333149601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1004: u = 163 + 1004*2048 = 2056355, B = 1184460562, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 1184460562 = 1 ∧ iter 100 10660145057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184460562 ↔ P 10660145057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 2648. -/
theorem cell10_meet : iter 79 1184460562 = iter 79 10660145057 := by
  decide +kernel
/-- Cell 11 at j = 1004: u = 1187 + 1004*4096 = 4113571, B = 2369416978, arrivals 136/220. -/
theorem cell11_arrivals :
    iter 136 2369416978 = 1 ∧ iter 220 21324752801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2369416978 ↔ P 21324752801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 219, value 2. -/
theorem cell11_meet : iter 219 2369416978 = iter 219 21324752801 := by
  decide +kernel
/-- Cell 12 at j = 1004: u = 7331 + 1004*8192 = 8232099, B = 4741689106, arrivals 99/213. -/
theorem cell12_arrivals :
    iter 99 4741689106 = 1 ∧ iter 213 42675201953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4741689106 ↔ P 42675201953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 4741689106 = iter 212 42675201953 := by
  decide +kernel
/-- Cell 13 at j = 1004: u = 3235 + 1004*16384 = 16452771, B = 9476796178, arrivals 165/103. -/
theorem cell13_arrivals :
    iter 165 9476796178 = 1 ∧ iter 103 85291165601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9476796178 ↔ P 85291165601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 9476796178 = iter 164 85291165601 := by
  decide +kernel
/-- Cell 14 at j = 1004: u = 11427 + 1004*32768 = 32910499, B = 18956447506, arrivals 101/166. -/
theorem cell14_arrivals :
    iter 101 18956447506 = 1 ∧ iter 166 170608027553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18956447506 ↔ P 170608027553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18956447506 ≠ iter k 170608027553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1004: u = 27811 + 1004*131072 = 131624099, B = 75815481106, arrivals 160/168. -/
theorem cell16_arrivals :
    iter 160 75815481106 = 1 ∧ iter 168 682339329953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75815481106 ↔ P 682339329953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 75815481106 = iter 167 682339329953 := by
  decide +kernel
/-- Cell 17 at j = 1004: u = 224419 + 1004*262144 = 263416995, B = 151728189202, arrivals 226/199. -/
theorem cell17_arrivals :
    iter 226 151728189202 = 1 ∧ iter 199 1365553702817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151728189202 ↔ P 1365553702817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 151728189202 ≠ iter k 1365553702817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1004: u = 93347 + 1004*524288 = 526478499, B = 303251615506, arrivals 162/138. -/
theorem cell18_arrivals :
    iter 162 303251615506 = 1 ∧ iter 138 2729264539553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303251615506 ↔ P 2729264539553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 303251615506 = iter 161 2729264539553 := by
  decide +kernel
/-- Cell 28 at j = 1004: u = 409824419 + 1004*452984832 = 455206595747, B = 262198999150354, arrivals 251/205. -/
theorem cell28_arrivals :
    iter 251 262198999150354 = 1 ∧ iter 205 2359790992353185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262198999150354 ↔ P 2359790992353185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 262198999150354 = iter 250 2359790992353185 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1004: [1, 2, 4, 6, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2313874 ≠ iter k 20824865 ∧
    iter k 4630546 ≠ iter k 41674913 ∧
    iter k 18516754 ≠ iter k 166650785 ∧
    iter k 74080018 ≠ iter k 666720161 ∧
    iter k 592572178 ≠ iter k 5333149601 ∧
    iter k 18956447506 ≠ iter k 170608027553 ∧
    iter k 151728189202 ≠ iter k 1365553702817 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1004
