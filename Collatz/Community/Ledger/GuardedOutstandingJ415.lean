set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 415.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 415, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 415 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 415.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ415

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










/-- Cell 0 at j = 415: u = 0 + 415*2 = 830, B = 478162, arrivals 103/92. -/
theorem cell0_arrivals :
    iter 103 478162 = 1 ∧ iter 92 4303457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478162 ↔ P 4303457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 478162 ≠ iter k 4303457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 415: u = 1 + 415*4 = 1661, B = 956818, arrivals 82/158. -/
theorem cell1_arrivals :
    iter 82 956818 = 1 ∧ iter 158 8611361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956818 ↔ P 8611361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 956818 = iter 157 8611361 := by
  decide +kernel
/-- Cell 2 at j = 415: u = 7 + 415*8 = 3327, B = 1916434, arrivals 140/159. -/
theorem cell2_arrivals :
    iter 140 1916434 = 1 ∧ iter 159 17247905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1916434 ↔ P 17247905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1916434 ≠ iter k 17247905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 415: u = 11 + 415*16 = 6651, B = 3831058, arrivals 141/57. -/
theorem cell3_arrivals :
    iter 141 3831058 = 1 ∧ iter 57 34479521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3831058 ↔ P 34479521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 3831058 = iter 140 34479521 := by
  decide +kernel
/-- Cell 4 at j = 415: u = 19 + 415*32 = 13299, B = 7660306, arrivals 85/77. -/
theorem cell4_arrivals :
    iter 85 7660306 = 1 ∧ iter 77 68942753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7660306 ↔ P 68942753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 2. -/
theorem cell4_meet : iter 84 7660306 = iter 84 68942753 := by
  decide +kernel
/-- Cell 5 at j = 415: u = 3 + 415*64 = 26563, B = 15300370, arrivals 62/135. -/
theorem cell5_arrivals :
    iter 62 15300370 = 1 ∧ iter 135 137703329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15300370 ↔ P 137703329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15300370 ≠ iter k 137703329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 415: u = 99 + 415*128 = 53219, B = 30654226, arrivals 90/117. -/
theorem cell6_arrivals :
    iter 90 30654226 = 1 ∧ iter 117 275888033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30654226 ↔ P 275888033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30654226 ≠ iter k 275888033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 415: u = 35 + 415*256 = 106275, B = 61214482, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 61214482 = 1 ∧ iter 126 550930337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61214482 ↔ P 550930337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 13788812. -/
theorem cell7_meet : iter 18 61214482 = iter 18 550930337 := by
  decide +kernel
/-- Cell 8 at j = 415: u = 419 + 415*512 = 212899, B = 122629906, arrivals 141/127. -/
theorem cell8_arrivals :
    iter 141 122629906 = 1 ∧ iter 127 1103669153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122629906 ↔ P 1103669153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 122629906 = iter 140 1103669153 := by
  decide +kernel
/-- Cell 9 at j = 415: u = 675 + 415*1024 = 425635, B = 245165842, arrivals 120/120. -/
theorem cell9_arrivals :
    iter 120 245165842 = 1 ∧ iter 120 2206492577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245165842 ↔ P 2206492577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 1092089. -/
theorem cell9_meet : iter 30 245165842 = iter 30 2206492577 := by
  decide +kernel
/-- Cell 10 at j = 415: u = 163 + 415*2048 = 850083, B = 489647890, arrivals 121/102. -/
theorem cell10_arrivals :
    iter 121 489647890 = 1 ∧ iter 102 4406831009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489647890 ↔ P 4406831009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 489647890 ≠ iter k 4406831009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 415: u = 1187 + 415*4096 = 1701027, B = 979791634, arrivals 168/290. -/
theorem cell11_arrivals :
    iter 168 979791634 = 1 ∧ iter 290 8818124705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979791634 ↔ P 8818124705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 289, value 2. -/
theorem cell11_meet : iter 289 979791634 = iter 289 8818124705 := by
  decide +kernel
/-- Cell 12 at j = 415: u = 7331 + 415*8192 = 3407011, B = 1962438418, arrivals 169/207. -/
theorem cell12_arrivals :
    iter 169 1962438418 = 1 ∧ iter 207 17661945761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1962438418 ↔ P 17661945761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 1962438418 = iter 206 17661945761 := by
  decide +kernel
/-- Cell 13 at j = 415: u = 3235 + 415*16384 = 6802595, B = 3918294802, arrivals 162/254. -/
theorem cell13_arrivals :
    iter 162 3918294802 = 1 ∧ iter 254 35264653217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3918294802 ↔ P 35264653217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 253, value 2. -/
theorem cell13_meet : iter 253 3918294802 = iter 253 35264653217 := by
  decide +kernel
/-- Cell 14 at j = 415: u = 11427 + 415*32768 = 13610147, B = 7839444754, arrivals 87/179. -/
theorem cell14_arrivals :
    iter 87 7839444754 = 1 ∧ iter 179 70555002785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7839444754 ↔ P 70555002785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 7839444754 = iter 178 70555002785 := by
  decide +kernel
/-- Cell 16 at j = 415: u = 27811 + 415*131072 = 54422691, B = 31347470098, arrivals 146/211. -/
theorem cell16_arrivals :
    iter 146 31347470098 = 1 ∧ iter 211 282127230881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31347470098 ↔ P 282127230881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 31347470098 ≠ iter k 282127230881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 415: u = 224419 + 415*262144 = 109014179, B = 62792167186, arrivals 136/101. -/
theorem cell17_arrivals :
    iter 136 62792167186 = 1 ∧ iter 101 565129504673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62792167186 ↔ P 565129504673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 62792167186 ≠ iter k 565129504673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 415: u = 93347 + 415*524288 = 217672867, B = 125379571474, arrivals 259/335. -/
theorem cell18_arrivals :
    iter 259 125379571474 = 1 ∧ iter 335 1128416143265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125379571474 ↔ P 1128416143265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 334, value 2. -/
theorem cell18_meet : iter 334 125379571474 = iter 334 1128416143265 := by
  decide +kernel
/-- Cell 28 at j = 415: u = 409824419 + 415*452984832 = 188398529699, B = 108517553106706, arrivals 226/142. -/
theorem cell28_arrivals :
    iter 226 108517553106706 = 1 ∧ iter 142 976657977960353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108517553106706 ↔ P 976657977960353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 108517553106706 = iter 225 976657977960353 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 415: [0, 2, 5, 6, 10, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 478162 ≠ iter k 4303457 ∧
    iter k 1916434 ≠ iter k 17247905 ∧
    iter k 15300370 ≠ iter k 137703329 ∧
    iter k 30654226 ≠ iter k 275888033 ∧
    iter k 489647890 ≠ iter k 4406831009 ∧
    iter k 31347470098 ≠ iter k 282127230881 ∧
    iter k 62792167186 ≠ iter k 565129504673 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ415
