set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1556.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1556, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1556 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1556.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1556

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










/-- Cell 0 at j = 1556: u = 0 + 1556*2 = 3112, B = 1792594, arrivals 151/124. -/
theorem cell0_arrivals :
    iter 151 1792594 = 1 ∧ iter 124 16133345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1792594 ↔ P 16133345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1792594 ≠ iter k 16133345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1556: u = 1 + 1556*4 = 6225, B = 3585682, arrivals 68/95. -/
theorem cell1_arrivals :
    iter 68 3585682 = 1 ∧ iter 95 32271137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3585682 ↔ P 32271137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3585682 ≠ iter k 32271137 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1556: u = 7 + 1556*8 = 12455, B = 7174162, arrivals 69/172. -/
theorem cell2_arrivals :
    iter 69 7174162 = 1 ∧ iter 172 64567457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7174162 ↔ P 64567457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7174162 ≠ iter k 64567457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1556: u = 11 + 1556*16 = 24907, B = 14346514, arrivals 127/165. -/
theorem cell3_arrivals :
    iter 127 14346514 = 1 ∧ iter 165 129118625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14346514 ↔ P 129118625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 164, value 2. -/
theorem cell3_meet : iter 164 14346514 = iter 164 129118625 := by
  decide +kernel
/-- Cell 4 at j = 1556: u = 19 + 1556*32 = 49811, B = 28691218, arrivals 98/155. -/
theorem cell4_arrivals :
    iter 98 28691218 = 1 ∧ iter 155 258220961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28691218 ↔ P 258220961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 28691218 ≠ iter k 258220961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1556: u = 3 + 1556*64 = 99587, B = 57362194, arrivals 129/137. -/
theorem cell5_arrivals :
    iter 129 57362194 = 1 ∧ iter 137 516259745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57362194 ↔ P 516259745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 57362194 = iter 136 516259745 := by
  decide +kernel
/-- Cell 6 at j = 1556: u = 99 + 1556*128 = 199267, B = 114777874, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 114777874 = 1 ∧ iter 157 1033000865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114777874 ↔ P 1033000865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 1150373. -/
theorem cell6_meet : iter 32 114777874 = iter 32 1033000865 := by
  decide +kernel
/-- Cell 7 at j = 1556: u = 35 + 1556*256 = 398371, B = 229461778, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 229461778 = 1 ∧ iter 177 2065156001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229461778 ↔ P 2065156001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22972088. -/
theorem cell7_meet : iter 16 229461778 = iter 16 2065156001 := by
  decide +kernel
/-- Cell 8 at j = 1556: u = 419 + 1556*512 = 797091, B = 459124498, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 459124498 = 1 ∧ iter 102 4132120481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459124498 ↔ P 4132120481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 79, value 344. -/
theorem cell8_meet : iter 79 459124498 = iter 79 4132120481 := by
  decide +kernel
/-- Cell 9 at j = 1556: u = 675 + 1556*1024 = 1594019, B = 918155026, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 918155026 = 1 ∧ iter 133 8263395233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918155026 ↔ P 8263395233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 21812852. -/
theorem cell9_meet : iter 26 918155026 = iter 26 8263395233 := by
  decide +kernel
/-- Cell 10 at j = 1556: u = 163 + 1556*2048 = 3186851, B = 1835626258, arrivals 161/142. -/
theorem cell10_arrivals :
    iter 161 1835626258 = 1 ∧ iter 142 16520636321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835626258 ↔ P 16520636321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1835626258 ≠ iter k 16520636321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1556: u = 1187 + 1556*4096 = 6374563, B = 3671748370, arrivals 181/105. -/
theorem cell11_arrivals :
    iter 181 3671748370 = 1 ∧ iter 105 33045735329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3671748370 ↔ P 33045735329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3671748370 = iter 180 33045735329 := by
  decide +kernel
/-- Cell 12 at j = 1556: u = 7331 + 1556*8192 = 12754083, B = 7346351890, arrivals 79/163. -/
theorem cell12_arrivals :
    iter 79 7346351890 = 1 ∧ iter 163 66117167009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7346351890 ↔ P 66117167009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7346351890 = iter 162 66117167009 := by
  decide +kernel
/-- Cell 13 at j = 1556: u = 3235 + 1556*16384 = 25496739, B = 14686121746, arrivals 221/183. -/
theorem cell13_arrivals :
    iter 221 14686121746 = 1 ∧ iter 183 132175095713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14686121746 ↔ P 132175095713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 14686121746 = iter 220 132175095713 := by
  decide +kernel
/-- Cell 14 at j = 1556: u = 11427 + 1556*32768 = 50998435, B = 29375098642, arrivals 127/184. -/
theorem cell14_arrivals :
    iter 127 29375098642 = 1 ∧ iter 184 264375887777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29375098642 ↔ P 264375887777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29375098642 ≠ iter k 264375887777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1556: u = 27811 + 1556*131072 = 203975843, B = 117490085650, arrivals 129/162. -/
theorem cell16_arrivals :
    iter 129 117490085650 = 1 ∧ iter 162 1057410770849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117490085650 ↔ P 1057410770849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 117490085650 ≠ iter k 1057410770849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1556: u = 224419 + 1556*262144 = 408120483, B = 235077398290, arrivals 187/141. -/
theorem cell17_arrivals :
    iter 187 235077398290 = 1 ∧ iter 141 2115696584609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235077398290 ↔ P 2115696584609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 186, value 2. -/
theorem cell17_meet : iter 186 235077398290 = iter 186 2115696584609 := by
  decide +kernel
/-- Cell 18 at j = 1556: u = 93347 + 1556*524288 = 815885475, B = 469950033682, arrivals 169/291. -/
theorem cell18_arrivals :
    iter 169 469950033682 = 1 ∧ iter 291 4229550303137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469950033682 ↔ P 4229550303137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 290, value 2. -/
theorem cell18_meet : iter 290 469950033682 = iter 290 4229550303137 := by
  decide +kernel
/-- Cell 28 at j = 1556: u = 409824419 + 1556*452984832 = 705254223011, B = 406226432454418, arrivals 277/147. -/
theorem cell28_arrivals :
    iter 277 406226432454418 = 1 ∧ iter 147 3656037892089761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406226432454418 ↔ P 3656037892089761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 406226432454418 = iter 276 3656037892089761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1556: [0, 1, 2, 4, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1792594 ≠ iter k 16133345 ∧
    iter k 3585682 ≠ iter k 32271137 ∧
    iter k 7174162 ≠ iter k 64567457 ∧
    iter k 28691218 ≠ iter k 258220961 ∧
    iter k 1835626258 ≠ iter k 16520636321 ∧
    iter k 29375098642 ≠ iter k 264375887777 ∧
    iter k 117490085650 ≠ iter k 1057410770849 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1556
