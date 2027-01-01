set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3931.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3931, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3931 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3931.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3931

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










/-- Cell 0 at j = 3931: u = 0 + 3931*2 = 7862, B = 4528594, arrivals 119/138. -/
theorem cell0_arrivals :
    iter 119 4528594 = 1 ∧ iter 138 40757345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4528594 ↔ P 40757345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4528594 ≠ iter k 40757345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3931: u = 1 + 3931*4 = 15725, B = 9057682, arrivals 63/93. -/
theorem cell1_arrivals :
    iter 63 9057682 = 1 ∧ iter 93 81519137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9057682 ↔ P 81519137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 9057682 = iter 92 81519137 := by
  decide +kernel
/-- Cell 2 at j = 3931: u = 7 + 3931*8 = 31455, B = 18118162, arrivals 121/140. -/
theorem cell2_arrivals :
    iter 121 18118162 = 1 ∧ iter 140 163063457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18118162 ↔ P 163063457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18118162 ≠ iter k 163063457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3931: u = 11 + 3931*16 = 62907, B = 36234514, arrivals 141/95. -/
theorem cell3_arrivals :
    iter 141 36234514 = 1 ∧ iter 95 326110625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36234514 ↔ P 326110625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 36234514 = iter 140 326110625 := by
  decide +kernel
/-- Cell 4 at j = 3931: u = 19 + 3931*32 = 125811, B = 72467218, arrivals 112/177. -/
theorem cell4_arrivals :
    iter 112 72467218 = 1 ∧ iter 177 652204961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72467218 ↔ P 652204961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72467218 ≠ iter k 652204961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3931: u = 3 + 3931*64 = 251587, B = 144914194, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 144914194 = 1 ∧ iter 151 1304227745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144914194 ↔ P 1304227745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 101. -/
theorem cell5_meet : iter 133 144914194 = iter 133 1304227745 := by
  decide +kernel
/-- Cell 6 at j = 3931: u = 99 + 3931*128 = 503267, B = 289881874, arrivals 171/152. -/
theorem cell6_arrivals :
    iter 171 289881874 = 1 ∧ iter 152 2608936865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289881874 ↔ P 2608936865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 289881874 ≠ iter k 2608936865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3931: u = 35 + 3931*256 = 1006371, B = 579669778, arrivals 153/180. -/
theorem cell7_arrivals :
    iter 153 579669778 = 1 ∧ iter 180 5217028001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579669778 ↔ P 5217028001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 579669778 ≠ iter k 5217028001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3931: u = 419 + 3931*512 = 2013091, B = 1159540498, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1159540498 = 1 ∧ iter 100 10435864481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159540498 ↔ P 10435864481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 64, value 116480. -/
theorem cell8_meet : iter 64 1159540498 = iter 64 10435864481 := by
  decide +kernel
/-- Cell 9 at j = 3931: u = 675 + 3931*1024 = 4026019, B = 2318987026, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2318987026 = 1 ∧ iter 193 20870883233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2318987026 ↔ P 20870883233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 689438. -/
theorem cell9_meet : iter 45 2318987026 = iter 45 20870883233 := by
  decide +kernel
/-- Cell 10 at j = 3931: u = 163 + 3931*2048 = 8050851, B = 4637290258, arrivals 175/240. -/
theorem cell10_arrivals :
    iter 175 4637290258 = 1 ∧ iter 240 41735612321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4637290258 ↔ P 41735612321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4637290258 ≠ iter k 41735612321 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3931: u = 1187 + 3931*4096 = 16102563, B = 9275076370, arrivals 214/100. -/
theorem cell11_arrivals :
    iter 214 9275076370 = 1 ∧ iter 100 83475687329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9275076370 ↔ P 83475687329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 213, value 2. -/
theorem cell11_meet : iter 213 9275076370 = iter 213 83475687329 := by
  decide +kernel
/-- Cell 12 at j = 3931: u = 7331 + 3931*8192 = 32210083, B = 18553007890, arrivals 215/177. -/
theorem cell12_arrivals :
    iter 215 18553007890 = 1 ∧ iter 177 166977071009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18553007890 ↔ P 166977071009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18553007890 = iter 214 166977071009 := by
  decide +kernel
/-- Cell 13 at j = 3931: u = 3235 + 3931*16384 = 64408739, B = 37099433746, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 37099433746 = 1 ∧ iter 124 333894903713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37099433746 ↔ P 333894903713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 83, value 1259192. -/
theorem cell13_meet : iter 83 37099433746 = iter 83 333894903713 := by
  decide +kernel
/-- Cell 14 at j = 3931: u = 11427 + 3931*32768 = 128822435, B = 74201722642, arrivals 244/244. -/
theorem cell14_arrivals :
    iter 244 74201722642 = 1 ∧ iter 244 667815503777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74201722642 ↔ P 667815503777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 138, value 4799. -/
theorem cell14_meet : iter 138 74201722642 = iter 138 667815503777 := by
  decide +kernel
/-- Cell 16 at j = 3931: u = 27811 + 3931*131072 = 515271843, B = 296796581650, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 296796581650 = 1 ∧ iter 162 2671169234849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296796581650 ↔ P 2671169234849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 587589563. -/
theorem cell16_meet : iter 28 296796581650 = iter 28 2671169234849 := by
  decide +kernel
/-- Cell 17 at j = 3931: u = 224419 + 3931*262144 = 1030712483, B = 593690390290, arrivals 163/228. -/
theorem cell17_arrivals :
    iter 163 593690390290 = 1 ∧ iter 228 5343213512609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593690390290 ↔ P 5343213512609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 593690390290 ≠ iter k 5343213512609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3931: u = 93347 + 3931*524288 = 2061069475, B = 1187176017682, arrivals 110/248. -/
theorem cell18_arrivals :
    iter 110 1187176017682 = 1 ∧ iter 248 10684584159137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187176017682 ↔ P 10684584159137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1187176017682 = iter 247 10684584159137 := by
  decide +kernel
/-- Cell 28 at j = 3931: u = 409824419 + 3931*452984832 = 1781093199011, B = 1025909682630418, arrivals 196/196. -/
theorem cell28_arrivals :
    iter 196 1025909682630418 = 1 ∧ iter 196 9233187143673761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025909682630418 ↔ P 9233187143673761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 135557376410. -/
theorem cell28_meet : iter 43 1025909682630418 = iter 43 9233187143673761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3931: [0, 2, 4, 6, 7, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4528594 ≠ iter k 40757345 ∧
    iter k 18118162 ≠ iter k 163063457 ∧
    iter k 72467218 ≠ iter k 652204961 ∧
    iter k 289881874 ≠ iter k 2608936865 ∧
    iter k 579669778 ≠ iter k 5217028001 ∧
    iter k 4637290258 ≠ iter k 41735612321 ∧
    iter k 593690390290 ≠ iter k 5343213512609 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3931
