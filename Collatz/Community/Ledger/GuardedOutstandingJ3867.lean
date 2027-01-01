set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3867.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3867, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3867 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3867.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3867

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










/-- Cell 0 at j = 3867: u = 0 + 3867*2 = 7734, B = 4454866, arrivals 127/165. -/
theorem cell0_arrivals :
    iter 127 4454866 = 1 ∧ iter 165 40093793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4454866 ↔ P 40093793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4454866 = iter 164 40093793 := by
  decide +kernel
/-- Cell 1 at j = 3867: u = 1 + 3867*4 = 15469, B = 8910226, arrivals 139/82. -/
theorem cell1_arrivals :
    iter 139 8910226 = 1 ∧ iter 82 80192033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8910226 ↔ P 80192033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8910226 ≠ iter k 80192033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3867: u = 7 + 3867*8 = 30943, B = 17823250, arrivals 110/83. -/
theorem cell2_arrivals :
    iter 110 17823250 = 1 ∧ iter 83 160409249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17823250 ↔ P 160409249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17823250 ≠ iter k 160409249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3867: u = 11 + 3867*16 = 61883, B = 35644690, arrivals 141/149. -/
theorem cell3_arrivals :
    iter 141 35644690 = 1 ∧ iter 149 320802209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35644690 ↔ P 320802209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 35644690 = iter 148 320802209 := by
  decide +kernel
/-- Cell 4 at j = 3867: u = 19 + 3867*32 = 123763, B = 71287570, arrivals 161/112. -/
theorem cell4_arrivals :
    iter 161 71287570 = 1 ∧ iter 112 641588129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71287570 ↔ P 641588129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71287570 ≠ iter k 641588129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3867: u = 3 + 3867*64 = 247491, B = 142554898, arrivals 170/86. -/
theorem cell5_arrivals :
    iter 170 142554898 = 1 ∧ iter 86 1282994081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142554898 ↔ P 1282994081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 142554898 = iter 169 1282994081 := by
  decide +kernel
/-- Cell 6 at j = 3867: u = 99 + 3867*128 = 495075, B = 285163282, arrivals 152/152. -/
theorem cell6_arrivals :
    iter 152 285163282 = 1 ∧ iter 152 2566469537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285163282 ↔ P 2566469537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 305552. -/
theorem cell6_meet : iter 59 285163282 = iter 59 2566469537 := by
  decide +kernel
/-- Cell 7 at j = 3867: u = 35 + 3867*256 = 989987, B = 570232594, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 570232594 = 1 ∧ iter 134 5132093345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570232594 ↔ P 5132093345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 308621387. -/
theorem cell7_meet : iter 31 570232594 = iter 31 5132093345 := by
  decide +kernel
/-- Cell 8 at j = 3867: u = 419 + 3867*512 = 1980323, B = 1140666130, arrivals 135/203. -/
theorem cell8_arrivals :
    iter 135 1140666130 = 1 ∧ iter 203 10265995169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140666130 ↔ P 10265995169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1140666130 = iter 202 10265995169 := by
  decide +kernel
/-- Cell 9 at j = 3867: u = 675 + 3867*1024 = 3960483, B = 2281238290, arrivals 155/136. -/
theorem cell9_arrivals :
    iter 155 2281238290 = 1 ∧ iter 136 20531144609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2281238290 ↔ P 20531144609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2281238290 ≠ iter k 20531144609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3867: u = 163 + 3867*2048 = 7919779, B = 4561792786, arrivals 175/194. -/
theorem cell10_arrivals :
    iter 175 4561792786 = 1 ∧ iter 194 41056135073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4561792786 ↔ P 41056135073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4561792786 ≠ iter k 41056135073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3867: u = 1187 + 3867*4096 = 15840419, B = 9124081426, arrivals 168/92. -/
theorem cell11_arrivals :
    iter 168 9124081426 = 1 ∧ iter 92 82116732833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9124081426 ↔ P 82116732833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 9124081426 = iter 167 82116732833 := by
  decide +kernel
/-- Cell 12 at j = 3867: u = 7331 + 3867*8192 = 31685795, B = 18251018002, arrivals 177/188. -/
theorem cell12_arrivals :
    iter 177 18251018002 = 1 ∧ iter 188 164259162017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18251018002 ↔ P 164259162017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18251018002 ≠ iter k 164259162017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3867: u = 3235 + 3867*16384 = 63360163, B = 36495453970, arrivals 216/124. -/
theorem cell13_arrivals :
    iter 216 36495453970 = 1 ∧ iter 124 328459085729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36495453970 ↔ P 328459085729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 36495453970 = iter 215 328459085729 := by
  decide +kernel
/-- Cell 14 at j = 3867: u = 11427 + 3867*32768 = 126725283, B = 72993763090, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 72993763090 = 1 ∧ iter 217 656943867809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72993763090 ↔ P 656943867809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 55, value 15449339. -/
theorem cell14_meet : iter 55 72993763090 = iter 55 656943867809 := by
  decide +kernel
/-- Cell 16 at j = 3867: u = 27811 + 3867*131072 = 506883235, B = 291964743442, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 291964743442 = 1 ∧ iter 143 2627682690977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291964743442 ↔ P 2627682690977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 578023625. -/
theorem cell16_meet : iter 28 291964743442 = iter 28 2627682690977 := by
  decide +kernel
/-- Cell 17 at j = 3867: u = 224419 + 3867*262144 = 1013935267, B = 584026713874, arrivals 193/228. -/
theorem cell17_arrivals :
    iter 193 584026713874 = 1 ∧ iter 228 5256240424865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584026713874 ↔ P 5256240424865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 584026713874 ≠ iter k 5256240424865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3867: u = 93347 + 3867*524288 = 2027515043, B = 1167848664850, arrivals 221/267. -/
theorem cell18_arrivals :
    iter 221 1167848664850 = 1 ∧ iter 267 10510637983649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167848664850 ↔ P 10510637983649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1167848664850 = iter 266 10510637983649 := by
  decide +kernel
/-- Cell 28 at j = 3867: u = 409824419 + 3867*452984832 = 1752102169763, B = 1009210849783570, arrivals 337/272. -/
theorem cell28_arrivals :
    iter 337 1009210849783570 = 1 ∧ iter 272 9082897648052129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009210849783570 ↔ P 9082897648052129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1009210849783570 ≠ iter k 9082897648052129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3867: [1, 2, 4, 9, 10, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8910226 ≠ iter k 80192033 ∧
    iter k 17823250 ≠ iter k 160409249 ∧
    iter k 71287570 ≠ iter k 641588129 ∧
    iter k 2281238290 ≠ iter k 20531144609 ∧
    iter k 4561792786 ≠ iter k 41056135073 ∧
    iter k 18251018002 ≠ iter k 164259162017 ∧
    iter k 584026713874 ≠ iter k 5256240424865 ∧
    iter k 1009210849783570 ≠ iter k 9082897648052129 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3867
