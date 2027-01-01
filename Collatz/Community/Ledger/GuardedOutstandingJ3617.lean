set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3617.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3617, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3617 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3617.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3617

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










/-- Cell 0 at j = 3617: u = 0 + 3617*2 = 7234, B = 4166866, arrivals 103/73. -/
theorem cell0_arrivals :
    iter 103 4166866 = 1 ∧ iter 73 37501793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4166866 ↔ P 37501793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4166866 = iter 102 37501793 := by
  decide +kernel
/-- Cell 1 at j = 3617: u = 1 + 3617*4 = 14469, B = 8334226, arrivals 58/107. -/
theorem cell1_arrivals :
    iter 58 8334226 = 1 ∧ iter 107 75008033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8334226 ↔ P 75008033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8334226 ≠ iter k 75008033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3617: u = 7 + 3617*8 = 28943, B = 16671250, arrivals 78/108. -/
theorem cell2_arrivals :
    iter 78 16671250 = 1 ∧ iter 108 150041249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16671250 ↔ P 150041249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 2. -/
theorem cell2_meet : iter 107 16671250 = iter 107 150041249 := by
  decide +kernel
/-- Cell 3 at j = 3617: u = 11 + 3617*16 = 57883, B = 33340690, arrivals 152/152. -/
theorem cell3_arrivals :
    iter 152 33340690 = 1 ∧ iter 152 300066209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33340690 ↔ P 300066209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 11909. -/
theorem cell3_meet : iter 59 33340690 = iter 59 300066209 := by
  decide +kernel
/-- Cell 4 at j = 3617: u = 19 + 3617*32 = 115763, B = 66679570, arrivals 210/210. -/
theorem cell4_arrivals :
    iter 210 66679570 = 1 ∧ iter 210 600116129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66679570 ↔ P 600116129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 4224332. -/
theorem cell4_meet : iter 23 66679570 = iter 23 600116129 := by
  decide +kernel
/-- Cell 5 at j = 3617: u = 3 + 3617*64 = 231491, B = 133338898, arrivals 97/208. -/
theorem cell5_arrivals :
    iter 97 133338898 = 1 ∧ iter 208 1200050081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133338898 ↔ P 1200050081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 133338898 ≠ iter k 1200050081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3617: u = 99 + 3617*128 = 463075, B = 266731282, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 266731282 = 1 ∧ iter 98 2400581537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266731282 ↔ P 2400581537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 1002503. -/
theorem cell6_meet : iter 35 266731282 = iter 35 2400581537 := by
  decide +kernel
/-- Cell 7 at j = 3617: u = 35 + 3617*256 = 925987, B = 533368594, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 533368594 = 1 ∧ iter 113 4800317345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533368594 ↔ P 4800317345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80095628. -/
theorem cell7_meet : iter 17 533368594 = iter 17 4800317345 := by
  decide +kernel
/-- Cell 8 at j = 3617: u = 419 + 3617*512 = 1852323, B = 1066938130, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1066938130 = 1 ∧ iter 138 9602443169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1066938130 ↔ P 9602443169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 135186833. -/
theorem cell8_meet : iter 22 1066938130 = iter 22 9602443169 := by
  decide +kernel
/-- Cell 9 at j = 3617: u = 675 + 3617*1024 = 3704483, B = 2133782290, arrivals 115/158. -/
theorem cell9_arrivals :
    iter 115 2133782290 = 1 ∧ iter 158 19204040609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2133782290 ↔ P 19204040609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2133782290 ≠ iter k 19204040609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3617: u = 163 + 3617*2048 = 7407779, B = 4266880786, arrivals 132/373. -/
theorem cell10_arrivals :
    iter 132 4266880786 = 1 ∧ iter 373 38401927073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4266880786 ↔ P 38401927073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4266880786 ≠ iter k 38401927073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3617: u = 1187 + 3617*4096 = 14816419, B = 8534257426, arrivals 103/214. -/
theorem cell11_arrivals :
    iter 103 8534257426 = 1 ∧ iter 214 76808316833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8534257426 ↔ P 76808316833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8534257426 ≠ iter k 76808316833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3617: u = 7331 + 3617*8192 = 29637795, B = 17071370002, arrivals 85/118. -/
theorem cell12_arrivals :
    iter 85 17071370002 = 1 ∧ iter 118 153642330017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17071370002 ↔ P 153642330017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17071370002 ≠ iter k 153642330017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3617: u = 3235 + 3617*16384 = 59264163, B = 34136157970, arrivals 208/119. -/
theorem cell13_arrivals :
    iter 208 34136157970 = 1 ∧ iter 119 307225421729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34136157970 ↔ P 307225421729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34136157970 ≠ iter k 307225421729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3617: u = 11427 + 3617*32768 = 118533283, B = 68275171090, arrivals 293/152. -/
theorem cell14_arrivals :
    iter 293 68275171090 = 1 ∧ iter 152 614476539809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68275171090 ↔ P 614476539809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68275171090 ≠ iter k 614476539809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3617: u = 27811 + 3617*131072 = 474115235, B = 273090375442, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 273090375442 = 1 ∧ iter 154 2457813378977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273090375442 ↔ P 2457813378977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 549893. -/
theorem cell16_meet : iter 95 273090375442 = iter 95 2457813378977 := by
  decide +kernel
/-- Cell 17 at j = 3617: u = 224419 + 3617*262144 = 948399267, B = 546277977874, arrivals 185/250. -/
theorem cell17_arrivals :
    iter 185 546277977874 = 1 ∧ iter 250 4916501800865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546277977874 ↔ P 4916501800865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 546277977874 ≠ iter k 4916501800865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3617: u = 93347 + 3617*524288 = 1896443043, B = 1092351192850, arrivals 110/221. -/
theorem cell18_arrivals :
    iter 110 1092351192850 = 1 ∧ iter 221 9831160735649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092351192850 ↔ P 9831160735649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1092351192850 ≠ iter k 9831160735649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3617: u = 409824419 + 3617*452984832 = 1638855961763, B = 943981033975570, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 943981033975570 = 1 ∧ iter 264 8495829305780129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943981033975570 ↔ P 8495829305780129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 14048175512. -/
theorem cell28_meet : iter 62 943981033975570 = iter 62 8495829305780129 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3617: [1, 5, 9, 10, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8334226 ≠ iter k 75008033 ∧
    iter k 133338898 ≠ iter k 1200050081 ∧
    iter k 2133782290 ≠ iter k 19204040609 ∧
    iter k 4266880786 ≠ iter k 38401927073 ∧
    iter k 8534257426 ≠ iter k 76808316833 ∧
    iter k 17071370002 ≠ iter k 153642330017 ∧
    iter k 34136157970 ≠ iter k 307225421729 ∧
    iter k 68275171090 ≠ iter k 614476539809 ∧
    iter k 546277977874 ≠ iter k 4916501800865 ∧
    iter k 1092351192850 ≠ iter k 9831160735649 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3617
