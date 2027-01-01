set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 176.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 176, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 176 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 176.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ176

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










/-- Cell 0 at j = 176: u = 0 + 176*2 = 352, B = 202834, arrivals 105/94. -/
theorem cell0_arrivals :
    iter 105 202834 = 1 ∧ iter 94 1825505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202834 ↔ P 1825505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 202834 ≠ iter k 1825505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 176: u = 1 + 176*4 = 705, B = 406162, arrivals 68/68. -/
theorem cell1_arrivals :
    iter 68 406162 = 1 ∧ iter 68 3655457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406162 ↔ P 3655457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 26, value 9650. -/
theorem cell1_meet : iter 26 406162 = iter 26 3655457 := by
  decide +kernel
/-- Cell 2 at j = 176: u = 7 + 176*8 = 1415, B = 815122, arrivals 50/153. -/
theorem cell2_arrivals :
    iter 50 815122 = 1 ∧ iter 153 7336097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815122 ↔ P 7336097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 815122 ≠ iter k 7336097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 176: u = 11 + 176*16 = 2827, B = 1628434, arrivals 78/162. -/
theorem cell3_arrivals :
    iter 78 1628434 = 1 ∧ iter 162 14655905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1628434 ↔ P 14655905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 161, value 2. -/
theorem cell3_meet : iter 161 1628434 = iter 161 14655905 := by
  decide +kernel
/-- Cell 4 at j = 176: u = 19 + 176*32 = 5651, B = 3255058, arrivals 136/117. -/
theorem cell4_arrivals :
    iter 136 3255058 = 1 ∧ iter 117 29295521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3255058 ↔ P 29295521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3255058 ≠ iter k 29295521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 176: u = 3 + 176*64 = 11267, B = 6489874, arrivals 83/80. -/
theorem cell5_arrivals :
    iter 83 6489874 = 1 ∧ iter 80 58408865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6489874 ↔ P 58408865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6489874 ≠ iter k 58408865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 176: u = 99 + 176*128 = 22627, B = 13033234, arrivals 157/157. -/
theorem cell6_arrivals :
    iter 157 13033234 = 1 ∧ iter 157 117299105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13033234 ↔ P 117299105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 1238537. -/
theorem cell6_meet : iter 24 13033234 = iter 24 117299105 := by
  decide +kernel
/-- Cell 7 at j = 176: u = 35 + 176*256 = 45091, B = 25972498, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 25972498 = 1 ∧ iter 134 233752481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25972498 ↔ P 233752481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2600183. -/
theorem cell7_meet : iter 16 25972498 = iter 16 233752481 := by
  decide +kernel
/-- Cell 8 at j = 176: u = 419 + 176*512 = 90531, B = 52145938, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 52145938 = 1 ∧ iter 140 469313441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52145938 ↔ P 469313441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3915362. -/
theorem cell8_meet : iter 18 52145938 = iter 18 469313441 := by
  decide +kernel
/-- Cell 9 at j = 176: u = 675 + 176*1024 = 180899, B = 104197906, arrivals 141/149. -/
theorem cell9_arrivals :
    iter 141 104197906 = 1 ∧ iter 149 937781153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104197906 ↔ P 937781153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 104197906 = iter 148 937781153 := by
  decide +kernel
/-- Cell 10 at j = 176: u = 163 + 176*2048 = 360611, B = 207712018, arrivals 69/169. -/
theorem cell10_arrivals :
    iter 69 207712018 = 1 ∧ iter 169 1869408161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207712018 ↔ P 1869408161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 207712018 = iter 168 1869408161 := by
  decide +kernel
/-- Cell 11 at j = 176: u = 1187 + 176*4096 = 722083, B = 415919890, arrivals 124/173. -/
theorem cell11_arrivals :
    iter 124 415919890 = 1 ∧ iter 173 3743279009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415919890 ↔ P 3743279009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 415919890 ≠ iter k 3743279009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 176: u = 7331 + 176*8192 = 1449123, B = 834694930, arrivals 228/228. -/
theorem cell12_arrivals :
    iter 228 834694930 = 1 ∧ iter 228 7512254369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834694930 ↔ P 7512254369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 64, value 754625. -/
theorem cell12_meet : iter 64 834694930 = iter 64 7512254369 := by
  decide +kernel
/-- Cell 13 at j = 176: u = 3235 + 176*16384 = 2886819, B = 1662807826, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 1662807826 = 1 ∧ iter 145 14965270433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1662807826 ↔ P 14965270433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 64, value 18560. -/
theorem cell13_meet : iter 64 1662807826 = iter 64 14965270433 := by
  decide +kernel
/-- Cell 14 at j = 176: u = 11427 + 176*32768 = 5778595, B = 3328470802, arrivals 111/111. -/
theorem cell14_arrivals :
    iter 111 3328470802 = 1 ∧ iter 111 29956237217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3328470802 ↔ P 29956237217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 71, value 211592. -/
theorem cell14_meet : iter 71 3328470802 = iter 71 29956237217 := by
  decide +kernel
/-- Cell 16 at j = 176: u = 27811 + 176*131072 = 23096483, B = 13303574290, arrivals 129/159. -/
theorem cell16_arrivals :
    iter 129 13303574290 = 1 ∧ iter 159 119732168609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13303574290 ↔ P 119732168609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 13303574290 = iter 158 119732168609 := by
  decide +kernel
/-- Cell 17 at j = 176: u = 224419 + 176*262144 = 46361763, B = 26704375570, arrivals 168/130. -/
theorem cell17_arrivals :
    iter 168 26704375570 = 1 ∧ iter 130 240339380129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26704375570 ↔ P 240339380129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 26704375570 = iter 167 240339380129 := by
  decide +kernel
/-- Cell 18 at j = 176: u = 93347 + 176*524288 = 92368035, B = 53203988242, arrivals 161/272. -/
theorem cell18_arrivals :
    iter 161 53203988242 = 1 ∧ iter 272 478835894177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53203988242 ↔ P 478835894177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 53203988242 ≠ iter k 478835894177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 176: u = 409824419 + 176*452984832 = 80135154851, B = 46157849194258, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 46157849194258 = 1 ∧ iter 193 415420642748321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46157849194258 ↔ P 415420642748321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 108, value 918992. -/
theorem cell28_meet : iter 108 46157849194258 = iter 108 415420642748321 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 176: [0, 2, 4, 5, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 202834 ≠ iter k 1825505 ∧
    iter k 815122 ≠ iter k 7336097 ∧
    iter k 3255058 ≠ iter k 29295521 ∧
    iter k 6489874 ≠ iter k 58408865 ∧
    iter k 415919890 ≠ iter k 3743279009 ∧
    iter k 53203988242 ≠ iter k 478835894177 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ176
