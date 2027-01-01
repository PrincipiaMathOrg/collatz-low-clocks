set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1375.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1375, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1375 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1375.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1375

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










/-- Cell 0 at j = 1375: u = 0 + 1375*2 = 2750, B = 1584082, arrivals 70/70. -/
theorem cell0_arrivals :
    iter 70 1584082 = 1 ∧ iter 70 14256737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1584082 ↔ P 14256737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 236. -/
theorem cell0_meet : iter 46 1584082 = iter 46 14256737 := by
  decide +kernel
/-- Cell 1 at j = 1375: u = 1 + 1375*4 = 5501, B = 3168658, arrivals 71/101. -/
theorem cell1_arrivals :
    iter 71 3168658 = 1 ∧ iter 101 28517921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3168658 ↔ P 28517921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 3168658 = iter 100 28517921 := by
  decide +kernel
/-- Cell 2 at j = 1375: u = 7 + 1375*8 = 11007, B = 6340114, arrivals 156/167. -/
theorem cell2_arrivals :
    iter 156 6340114 = 1 ∧ iter 167 57061025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6340114 ↔ P 57061025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6340114 ≠ iter k 57061025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1375: u = 11 + 1375*16 = 22011, B = 12678418, arrivals 111/119. -/
theorem cell3_arrivals :
    iter 111 12678418 = 1 ∧ iter 119 114105761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12678418 ↔ P 114105761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 12678418 = iter 118 114105761 := by
  decide +kernel
/-- Cell 4 at j = 1375: u = 19 + 1375*32 = 44019, B = 25355026, arrivals 58/88. -/
theorem cell4_arrivals :
    iter 58 25355026 = 1 ∧ iter 88 228195233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25355026 ↔ P 228195233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 25355026 = iter 87 228195233 := by
  decide +kernel
/-- Cell 5 at j = 1375: u = 3 + 1375*64 = 88003, B = 50689810, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 50689810 = 1 ∧ iter 89 456208289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50689810 ↔ P 456208289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 2032175. -/
theorem cell5_meet : iter 30 50689810 = iter 30 456208289 := by
  decide +kernel
/-- Cell 6 at j = 1375: u = 99 + 1375*128 = 176099, B = 101433106, arrivals 122/106. -/
theorem cell6_arrivals :
    iter 122 101433106 = 1 ∧ iter 106 912897953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101433106 ↔ P 912897953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 121, value 2. -/
theorem cell6_meet : iter 121 101433106 = iter 121 912897953 := by
  decide +kernel
/-- Cell 7 at j = 1375: u = 35 + 1375*256 = 352035, B = 202772242, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 202772242 = 1 ∧ iter 107 1824950177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202772242 ↔ P 1824950177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 45675272. -/
theorem cell7_meet : iter 18 202772242 = iter 18 1824950177 := by
  decide +kernel
/-- Cell 8 at j = 1375: u = 419 + 1375*512 = 704419, B = 405745426, arrivals 124/116. -/
theorem cell8_arrivals :
    iter 124 405745426 = 1 ∧ iter 116 3651708833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405745426 ↔ P 3651708833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 123, value 2. -/
theorem cell8_meet : iter 123 405745426 = iter 123 3651708833 := by
  decide +kernel
/-- Cell 9 at j = 1375: u = 675 + 1375*1024 = 1408675, B = 811396882, arrivals 93/190. -/
theorem cell9_arrivals :
    iter 93 811396882 = 1 ∧ iter 190 7302571937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811396882 ↔ P 7302571937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 811396882 ≠ iter k 7302571937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1375: u = 163 + 1375*2048 = 2816163, B = 1622109970, arrivals 94/129. -/
theorem cell10_arrivals :
    iter 94 1622109970 = 1 ∧ iter 129 14598989729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1622109970 ↔ P 14598989729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1622109970 ≠ iter k 14598989729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1375: u = 1187 + 1375*4096 = 5633187, B = 3244715794, arrivals 95/130. -/
theorem cell11_arrivals :
    iter 95 3244715794 = 1 ∧ iter 130 29202442145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3244715794 ↔ P 29202442145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3244715794 ≠ iter k 29202442145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1375: u = 7331 + 1375*8192 = 11271331, B = 6492286738, arrivals 120/166. -/
theorem cell12_arrivals :
    iter 120 6492286738 = 1 ∧ iter 166 58430580641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6492286738 ↔ P 58430580641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 6492286738 = iter 165 58430580641 := by
  decide +kernel
/-- Cell 13 at j = 1375: u = 3235 + 1375*16384 = 22531235, B = 12977991442, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 12977991442 = 1 ∧ iter 159 116801922977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12977991442 ↔ P 116801922977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 18291539. -/
theorem cell13_meet : iter 38 12977991442 = iter 38 116801922977 := by
  decide +kernel
/-- Cell 14 at j = 1375: u = 11427 + 1375*32768 = 45067427, B = 25958838034, arrivals 195/195. -/
theorem cell14_arrivals :
    iter 195 25958838034 = 1 ∧ iter 195 233629542305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25958838034 ↔ P 233629542305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 111638. -/
theorem cell14_meet : iter 105 25958838034 = iter 105 233629542305 := by
  decide +kernel
/-- Cell 16 at j = 1375: u = 27811 + 1375*131072 = 180251811, B = 103825043218, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 103825043218 = 1 ∧ iter 162 934425388961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103825043218 ↔ P 934425388961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 3872. -/
theorem cell16_meet : iter 96 103825043218 = iter 96 934425388961 := by
  decide +kernel
/-- Cell 17 at j = 1375: u = 224419 + 1375*262144 = 360672419, B = 207747313426, arrivals 274/274. -/
theorem cell17_arrivals :
    iter 274 207747313426 = 1 ∧ iter 274 1869725820833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207747313426 ↔ P 1869725820833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 3912887. -/
theorem cell17_meet : iter 68 207747313426 = iter 68 1869725820833 := by
  decide +kernel
/-- Cell 18 at j = 1375: u = 93347 + 1375*524288 = 720989347, B = 415289863954, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 415289863954 = 1 ∧ iter 134 3737608775585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415289863954 ↔ P 3737608775585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 1649936. -/
theorem cell18_meet : iter 75 415289863954 = iter 75 3737608775585 := by
  decide +kernel
/-- Cell 28 at j = 1375: u = 409824419 + 1375*452984832 = 623263968419, B = 359000045809426, arrivals 226/215. -/
theorem cell28_arrivals :
    iter 226 359000045809426 = 1 ∧ iter 215 3231000412284833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359000045809426 ↔ P 3231000412284833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 359000045809426 ≠ iter k 3231000412284833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1375: [2, 9, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6340114 ≠ iter k 57061025 ∧
    iter k 811396882 ≠ iter k 7302571937 ∧
    iter k 1622109970 ≠ iter k 14598989729 ∧
    iter k 3244715794 ≠ iter k 29202442145 ∧
    iter k 359000045809426 ≠ iter k 3231000412284833 :=
  ⟨cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1375
