set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2806.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2806, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2806 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2806.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2806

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










/-- Cell 0 at j = 2806: u = 0 + 2806*2 = 5612, B = 3232594, arrivals 136/239. -/
theorem cell0_arrivals :
    iter 136 3232594 = 1 ∧ iter 239 29093345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3232594 ↔ P 29093345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3232594 ≠ iter k 29093345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2806: u = 1 + 2806*4 = 11225, B = 6465682, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6465682 = 1 ∧ iter 137 58191137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6465682 ↔ P 58191137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 364106. -/
theorem cell1_meet : iter 20 6465682 = iter 20 58191137 := by
  decide +kernel
/-- Cell 2 at j = 2806: u = 7 + 2806*8 = 22455, B = 12934162, arrivals 73/138. -/
theorem cell2_arrivals :
    iter 73 12934162 = 1 ∧ iter 138 116407457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12934162 ↔ P 116407457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12934162 ≠ iter k 116407457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2806: u = 11 + 2806*16 = 44907, B = 25866514, arrivals 120/166. -/
theorem cell3_arrivals :
    iter 120 25866514 = 1 ∧ iter 166 232798625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25866514 ↔ P 232798625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 25866514 = iter 165 232798625 := by
  decide +kernel
/-- Cell 4 at j = 2806: u = 19 + 2806*32 = 89811, B = 51731218, arrivals 83/205. -/
theorem cell4_arrivals :
    iter 83 51731218 = 1 ∧ iter 205 465580961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51731218 ↔ P 465580961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 51731218 = iter 204 465580961 := by
  decide +kernel
/-- Cell 5 at j = 2806: u = 3 + 2806*64 = 179587, B = 103442194, arrivals 141/136. -/
theorem cell5_arrivals :
    iter 141 103442194 = 1 ∧ iter 136 930979745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103442194 ↔ P 930979745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103442194 ≠ iter k 930979745 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2806: u = 99 + 2806*128 = 359267, B = 206937874, arrivals 161/88. -/
theorem cell6_arrivals :
    iter 161 206937874 = 1 ∧ iter 88 1862440865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206937874 ↔ P 1862440865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 206937874 ≠ iter k 1862440865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2806: u = 35 + 2806*256 = 718371, B = 413781778, arrivals 143/116. -/
theorem cell7_arrivals :
    iter 143 413781778 = 1 ∧ iter 116 3724036001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413781778 ↔ P 3724036001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 413781778 ≠ iter k 3724036001 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2806: u = 419 + 2806*512 = 1437091, B = 827764498, arrivals 125/155. -/
theorem cell8_arrivals :
    iter 125 827764498 = 1 ∧ iter 155 7449880481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827764498 ↔ P 7449880481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 827764498 = iter 154 7449880481 := by
  decide +kernel
/-- Cell 9 at j = 2806: u = 675 + 2806*1024 = 2874019, B = 1655435026, arrivals 202/210. -/
theorem cell9_arrivals :
    iter 202 1655435026 = 1 ∧ iter 210 14898915233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1655435026 ↔ P 14898915233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 1655435026 = iter 209 14898915233 := by
  decide +kernel
/-- Cell 10 at j = 2806: u = 163 + 2806*2048 = 5746851, B = 3310186258, arrivals 127/249. -/
theorem cell10_arrivals :
    iter 127 3310186258 = 1 ∧ iter 249 29791676321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3310186258 ↔ P 29791676321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3310186258 = iter 248 29791676321 := by
  decide +kernel
/-- Cell 11 at j = 2806: u = 1187 + 2806*4096 = 11494563, B = 6620868370, arrivals 142/128. -/
theorem cell11_arrivals :
    iter 142 6620868370 = 1 ∧ iter 128 59587815329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6620868370 ↔ P 59587815329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 6620868370 = iter 141 59587815329 := by
  decide +kernel
/-- Cell 12 at j = 2806: u = 7331 + 2806*8192 = 22994083, B = 13244591890, arrivals 148/129. -/
theorem cell12_arrivals :
    iter 148 13244591890 = 1 ∧ iter 129 119201327009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13244591890 ↔ P 119201327009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13244591890 ≠ iter k 119201327009 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2806: u = 3235 + 2806*16384 = 45976739, B = 26482601746, arrivals 122/144. -/
theorem cell13_arrivals :
    iter 122 26482601746 = 1 ∧ iter 144 238343415713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26482601746 ↔ P 238343415713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 26482601746 = iter 143 238343415713 := by
  decide +kernel
/-- Cell 14 at j = 2806: u = 11427 + 2806*32768 = 91958435, B = 52968058642, arrivals 169/226. -/
theorem cell14_arrivals :
    iter 169 52968058642 = 1 ∧ iter 226 476712527777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52968058642 ↔ P 476712527777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52968058642 ≠ iter k 476712527777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2806: u = 27811 + 2806*131072 = 367815843, B = 211861925650, arrivals 209/152. -/
theorem cell16_arrivals :
    iter 209 211861925650 = 1 ∧ iter 152 1906757330849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211861925650 ↔ P 1906757330849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211861925650 ≠ iter k 1906757330849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2806: u = 224419 + 2806*262144 = 735800483, B = 423821078290, arrivals 134/164. -/
theorem cell17_arrivals :
    iter 134 423821078290 = 1 ∧ iter 164 3814389704609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423821078290 ↔ P 3814389704609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 423821078290 = iter 163 3814389704609 := by
  decide +kernel
/-- Cell 18 at j = 2806: u = 93347 + 2806*524288 = 1471245475, B = 847437393682, arrivals 149/322. -/
theorem cell18_arrivals :
    iter 149 847437393682 = 1 ∧ iter 322 7626936543137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847437393682 ↔ P 7626936543137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 847437393682 ≠ iter k 7626936543137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2806: u = 409824419 + 2806*452984832 = 1271485263011, B = 732375511494418, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 732375511494418 = 1 ∧ iter 254 6591379603449761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732375511494418 ↔ P 6591379603449761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 128, value 598604105. -/
theorem cell28_meet : iter 128 732375511494418 = iter 128 6591379603449761 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2806: [0, 2, 5, 6, 7, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3232594 ≠ iter k 29093345 ∧
    iter k 12934162 ≠ iter k 116407457 ∧
    iter k 103442194 ≠ iter k 930979745 ∧
    iter k 206937874 ≠ iter k 1862440865 ∧
    iter k 413781778 ≠ iter k 3724036001 ∧
    iter k 13244591890 ≠ iter k 119201327009 ∧
    iter k 52968058642 ≠ iter k 476712527777 ∧
    iter k 211861925650 ≠ iter k 1906757330849 ∧
    iter k 847437393682 ≠ iter k 7626936543137 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2806
