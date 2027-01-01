set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 907.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 907, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 907 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 907.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ907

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










/-- Cell 0 at j = 907: u = 0 + 907*2 = 1814, B = 1044946, arrivals 120/212. -/
theorem cell0_arrivals :
    iter 120 1044946 = 1 ∧ iter 212 9404513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044946 ↔ P 9404513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 1044946 = iter 211 9404513 := by
  decide +kernel
/-- Cell 1 at j = 907: u = 1 + 907*4 = 3629, B = 2090386, arrivals 91/105. -/
theorem cell1_arrivals :
    iter 91 2090386 = 1 ∧ iter 105 18813473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2090386 ↔ P 18813473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 2090386 = iter 104 18813473 := by
  decide +kernel
/-- Cell 2 at j = 907: u = 7 + 907*8 = 7263, B = 4183570, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 4183570 = 1 ∧ iter 92 37652129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4183570 ↔ P 37652129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 73, value 200. -/
theorem cell2_meet : iter 73 4183570 = iter 73 37652129 := by
  decide +kernel
/-- Cell 3 at j = 907: u = 11 + 907*16 = 14523, B = 8365330, arrivals 131/150. -/
theorem cell3_arrivals :
    iter 131 8365330 = 1 ∧ iter 150 75287969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8365330 ↔ P 75287969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8365330 ≠ iter k 75287969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 907: u = 19 + 907*32 = 29043, B = 16728850, arrivals 132/178. -/
theorem cell4_arrivals :
    iter 132 16728850 = 1 ∧ iter 178 150559649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16728850 ↔ P 150559649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 177, value 2. -/
theorem cell4_meet : iter 177 16728850 = iter 177 150559649 := by
  decide +kernel
/-- Cell 5 at j = 907: u = 3 + 907*64 = 58051, B = 33437458, arrivals 198/95. -/
theorem cell5_arrivals :
    iter 198 33437458 = 1 ∧ iter 95 300937121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33437458 ↔ P 300937121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33437458 ≠ iter k 300937121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 907: u = 99 + 907*128 = 116195, B = 66928402, arrivals 96/180. -/
theorem cell6_arrivals :
    iter 96 66928402 = 1 ∧ iter 180 602355617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66928402 ↔ P 602355617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 66928402 = iter 179 602355617 := by
  decide +kernel
/-- Cell 7 at j = 907: u = 35 + 907*256 = 232227, B = 133762834, arrivals 146/181. -/
theorem cell7_arrivals :
    iter 146 133762834 = 1 ∧ iter 181 1203865505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133762834 ↔ P 1203865505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 133762834 ≠ iter k 1203865505 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 907: u = 419 + 907*512 = 464803, B = 267726610, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 267726610 = 1 ∧ iter 98 2409539489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267726610 ↔ P 2409539489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 76, value 533. -/
theorem cell8_meet : iter 76 267726610 = iter 76 2409539489 := by
  decide +kernel
/-- Cell 9 at j = 907: u = 675 + 907*1024 = 929443, B = 535359250, arrivals 137/126. -/
theorem cell9_arrivals :
    iter 137 535359250 = 1 ∧ iter 126 4818233249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535359250 ↔ P 4818233249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 535359250 ≠ iter k 4818233249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 907: u = 163 + 907*2048 = 1857699, B = 1070034706, arrivals 222/149. -/
theorem cell10_arrivals :
    iter 222 1070034706 = 1 ∧ iter 149 9630312353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1070034706 ↔ P 9630312353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1070034706 ≠ iter k 9630312353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 907: u = 1187 + 907*4096 = 3716259, B = 2140565266, arrivals 128/147. -/
theorem cell11_arrivals :
    iter 128 2140565266 = 1 ∧ iter 147 19265087393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2140565266 ↔ P 19265087393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2140565266 ≠ iter k 19265087393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 907: u = 7331 + 907*8192 = 7437475, B = 4283985682, arrivals 205/205. -/
theorem cell12_arrivals :
    iter 205 4283985682 = 1 ∧ iter 205 38555871137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4283985682 ↔ P 38555871137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 24151871. -/
theorem cell12_meet : iter 36 4283985682 = iter 36 38555871137 := by
  decide +kernel
/-- Cell 13 at j = 907: u = 3235 + 907*16384 = 14863523, B = 8561389330, arrivals 103/160. -/
theorem cell13_arrivals :
    iter 103 8561389330 = 1 ∧ iter 160 77052503969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8561389330 ↔ P 77052503969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8561389330 ≠ iter k 77052503969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 907: u = 11427 + 907*32768 = 29732003, B = 17125633810, arrivals 142/188. -/
theorem cell14_arrivals :
    iter 142 17125633810 = 1 ∧ iter 188 154130704289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17125633810 ↔ P 154130704289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 17125633810 = iter 187 154130704289 := by
  decide +kernel
/-- Cell 16 at j = 907: u = 27811 + 907*131072 = 118910115, B = 68492226322, arrivals 144/106. -/
theorem cell16_arrivals :
    iter 144 68492226322 = 1 ∧ iter 106 616430036897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68492226322 ↔ P 616430036897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 143, value 2. -/
theorem cell16_meet : iter 143 68492226322 = iter 143 616430036897 := by
  decide +kernel
/-- Cell 17 at j = 907: u = 224419 + 907*262144 = 237989027, B = 137081679634, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 137081679634 = 1 ∧ iter 191 1233735116705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137081679634 ↔ P 1233735116705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 137, value 53180. -/
theorem cell17_meet : iter 137 137081679634 = iter 137 1233735116705 := by
  decide +kernel
/-- Cell 18 at j = 907: u = 93347 + 907*524288 = 475622563, B = 273958596370, arrivals 157/219. -/
theorem cell18_arrivals :
    iter 157 273958596370 = 1 ∧ iter 219 2465627367329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273958596370 ↔ P 2465627367329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 273958596370 = iter 218 2465627367329 := by
  decide +kernel
/-- Cell 28 at j = 907: u = 409824419 + 907*452984832 = 411267067043, B = 236889830616850, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 236889830616850 = 1 ∧ iter 197 2132008475551649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236889830616850 ↔ P 2132008475551649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 670022651. -/
theorem cell28_meet : iter 85 236889830616850 = iter 85 2132008475551649 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 907: [3, 5, 7, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8365330 ≠ iter k 75287969 ∧
    iter k 33437458 ≠ iter k 300937121 ∧
    iter k 133762834 ≠ iter k 1203865505 ∧
    iter k 535359250 ≠ iter k 4818233249 ∧
    iter k 1070034706 ≠ iter k 9630312353 ∧
    iter k 2140565266 ≠ iter k 19265087393 ∧
    iter k 8561389330 ≠ iter k 77052503969 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ907
