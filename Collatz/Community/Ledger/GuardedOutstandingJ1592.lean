set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1592.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1592, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1592 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1592.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1592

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










/-- Cell 0 at j = 1592: u = 0 + 1592*2 = 3184, B = 1834066, arrivals 113/113. -/
theorem cell0_arrivals :
    iter 113 1834066 = 1 ∧ iter 113 16506593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1834066 ↔ P 16506593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 82721. -/
theorem cell0_meet : iter 33 1834066 = iter 33 16506593 := by
  decide +kernel
/-- Cell 1 at j = 1592: u = 1 + 1592*4 = 6369, B = 3668626, arrivals 133/76. -/
theorem cell1_arrivals :
    iter 133 3668626 = 1 ∧ iter 76 33017633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3668626 ↔ P 33017633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3668626 ≠ iter k 33017633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1592: u = 7 + 1592*8 = 12743, B = 7340050, arrivals 134/115. -/
theorem cell2_arrivals :
    iter 134 7340050 = 1 ∧ iter 115 66060449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7340050 ↔ P 66060449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7340050 ≠ iter k 66060449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1592: u = 11 + 1592*16 = 25483, B = 14678290, arrivals 116/173. -/
theorem cell3_arrivals :
    iter 116 14678290 = 1 ∧ iter 173 132104609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14678290 ↔ P 132104609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14678290 ≠ iter k 132104609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1592: u = 19 + 1592*32 = 50963, B = 29354770, arrivals 98/174. -/
theorem cell4_arrivals :
    iter 98 29354770 = 1 ∧ iter 174 264192929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29354770 ↔ P 264192929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 173, value 2. -/
theorem cell4_meet : iter 173 29354770 = iter 173 264192929 := by
  decide +kernel
/-- Cell 5 at j = 1592: u = 3 + 1592*64 = 101891, B = 58689298, arrivals 156/156. -/
theorem cell5_arrivals :
    iter 156 58689298 = 1 ∧ iter 156 528203681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58689298 ↔ P 528203681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 830. -/
theorem cell5_meet : iter 70 58689298 = iter 70 528203681 := by
  decide +kernel
/-- Cell 6 at j = 1592: u = 99 + 1592*128 = 203875, B = 117432082, arrivals 138/138. -/
theorem cell6_arrivals :
    iter 138 117432082 = 1 ∧ iter 138 1056888737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117432082 ↔ P 1056888737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 45, value 942644. -/
theorem cell6_meet : iter 45 117432082 = iter 45 1056888737 := by
  decide +kernel
/-- Cell 7 at j = 1592: u = 35 + 1592*256 = 407587, B = 234770194, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 234770194 = 1 ∧ iter 120 2112931745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234770194 ↔ P 2112931745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23503529. -/
theorem cell7_meet : iter 16 234770194 = iter 16 2112931745 := by
  decide +kernel
/-- Cell 8 at j = 1592: u = 419 + 1592*512 = 815523, B = 469741330, arrivals 197/197. -/
theorem cell8_arrivals :
    iter 197 469741330 = 1 ∧ iter 197 4227671969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469741330 ↔ P 4227671969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 35270381. -/
theorem cell8_meet : iter 18 469741330 = iter 18 4227671969 := by
  decide +kernel
/-- Cell 9 at j = 1592: u = 675 + 1592*1024 = 1630883, B = 939388690, arrivals 141/122. -/
theorem cell9_arrivals :
    iter 141 939388690 = 1 ∧ iter 122 8454498209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939388690 ↔ P 8454498209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 939388690 ≠ iter k 8454498209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1592: u = 163 + 1592*2048 = 3260579, B = 1878093586, arrivals 123/207. -/
theorem cell10_arrivals :
    iter 123 1878093586 = 1 ∧ iter 207 16902842273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878093586 ↔ P 16902842273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 206, value 2. -/
theorem cell10_meet : iter 206 1878093586 = iter 206 16902842273 := by
  decide +kernel
/-- Cell 11 at j = 1592: u = 1187 + 1592*4096 = 6522019, B = 3756683026, arrivals 124/124. -/
theorem cell11_arrivals :
    iter 124 3756683026 = 1 ∧ iter 124 33810147233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3756683026 ↔ P 33810147233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 96, value 1262. -/
theorem cell11_meet : iter 96 3756683026 = iter 96 33810147233 := by
  decide +kernel
/-- Cell 12 at j = 1592: u = 7331 + 1592*8192 = 13048995, B = 7516221202, arrivals 144/144. -/
theorem cell12_arrivals :
    iter 144 7516221202 = 1 ∧ iter 144 67645990817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7516221202 ↔ P 67645990817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 3683. -/
theorem cell12_meet : iter 59 7516221202 = iter 59 67645990817 := by
  decide +kernel
/-- Cell 13 at j = 1592: u = 3235 + 1592*16384 = 26086563, B = 15025860370, arrivals 126/164. -/
theorem cell13_arrivals :
    iter 126 15025860370 = 1 ∧ iter 164 135232743329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15025860370 ↔ P 135232743329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 15025860370 = iter 163 135232743329 := by
  decide +kernel
/-- Cell 14 at j = 1592: u = 11427 + 1592*32768 = 52178083, B = 30054575890, arrivals 108/127. -/
theorem cell14_arrivals :
    iter 108 30054575890 = 1 ∧ iter 127 270491183009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30054575890 ↔ P 270491183009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30054575890 ≠ iter k 270491183009 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1592: u = 27811 + 1592*131072 = 208694435, B = 120207994642, arrivals 167/129. -/
theorem cell16_arrivals :
    iter 167 120207994642 = 1 ∧ iter 129 1081871951777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120207994642 ↔ P 1081871951777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 120207994642 = iter 166 1081871951777 := by
  decide +kernel
/-- Cell 17 at j = 1592: u = 224419 + 1592*262144 = 417557667, B = 240513216274, arrivals 233/160. -/
theorem cell17_arrivals :
    iter 233 240513216274 = 1 ∧ iter 160 2164618946465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240513216274 ↔ P 2164618946465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 240513216274 ≠ iter k 2164618946465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1592: u = 93347 + 1592*524288 = 834759843, B = 480821669650, arrivals 131/161. -/
theorem cell18_arrivals :
    iter 131 480821669650 = 1 ∧ iter 161 4327395026849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480821669650 ↔ P 4327395026849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 160, value 2. -/
theorem cell18_meet : iter 160 480821669650 = iter 160 4327395026849 := by
  decide +kernel
/-- Cell 28 at j = 1592: u = 409824419 + 1592*452984832 = 721561676963, B = 415619525930770, arrivals 239/239. -/
theorem cell28_arrivals :
    iter 239 415619525930770 = 1 ∧ iter 239 3740575733376929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415619525930770 ↔ P 3740575733376929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 162, value 31529. -/
theorem cell28_meet : iter 162 415619525930770 = iter 162 3740575733376929 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1592: [1, 2, 3, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3668626 ≠ iter k 33017633 ∧
    iter k 7340050 ≠ iter k 66060449 ∧
    iter k 14678290 ≠ iter k 132104609 ∧
    iter k 939388690 ≠ iter k 8454498209 ∧
    iter k 30054575890 ≠ iter k 270491183009 ∧
    iter k 240513216274 ≠ iter k 2164618946465 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1592
