set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2101.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2101, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2101 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2101.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2101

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










/-- Cell 0 at j = 2101: u = 0 + 2101*2 = 4202, B = 2420434, arrivals 191/126. -/
theorem cell0_arrivals :
    iter 191 2420434 = 1 ∧ iter 126 21783905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2420434 ↔ P 21783905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2420434 ≠ iter k 21783905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2101: u = 1 + 2101*4 = 8405, B = 4841362, arrivals 54/127. -/
theorem cell1_arrivals :
    iter 54 4841362 = 1 ∧ iter 127 43572257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4841362 ↔ P 43572257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4841362 ≠ iter k 43572257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2101: u = 7 + 2101*8 = 16815, B = 9685522, arrivals 201/117. -/
theorem cell2_arrivals :
    iter 201 9685522 = 1 ∧ iter 117 87169697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9685522 ↔ P 87169697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 200, value 2. -/
theorem cell2_meet : iter 200 9685522 = iter 200 87169697 := by
  decide +kernel
/-- Cell 3 at j = 2101: u = 11 + 2101*16 = 33627, B = 19369234, arrivals 118/148. -/
theorem cell3_arrivals :
    iter 118 19369234 = 1 ∧ iter 148 174323105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19369234 ↔ P 174323105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 19369234 = iter 147 174323105 := by
  decide +kernel
/-- Cell 4 at j = 2101: u = 19 + 2101*32 = 67251, B = 38736658, arrivals 57/119. -/
theorem cell4_arrivals :
    iter 57 38736658 = 1 ∧ iter 119 348629921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38736658 ↔ P 348629921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 118, value 2. -/
theorem cell4_meet : iter 118 38736658 = iter 118 348629921 := by
  decide +kernel
/-- Cell 5 at j = 2101: u = 3 + 2101*64 = 134467, B = 77453074, arrivals 158/196. -/
theorem cell5_arrivals :
    iter 158 77453074 = 1 ∧ iter 196 697077665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77453074 ↔ P 697077665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 77453074 = iter 195 697077665 := by
  decide +kernel
/-- Cell 6 at j = 2101: u = 99 + 2101*128 = 269027, B = 154959634, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 154959634 = 1 ∧ iter 151 1394636705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154959634 ↔ P 1394636705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 398945. -/
theorem cell6_meet : iter 72 154959634 = iter 72 1394636705 := by
  decide +kernel
/-- Cell 7 at j = 2101: u = 35 + 2101*256 = 537891, B = 309825298, arrivals 198/95. -/
theorem cell7_arrivals :
    iter 198 309825298 = 1 ∧ iter 95 2788427681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309825298 ↔ P 2788427681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 309825298 ≠ iter k 2788427681 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2101: u = 419 + 2101*512 = 1076131, B = 619851538, arrivals 123/134. -/
theorem cell8_arrivals :
    iter 123 619851538 = 1 ∧ iter 134 5578663841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619851538 ↔ P 5578663841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 619851538 ≠ iter k 5578663841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2101: u = 675 + 2101*1024 = 2152099, B = 1239609106, arrivals 143/154. -/
theorem cell9_arrivals :
    iter 143 1239609106 = 1 ∧ iter 154 11156481953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239609106 ↔ P 11156481953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1239609106 ≠ iter k 11156481953 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2101: u = 163 + 2101*2048 = 4303011, B = 2478534418, arrivals 201/201. -/
theorem cell10_arrivals :
    iter 201 2478534418 = 1 ∧ iter 201 22306809761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2478534418 ↔ P 22306809761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 88625. -/
theorem cell10_meet : iter 75 2478534418 = iter 75 22306809761 := by
  decide +kernel
/-- Cell 11 at j = 2101: u = 1187 + 2101*4096 = 8606883, B = 4957564690, arrivals 145/145. -/
theorem cell11_arrivals :
    iter 145 4957564690 = 1 ∧ iter 145 44618082209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4957564690 ↔ P 44618082209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 5596175. -/
theorem cell11_meet : iter 51 4957564690 = iter 51 44618082209 := by
  decide +kernel
/-- Cell 12 at j = 2101: u = 7331 + 2101*8192 = 17218723, B = 9917984530, arrivals 127/249. -/
theorem cell12_arrivals :
    iter 127 9917984530 = 1 ∧ iter 249 89261860769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9917984530 ↔ P 89261860769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 248, value 2. -/
theorem cell12_meet : iter 248 9917984530 = iter 248 89261860769 := by
  decide +kernel
/-- Cell 13 at j = 2101: u = 3235 + 2101*16384 = 34426019, B = 19829387026, arrivals 166/166. -/
theorem cell13_arrivals :
    iter 166 19829387026 = 1 ∧ iter 166 178464483233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19829387026 ↔ P 178464483233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 6210686. -/
theorem cell13_meet : iter 37 19829387026 = iter 37 178464483233 := by
  decide +kernel
/-- Cell 14 at j = 2101: u = 11427 + 2101*32768 = 68856995, B = 39661629202, arrivals 113/251. -/
theorem cell14_arrivals :
    iter 113 39661629202 = 1 ∧ iter 251 356954662817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39661629202 ↔ P 356954662817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 39661629202 = iter 250 356954662817 := by
  decide +kernel
/-- Cell 16 at j = 2101: u = 27811 + 2101*131072 = 275410083, B = 158636207890, arrivals 142/150. -/
theorem cell16_arrivals :
    iter 142 158636207890 = 1 ∧ iter 150 1427725871009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158636207890 ↔ P 1427725871009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 158636207890 = iter 149 1427725871009 := by
  decide +kernel
/-- Cell 17 at j = 2101: u = 224419 + 2101*262144 = 550988963, B = 317369642770, arrivals 235/235. -/
theorem cell17_arrivals :
    iter 235 317369642770 = 1 ∧ iter 235 2856326784929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317369642770 ↔ P 2856326784929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 109, value 9479. -/
theorem cell17_meet : iter 109 317369642770 = iter 109 2856326784929 := by
  decide +kernel
/-- Cell 18 at j = 2101: u = 93347 + 2101*524288 = 1101622435, B = 634534522642, arrivals 171/171. -/
theorem cell18_arrivals :
    iter 171 634534522642 = 1 ∧ iter 171 5710810703777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634534522642 ↔ P 5710810703777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 165, value 20. -/
theorem cell18_meet : iter 165 634534522642 = iter 165 5710810703777 := by
  decide +kernel
/-- Cell 28 at j = 2101: u = 409824419 + 2101*452984832 = 952130956451, B = 548427430915858, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 548427430915858 = 1 ∧ iter 241 4935846878242721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548427430915858 ↔ P 4935846878242721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 20. -/
theorem cell28_meet : iter 235 548427430915858 = iter 235 4935846878242721 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2101: [0, 1, 7, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2420434 ≠ iter k 21783905 ∧
    iter k 4841362 ≠ iter k 43572257 ∧
    iter k 309825298 ≠ iter k 2788427681 ∧
    iter k 619851538 ≠ iter k 5578663841 ∧
    iter k 1239609106 ≠ iter k 11156481953 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ2101
