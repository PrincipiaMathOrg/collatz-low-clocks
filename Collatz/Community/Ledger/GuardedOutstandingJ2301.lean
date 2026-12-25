set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2301.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2301, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2301 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2301.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2301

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










/-- Cell 0 at j = 2301: u = 0 + 2301*2 = 4602, B = 2650834, arrivals 104/123. -/
theorem cell0_arrivals :
    iter 104 2650834 = 1 ∧ iter 123 23857505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2650834 ↔ P 23857505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2650834 ≠ iter k 23857505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2301: u = 1 + 2301*4 = 9205, B = 5302162, arrivals 124/113. -/
theorem cell1_arrivals :
    iter 124 5302162 = 1 ∧ iter 113 47719457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5302162 ↔ P 47719457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5302162 ≠ iter k 47719457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2301: u = 7 + 2301*8 = 18415, B = 10607122, arrivals 87/236. -/
theorem cell2_arrivals :
    iter 87 10607122 = 1 ∧ iter 236 95464097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10607122 ↔ P 95464097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10607122 ≠ iter k 95464097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2301: u = 11 + 2301*16 = 36827, B = 21212434, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 21212434 = 1 ∧ iter 115 190911905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21212434 ↔ P 190911905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 1791821. -/
theorem cell3_meet : iter 21 21212434 = iter 21 190911905 := by
  decide +kernel
/-- Cell 4 at j = 2301: u = 19 + 2301*32 = 73651, B = 42423058, arrivals 54/154. -/
theorem cell4_arrivals :
    iter 54 42423058 = 1 ∧ iter 154 381807521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42423058 ↔ P 381807521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 42423058 = iter 153 381807521 := by
  decide +kernel
/-- Cell 5 at j = 2301: u = 3 + 2301*64 = 147267, B = 84825874, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 84825874 = 1 ∧ iter 166 763432865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84825874 ↔ P 763432865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 1292663. -/
theorem cell5_meet : iter 52 84825874 = iter 52 763432865 := by
  decide +kernel
/-- Cell 6 at j = 2301: u = 99 + 2301*128 = 294627, B = 169705234, arrivals 118/91. -/
theorem cell6_arrivals :
    iter 118 169705234 = 1 ∧ iter 91 1527347105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169705234 ↔ P 1527347105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 169705234 ≠ iter k 1527347105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2301: u = 35 + 2301*256 = 589091, B = 339316498, arrivals 95/95. -/
theorem cell7_arrivals :
    iter 95 339316498 = 1 ∧ iter 95 3053848481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339316498 ↔ P 3053848481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 121196. -/
theorem cell7_meet : iter 59 339316498 = iter 59 3053848481 := by
  decide +kernel
/-- Cell 8 at j = 2301: u = 419 + 2301*512 = 1178531, B = 678833938, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 678833938 = 1 ∧ iter 93 6109505441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678833938 ↔ P 6109505441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 10751492. -/
theorem cell8_meet : iter 25 678833938 = iter 25 6109505441 := by
  decide +kernel
/-- Cell 9 at j = 2301: u = 675 + 2301*1024 = 2356899, B = 1357573906, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1357573906 = 1 ∧ iter 121 12218165153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1357573906 ↔ P 12218165153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 86, value 641. -/
theorem cell9_meet : iter 86 1357573906 = iter 86 12218165153 := by
  decide +kernel
/-- Cell 10 at j = 2301: u = 163 + 2301*2048 = 4712611, B = 2714464018, arrivals 95/133. -/
theorem cell10_arrivals :
    iter 95 2714464018 = 1 ∧ iter 133 24430176161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2714464018 ↔ P 24430176161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 2714464018 = iter 132 24430176161 := by
  decide +kernel
/-- Cell 11 at j = 2301: u = 1187 + 2301*4096 = 9426083, B = 5429423890, arrivals 264/264. -/
theorem cell11_arrivals :
    iter 264 5429423890 = 1 ∧ iter 264 48864815009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5429423890 ↔ P 48864815009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 12913391. -/
theorem cell11_meet : iter 42 5429423890 = iter 42 48864815009 := by
  decide +kernel
/-- Cell 12 at j = 2301: u = 7331 + 2301*8192 = 18857123, B = 10861702930, arrivals 124/246. -/
theorem cell12_arrivals :
    iter 124 10861702930 = 1 ∧ iter 246 97755326369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10861702930 ↔ P 97755326369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 245, value 2. -/
theorem cell12_meet : iter 245 10861702930 = iter 245 97755326369 := by
  decide +kernel
/-- Cell 13 at j = 2301: u = 3235 + 2301*16384 = 37702819, B = 21716823826, arrivals 101/174. -/
theorem cell13_arrivals :
    iter 101 21716823826 = 1 ∧ iter 174 195451414433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21716823826 ↔ P 195451414433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21716823826 ≠ iter k 195451414433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2301: u = 11427 + 2301*32768 = 75410595, B = 43436502802, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 43436502802 = 1 ∧ iter 129 390928525217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43436502802 ↔ P 390928525217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 466472. -/
theorem cell14_meet : iter 91 43436502802 = iter 91 390928525217 := by
  decide +kernel
/-- Cell 16 at j = 2301: u = 27811 + 2301*131072 = 301624483, B = 173735702290, arrivals 131/131. -/
theorem cell16_arrivals :
    iter 131 173735702290 = 1 ∧ iter 131 1563621320609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173735702290 ↔ P 1563621320609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 79, value 129422. -/
theorem cell16_meet : iter 79 173735702290 = iter 79 1563621320609 := by
  decide +kernel
/-- Cell 17 at j = 2301: u = 224419 + 2301*262144 = 603417763, B = 347568631570, arrivals 121/205. -/
theorem cell17_arrivals :
    iter 121 347568631570 = 1 ∧ iter 205 3128117684129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347568631570 ↔ P 3128117684129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 347568631570 = iter 204 3128117684129 := by
  decide +kernel
/-- Cell 18 at j = 2301: u = 93347 + 2301*524288 = 1206480035, B = 694932500242, arrivals 168/347. -/
theorem cell18_arrivals :
    iter 168 694932500242 = 1 ∧ iter 347 6254392502177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694932500242 ↔ P 6254392502177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 694932500242 ≠ iter k 6254392502177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2301: u = 409824419 + 2301*452984832 = 1042727922851, B = 600611283562258, arrivals 138/138. -/
theorem cell28_arrivals :
    iter 138 600611283562258 = 1 ∧ iter 138 5405501552060321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600611283562258 ↔ P 5405501552060321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 93, value 245774. -/
theorem cell28_meet : iter 93 600611283562258 = iter 93 5405501552060321 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2301: [0, 1, 2, 6, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2650834 ≠ iter k 23857505 ∧
    iter k 5302162 ≠ iter k 47719457 ∧
    iter k 10607122 ≠ iter k 95464097 ∧
    iter k 169705234 ≠ iter k 1527347105 ∧
    iter k 21716823826 ≠ iter k 195451414433 ∧
    iter k 694932500242 ≠ iter k 6254392502177 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2301
