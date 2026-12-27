set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 556.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 556, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 556 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 556.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ556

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










/-- Cell 0 at j = 556: u = 0 + 556*2 = 1112, B = 640594, arrivals 113/251. -/
theorem cell0_arrivals :
    iter 113 640594 = 1 ∧ iter 251 5765345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640594 ↔ P 5765345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 250, value 2. -/
theorem cell0_meet : iter 250 640594 = iter 250 5765345 := by
  decide +kernel
/-- Cell 1 at j = 556: u = 1 + 556*4 = 2225, B = 1281682, arrivals 84/68. -/
theorem cell1_arrivals :
    iter 84 1281682 = 1 ∧ iter 68 11535137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1281682 ↔ P 11535137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 83, value 2. -/
theorem cell1_meet : iter 83 1281682 = iter 83 11535137 := by
  decide +kernel
/-- Cell 2 at j = 556: u = 7 + 556*8 = 4455, B = 2566162, arrivals 142/104. -/
theorem cell2_arrivals :
    iter 142 2566162 = 1 ∧ iter 104 23095457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2566162 ↔ P 23095457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 2566162 = iter 141 23095457 := by
  decide +kernel
/-- Cell 3 at j = 556: u = 11 + 556*16 = 8907, B = 5130514, arrivals 143/105. -/
theorem cell3_arrivals :
    iter 143 5130514 = 1 ∧ iter 105 46174625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5130514 ↔ P 46174625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 5130514 = iter 142 46174625 := by
  decide +kernel
/-- Cell 4 at j = 556: u = 19 + 556*32 = 17811, B = 10259218, arrivals 90/125. -/
theorem cell4_arrivals :
    iter 90 10259218 = 1 ∧ iter 125 92332961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10259218 ↔ P 92332961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10259218 ≠ iter k 92332961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 556: u = 3 + 556*64 = 35587, B = 20498194, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 20498194 = 1 ∧ iter 88 184483745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20498194 ↔ P 184483745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 136964. -/
theorem cell5_meet : iter 31 20498194 = iter 31 184483745 := by
  decide +kernel
/-- Cell 6 at j = 556: u = 99 + 556*128 = 71267, B = 41049874, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 41049874 = 1 ∧ iter 92 369448865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41049874 ↔ P 369448865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 3467495. -/
theorem cell6_meet : iter 21 41049874 = iter 21 369448865 := by
  decide +kernel
/-- Cell 7 at j = 556: u = 35 + 556*256 = 142371, B = 82005778, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 82005778 = 1 ∧ iter 101 738052001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82005778 ↔ P 738052001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8209838. -/
theorem cell7_meet : iter 16 82005778 = iter 16 738052001 := by
  decide +kernel
/-- Cell 8 at j = 556: u = 419 + 556*512 = 285091, B = 164212498, arrivals 159/148. -/
theorem cell8_arrivals :
    iter 159 164212498 = 1 ∧ iter 148 1477912481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164212498 ↔ P 1477912481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 164212498 ≠ iter k 1477912481 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 556: u = 675 + 556*1024 = 570019, B = 328331026, arrivals 111/130. -/
theorem cell9_arrivals :
    iter 111 328331026 = 1 ∧ iter 130 2954979233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328331026 ↔ P 2954979233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 328331026 ≠ iter k 2954979233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 556: u = 163 + 556*2048 = 1138851, B = 655978258, arrivals 123/169. -/
theorem cell10_arrivals :
    iter 123 655978258 = 1 ∧ iter 169 5903804321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655978258 ↔ P 5903804321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 168, value 2. -/
theorem cell10_meet : iter 168 655978258 = iter 168 5903804321 := by
  decide +kernel
/-- Cell 11 at j = 556: u = 1187 + 556*4096 = 2278563, B = 1312452370, arrivals 162/162. -/
theorem cell11_arrivals :
    iter 162 1312452370 = 1 ∧ iter 162 11812071329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1312452370 ↔ P 11812071329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 5846303. -/
theorem cell11_meet : iter 30 1312452370 = iter 30 11812071329 := by
  decide +kernel
/-- Cell 12 at j = 556: u = 7331 + 556*8192 = 4562083, B = 2627759890, arrivals 133/133. -/
theorem cell12_arrivals :
    iter 133 2627759890 = 1 ∧ iter 133 23649839009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2627759890 ↔ P 23649839009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 123, value 11. -/
theorem cell12_meet : iter 123 2627759890 = iter 123 23649839009 := by
  decide +kernel
/-- Cell 13 at j = 556: u = 3235 + 556*16384 = 9112739, B = 5248937746, arrivals 164/275. -/
theorem cell13_arrivals :
    iter 164 5248937746 = 1 ∧ iter 275 47240439713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5248937746 ↔ P 47240439713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5248937746 ≠ iter k 47240439713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 556: u = 11427 + 556*32768 = 18230435, B = 10500730642, arrivals 135/192. -/
theorem cell14_arrivals :
    iter 135 10500730642 = 1 ∧ iter 192 94506575777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10500730642 ↔ P 94506575777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10500730642 ≠ iter k 94506575777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 556: u = 27811 + 556*131072 = 72903843, B = 41992613650, arrivals 278/110. -/
theorem cell16_arrivals :
    iter 278 41992613650 = 1 ∧ iter 110 377933522849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41992613650 ↔ P 377933522849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 277, value 2. -/
theorem cell16_meet : iter 277 41992613650 = iter 277 377933522849 := by
  decide +kernel
/-- Cell 17 at j = 556: u = 224419 + 556*262144 = 145976483, B = 84082454290, arrivals 157/152. -/
theorem cell17_arrivals :
    iter 157 84082454290 = 1 ∧ iter 152 756742088609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84082454290 ↔ P 756742088609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 84082454290 ≠ iter k 756742088609 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 556: u = 93347 + 556*524288 = 291597475, B = 167960145682, arrivals 150/139. -/
theorem cell18_arrivals :
    iter 150 167960145682 = 1 ∧ iter 139 1511641311137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167960145682 ↔ P 1511641311137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 167960145682 ≠ iter k 1511641311137 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 556: u = 409824419 + 556*452984832 = 252269391011, B = 145307169222418, arrivals 228/285. -/
theorem cell28_arrivals :
    iter 228 145307169222418 = 1 ∧ iter 285 1307764523001761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145307169222418 ↔ P 1307764523001761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 145307169222418 ≠ iter k 1307764523001761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 556: [4, 8, 9, 13, 14, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10259218 ≠ iter k 92332961 ∧
    iter k 164212498 ≠ iter k 1477912481 ∧
    iter k 328331026 ≠ iter k 2954979233 ∧
    iter k 5248937746 ≠ iter k 47240439713 ∧
    iter k 10500730642 ≠ iter k 94506575777 ∧
    iter k 84082454290 ≠ iter k 756742088609 ∧
    iter k 167960145682 ≠ iter k 1511641311137 ∧
    iter k 145307169222418 ≠ iter k 1307764523001761 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ556
