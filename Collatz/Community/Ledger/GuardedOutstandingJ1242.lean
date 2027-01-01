set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1242.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1242, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1242 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1242.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1242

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










/-- Cell 0 at j = 1242: u = 0 + 1242*2 = 2484, B = 1430866, arrivals 195/84. -/
theorem cell0_arrivals :
    iter 195 1430866 = 1 ∧ iter 84 12877793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1430866 ↔ P 12877793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1430866 ≠ iter k 12877793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1242: u = 1 + 1242*4 = 4969, B = 2862226, arrivals 85/104. -/
theorem cell1_arrivals :
    iter 85 2862226 = 1 ∧ iter 104 25760033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2862226 ↔ P 25760033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2862226 ≠ iter k 25760033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1242: u = 7 + 1242*8 = 9943, B = 5727250, arrivals 56/70. -/
theorem cell2_arrivals :
    iter 56 5727250 = 1 ∧ iter 70 51545249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5727250 ↔ P 51545249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 69, value 2. -/
theorem cell2_meet : iter 69 5727250 = iter 69 51545249 := by
  decide +kernel
/-- Cell 3 at j = 1242: u = 11 + 1242*16 = 19883, B = 11452690, arrivals 106/87. -/
theorem cell3_arrivals :
    iter 106 11452690 = 1 ∧ iter 87 103074209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11452690 ↔ P 103074209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11452690 ≠ iter k 103074209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1242: u = 19 + 1242*32 = 39763, B = 22903570, arrivals 169/161. -/
theorem cell4_arrivals :
    iter 169 22903570 = 1 ∧ iter 161 206132129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22903570 ↔ P 206132129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 22903570 = iter 168 206132129 := by
  decide +kernel
/-- Cell 5 at j = 1242: u = 3 + 1242*64 = 79491, B = 45786898, arrivals 108/200. -/
theorem cell5_arrivals :
    iter 108 45786898 = 1 ∧ iter 200 412082081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45786898 ↔ P 412082081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 45786898 = iter 199 412082081 := by
  decide +kernel
/-- Cell 6 at j = 1242: u = 99 + 1242*128 = 159075, B = 91627282, arrivals 144/163. -/
theorem cell6_arrivals :
    iter 144 91627282 = 1 ∧ iter 163 824645537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91627282 ↔ P 824645537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 91627282 ≠ iter k 824645537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1242: u = 35 + 1242*256 = 317987, B = 183160594, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 183160594 = 1 ∧ iter 91 1648445345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183160594 ↔ P 1648445345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 2175698. -/
theorem cell7_meet : iter 27 183160594 = iter 27 1648445345 := by
  decide +kernel
/-- Cell 8 at j = 1242: u = 419 + 1242*512 = 636323, B = 366522130, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 366522130 = 1 ∧ iter 149 3298699169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366522130 ↔ P 3298699169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 48, value 3309887. -/
theorem cell8_meet : iter 48 366522130 = iter 48 3298699169 := by
  decide +kernel
/-- Cell 9 at j = 1242: u = 675 + 1242*1024 = 1272483, B = 732950290, arrivals 147/82. -/
theorem cell9_arrivals :
    iter 147 732950290 = 1 ∧ iter 82 6596552609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732950290 ↔ P 6596552609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 732950290 ≠ iter k 6596552609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1242: u = 163 + 1242*2048 = 2543779, B = 1465216786, arrivals 94/205. -/
theorem cell10_arrivals :
    iter 94 1465216786 = 1 ∧ iter 205 13186951073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1465216786 ↔ P 13186951073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1465216786 ≠ iter k 13186951073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1242: u = 1187 + 1242*4096 = 5088419, B = 2930929426, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 2930929426 = 1 ∧ iter 114 26378364833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2930929426 ↔ P 26378364833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 4664. -/
theorem cell11_meet : iter 89 2930929426 = iter 89 26378364833 := by
  decide +kernel
/-- Cell 12 at j = 1242: u = 7331 + 1242*8192 = 10181795, B = 5864714002, arrivals 115/80. -/
theorem cell12_arrivals :
    iter 115 5864714002 = 1 ∧ iter 80 52782426017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5864714002 ↔ P 52782426017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5864714002 ≠ iter k 52782426017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1242: u = 3235 + 1242*16384 = 20352163, B = 11722845970, arrivals 97/162. -/
theorem cell13_arrivals :
    iter 97 11722845970 = 1 ∧ iter 162 105505613729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11722845970 ↔ P 105505613729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11722845970 ≠ iter k 105505613729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1242: u = 11427 + 1242*32768 = 40709283, B = 23448547090, arrivals 106/106. -/
theorem cell14_arrivals :
    iter 106 23448547090 = 1 ∧ iter 106 211036923809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23448547090 ↔ P 211036923809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 9295040. -/
theorem cell14_meet : iter 43 23448547090 = iter 43 211036923809 := by
  decide +kernel
/-- Cell 16 at j = 1242: u = 27811 + 1242*131072 = 162819235, B = 93783879442, arrivals 173/184. -/
theorem cell16_arrivals :
    iter 173 93783879442 = 1 ∧ iter 184 844054914977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93783879442 ↔ P 844054914977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 93783879442 ≠ iter k 844054914977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1242: u = 224419 + 1242*262144 = 325807267, B = 187664985874, arrivals 109/120. -/
theorem cell17_arrivals :
    iter 109 187664985874 = 1 ∧ iter 120 1688984872865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187664985874 ↔ P 1688984872865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 187664985874 ≠ iter k 1688984872865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1242: u = 93347 + 1242*524288 = 651259043, B = 375125208850, arrivals 297/297. -/
theorem cell18_arrivals :
    iter 297 375125208850 = 1 ∧ iter 297 3376126879649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375125208850 ↔ P 3376126879649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 51, value 47049671. -/
theorem cell18_meet : iter 51 375125208850 = iter 51 3376126879649 := by
  decide +kernel
/-- Cell 28 at j = 1242: u = 409824419 + 1242*452984832 = 563016985763, B = 324297783799570, arrivals 199/237. -/
theorem cell28_arrivals :
    iter 199 324297783799570 = 1 ∧ iter 237 2918680054196129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324297783799570 ↔ P 2918680054196129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 324297783799570 = iter 236 2918680054196129 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1242: [0, 1, 3, 6, 9, 10, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1430866 ≠ iter k 12877793 ∧
    iter k 2862226 ≠ iter k 25760033 ∧
    iter k 11452690 ≠ iter k 103074209 ∧
    iter k 91627282 ≠ iter k 824645537 ∧
    iter k 732950290 ≠ iter k 6596552609 ∧
    iter k 1465216786 ≠ iter k 13186951073 ∧
    iter k 5864714002 ≠ iter k 52782426017 ∧
    iter k 11722845970 ≠ iter k 105505613729 ∧
    iter k 93783879442 ≠ iter k 844054914977 ∧
    iter k 187664985874 ≠ iter k 1688984872865 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1242
