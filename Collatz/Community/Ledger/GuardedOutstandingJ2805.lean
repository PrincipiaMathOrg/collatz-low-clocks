set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2805.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2805, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2805 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2805.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2805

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










/-- Cell 0 at j = 2805: u = 0 + 2805*2 = 5610, B = 3231442, arrivals 79/131. -/
theorem cell0_arrivals :
    iter 79 3231442 = 1 ∧ iter 131 29082977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3231442 ↔ P 29082977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 3231442 = iter 130 29082977 := by
  decide +kernel
/-- Cell 1 at j = 2805: u = 1 + 2805*4 = 11221, B = 6463378, arrivals 80/99. -/
theorem cell1_arrivals :
    iter 80 6463378 = 1 ∧ iter 99 58170401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6463378 ↔ P 58170401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6463378 ≠ iter k 58170401 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2805: u = 7 + 2805*8 = 22447, B = 12929554, arrivals 214/119. -/
theorem cell2_arrivals :
    iter 214 12929554 = 1 ∧ iter 119 116365985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12929554 ↔ P 116365985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12929554 ≠ iter k 116365985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2805: u = 11 + 2805*16 = 44891, B = 25857298, arrivals 82/158. -/
theorem cell3_arrivals :
    iter 82 25857298 = 1 ∧ iter 158 232715681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25857298 ↔ P 232715681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 157, value 2. -/
theorem cell3_meet : iter 157 25857298 = iter 157 232715681 := by
  decide +kernel
/-- Cell 4 at j = 2805: u = 19 + 2805*32 = 89779, B = 51712786, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 51712786 = 1 ∧ iter 86 465415073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51712786 ↔ P 465415073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 983954. -/
theorem cell4_meet : iter 39 51712786 = iter 39 465415073 := by
  decide +kernel
/-- Cell 5 at j = 2805: u = 3 + 2805*64 = 179523, B = 103405330, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 103405330 = 1 ∧ iter 136 930647969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103405330 ↔ P 930647969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 19653023. -/
theorem cell5_meet : iter 23 103405330 = iter 23 930647969 := by
  decide +kernel
/-- Cell 6 at j = 2805: u = 99 + 2805*128 = 359139, B = 206864146, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 206864146 = 1 ∧ iter 153 1861777313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206864146 ↔ P 1861777313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 3152405. -/
theorem cell6_meet : iter 52 206864146 = iter 52 1861777313 := by
  decide +kernel
/-- Cell 7 at j = 2805: u = 35 + 2805*256 = 718115, B = 413634322, arrivals 116/86. -/
theorem cell7_arrivals :
    iter 116 413634322 = 1 ∧ iter 86 3722708897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413634322 ↔ P 3722708897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 413634322 = iter 115 3722708897 := by
  decide +kernel
/-- Cell 8 at j = 2805: u = 419 + 2805*512 = 1436579, B = 827469586, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 827469586 = 1 ∧ iter 125 7447226273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827469586 ↔ P 7447226273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 52422437. -/
theorem cell8_meet : iter 23 827469586 = iter 23 7447226273 := by
  decide +kernel
/-- Cell 9 at j = 2805: u = 675 + 2805*1024 = 2872995, B = 1654845202, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1654845202 = 1 ∧ iter 137 14893606817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1654845202 ↔ P 14893606817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 13994309. -/
theorem cell9_meet : iter 37 1654845202 = iter 37 14893606817 := by
  decide +kernel
/-- Cell 10 at j = 2805: u = 163 + 2805*2048 = 5744803, B = 3309006610, arrivals 211/119. -/
theorem cell10_arrivals :
    iter 211 3309006610 = 1 ∧ iter 119 29781059489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3309006610 ↔ P 29781059489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3309006610 = iter 210 29781059489 := by
  decide +kernel
/-- Cell 11 at j = 2805: u = 1187 + 2805*4096 = 11490467, B = 6618509074, arrivals 82/109. -/
theorem cell11_arrivals :
    iter 82 6618509074 = 1 ∧ iter 109 59566581665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6618509074 ↔ P 59566581665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6618509074 ≠ iter k 59566581665 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2805: u = 7331 + 2805*8192 = 22985891, B = 13239873298, arrivals 159/270. -/
theorem cell12_arrivals :
    iter 159 13239873298 = 1 ∧ iter 270 119158859681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13239873298 ↔ P 119158859681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13239873298 ≠ iter k 119158859681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2805: u = 3235 + 2805*16384 = 45960355, B = 26473164562, arrivals 111/111. -/
theorem cell13_arrivals :
    iter 111 26473164562 = 1 ∧ iter 111 238258481057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26473164562 ↔ P 238258481057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 30, value 39308123. -/
theorem cell13_meet : iter 30 26473164562 = iter 30 238258481057 := by
  decide +kernel
/-- Cell 14 at j = 2805: u = 11427 + 2805*32768 = 91925667, B = 52949184274, arrivals 253/150. -/
theorem cell14_arrivals :
    iter 253 52949184274 = 1 ∧ iter 150 476542658465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52949184274 ↔ P 476542658465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52949184274 ≠ iter k 476542658465 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2805: u = 27811 + 2805*131072 = 367684771, B = 211786428178, arrivals 98/125. -/
theorem cell16_arrivals :
    iter 98 211786428178 = 1 ∧ iter 125 1906077853601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211786428178 ↔ P 1906077853601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 211786428178 ≠ iter k 1906077853601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2805: u = 224419 + 2805*262144 = 735538339, B = 423670083346, arrivals 218/164. -/
theorem cell17_arrivals :
    iter 218 423670083346 = 1 ∧ iter 164 3813030750113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423670083346 ↔ P 3813030750113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 423670083346 = iter 217 3813030750113 := by
  decide +kernel
/-- Cell 18 at j = 2805: u = 93347 + 2805*524288 = 1470721187, B = 847135403794, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 847135403794 = 1 ∧ iter 173 7624218634145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847135403794 ↔ P 7624218634145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 6065003. -/
theorem cell18_meet : iter 90 847135403794 = iter 90 7624218634145 := by
  decide +kernel
/-- Cell 28 at j = 2805: u = 409824419 + 2805*452984832 = 1271032278179, B = 732114592231186, arrivals 270/281. -/
theorem cell28_arrivals :
    iter 270 732114592231186 = 1 ∧ iter 281 6589031330080673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732114592231186 ↔ P 6589031330080673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 732114592231186 ≠ iter k 6589031330080673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2805: [1, 2, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6463378 ≠ iter k 58170401 ∧
    iter k 12929554 ≠ iter k 116365985 ∧
    iter k 6618509074 ≠ iter k 59566581665 ∧
    iter k 13239873298 ≠ iter k 119158859681 ∧
    iter k 52949184274 ≠ iter k 476542658465 ∧
    iter k 211786428178 ≠ iter k 1906077853601 ∧
    iter k 732114592231186 ≠ iter k 6589031330080673 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2805
