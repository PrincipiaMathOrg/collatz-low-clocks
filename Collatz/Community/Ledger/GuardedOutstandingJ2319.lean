set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2319.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2319, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2319 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2319.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2319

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










/-- Cell 0 at j = 2319: u = 0 + 2319*2 = 4638, B = 2671570, arrivals 66/80. -/
theorem cell0_arrivals :
    iter 66 2671570 = 1 ∧ iter 80 24044129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2671570 ↔ P 24044129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 79, value 2. -/
theorem cell0_meet : iter 79 2671570 = iter 79 24044129 := by
  decide +kernel
/-- Cell 1 at j = 2319: u = 1 + 2319*4 = 9277, B = 5343634, arrivals 113/97. -/
theorem cell1_arrivals :
    iter 113 5343634 = 1 ∧ iter 97 48092705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5343634 ↔ P 48092705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5343634 = iter 112 48092705 := by
  decide +kernel
/-- Cell 2 at j = 2319: u = 7 + 2319*8 = 18559, B = 10690066, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 10690066 = 1 ∧ iter 114 96210593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10690066 ↔ P 96210593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 53, value 27155. -/
theorem cell2_meet : iter 53 10690066 = iter 53 96210593 := by
  decide +kernel
/-- Cell 3 at j = 2319: u = 11 + 2319*16 = 37115, B = 21378322, arrivals 172/115. -/
theorem cell3_arrivals :
    iter 172 21378322 = 1 ∧ iter 115 192404897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21378322 ↔ P 192404897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21378322 ≠ iter k 192404897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2319: u = 19 + 2319*32 = 74227, B = 42754834, arrivals 192/84. -/
theorem cell4_arrivals :
    iter 192 42754834 = 1 ∧ iter 84 384793505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42754834 ↔ P 384793505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 42754834 = iter 191 384793505 := by
  decide +kernel
/-- Cell 5 at j = 2319: u = 3 + 2319*64 = 148419, B = 85489426, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 85489426 = 1 ∧ iter 101 769404833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85489426 ↔ P 769404833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 32168. -/
theorem cell5_meet : iter 51 85489426 = iter 51 769404833 := by
  decide +kernel
/-- Cell 6 at j = 2319: u = 99 + 2319*128 = 296931, B = 171032338, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 171032338 = 1 ∧ iter 86 1539291041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171032338 ↔ P 1539291041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 6788. -/
theorem cell6_meet : iter 59 171032338 = iter 59 1539291041 := by
  decide +kernel
/-- Cell 7 at j = 2319: u = 35 + 2319*256 = 593699, B = 341970706, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 341970706 = 1 ∧ iter 87 3077736353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341970706 ↔ P 3077736353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 77030291. -/
theorem cell7_meet : iter 18 341970706 = iter 18 3077736353 := by
  decide +kernel
/-- Cell 8 at j = 2319: u = 419 + 2319*512 = 1187747, B = 684142354, arrivals 196/177. -/
theorem cell8_arrivals :
    iter 196 684142354 = 1 ∧ iter 177 6157281185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684142354 ↔ P 6157281185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 684142354 ≠ iter k 6157281185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2319: u = 675 + 2319*1024 = 2375331, B = 1368190738, arrivals 186/189. -/
theorem cell9_arrivals :
    iter 186 1368190738 = 1 ∧ iter 189 12313716641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1368190738 ↔ P 12313716641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1368190738 ≠ iter k 12313716641 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2319: u = 163 + 2319*2048 = 4749475, B = 2735697682, arrivals 179/198. -/
theorem cell10_arrivals :
    iter 179 2735697682 = 1 ∧ iter 198 24621279137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2735697682 ↔ P 24621279137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2735697682 ≠ iter k 24621279137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2319: u = 1187 + 2319*4096 = 9499811, B = 5471891218, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 5471891218 = 1 ∧ iter 153 49247020961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5471891218 ↔ P 49247020961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 49, value 915077. -/
theorem cell11_meet : iter 49 5471891218 = iter 49 49247020961 := by
  decide +kernel
/-- Cell 12 at j = 2319: u = 7331 + 2319*8192 = 19004579, B = 10946637586, arrivals 181/189. -/
theorem cell12_arrivals :
    iter 181 10946637586 = 1 ∧ iter 189 98519738273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10946637586 ↔ P 98519738273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 10946637586 = iter 188 98519738273 := by
  decide +kernel
/-- Cell 13 at j = 2319: u = 3235 + 2319*16384 = 37997731, B = 21886693138, arrivals 155/201. -/
theorem cell13_arrivals :
    iter 155 21886693138 = 1 ∧ iter 201 196980238241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21886693138 ↔ P 196980238241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21886693138 = iter 200 196980238241 := by
  decide +kernel
/-- Cell 14 at j = 2319: u = 11427 + 2319*32768 = 76000419, B = 43776241426, arrivals 94/183. -/
theorem cell14_arrivals :
    iter 94 43776241426 = 1 ∧ iter 183 393986172833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43776241426 ↔ P 393986172833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43776241426 ≠ iter k 393986172833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2319: u = 27811 + 2319*131072 = 303983779, B = 175094656786, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 175094656786 = 1 ∧ iter 158 1575851911073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175094656786 ↔ P 1575851911073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 69407786. -/
theorem cell16_meet : iter 43 175094656786 = iter 43 1575851911073 := by
  decide +kernel
/-- Cell 17 at j = 2319: u = 224419 + 2319*262144 = 608136355, B = 350286540562, arrivals 213/167. -/
theorem cell17_arrivals :
    iter 213 350286540562 = 1 ∧ iter 167 3152578865057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350286540562 ↔ P 3152578865057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 350286540562 = iter 212 3152578865057 := by
  decide +kernel
/-- Cell 18 at j = 2319: u = 93347 + 2319*524288 = 1215917219, B = 700368318226, arrivals 195/198. -/
theorem cell18_arrivals :
    iter 195 700368318226 = 1 ∧ iter 198 6303314864033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700368318226 ↔ P 6303314864033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 700368318226 ≠ iter k 6303314864033 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2319: u = 409824419 + 2319*452984832 = 1050881649827, B = 605307830300434, arrivals 200/276. -/
theorem cell28_arrivals :
    iter 200 605307830300434 = 1 ∧ iter 276 5447770472703905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605307830300434 ↔ P 5447770472703905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 275, value 2. -/
theorem cell28_meet : iter 275 605307830300434 = iter 275 5447770472703905 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2319: [3, 8, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21378322 ≠ iter k 192404897 ∧
    iter k 684142354 ≠ iter k 6157281185 ∧
    iter k 1368190738 ≠ iter k 12313716641 ∧
    iter k 2735697682 ≠ iter k 24621279137 ∧
    iter k 43776241426 ≠ iter k 393986172833 ∧
    iter k 700368318226 ≠ iter k 6303314864033 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2319
