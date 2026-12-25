set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2054.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2054, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2054 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2054.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2054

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










/-- Cell 0 at j = 2054: u = 0 + 2054*2 = 4108, B = 2366290, arrivals 153/153. -/
theorem cell0_arrivals :
    iter 153 2366290 = 1 ∧ iter 153 21296609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2366290 ↔ P 21296609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 23717. -/
theorem cell0_meet : iter 32 2366290 = iter 32 21296609 := by
  decide +kernel
/-- Cell 1 at j = 2054: u = 1 + 2054*4 = 8217, B = 4733074, arrivals 146/154. -/
theorem cell1_arrivals :
    iter 146 4733074 = 1 ∧ iter 154 42597665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4733074 ↔ P 42597665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 153, value 2. -/
theorem cell1_meet : iter 153 4733074 = iter 153 42597665 := by
  decide +kernel
/-- Cell 2 at j = 2054: u = 7 + 2054*8 = 16439, B = 9468946, arrivals 193/85. -/
theorem cell2_arrivals :
    iter 193 9468946 = 1 ∧ iter 85 85220513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9468946 ↔ P 85220513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 9468946 = iter 192 85220513 := by
  decide +kernel
/-- Cell 3 at j = 2054: u = 11 + 2054*16 = 32875, B = 18936082, arrivals 121/118. -/
theorem cell3_arrivals :
    iter 121 18936082 = 1 ∧ iter 118 170424737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18936082 ↔ P 170424737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18936082 ≠ iter k 170424737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2054: u = 19 + 2054*32 = 65747, B = 37870354, arrivals 87/87. -/
theorem cell4_arrivals :
    iter 87 37870354 = 1 ∧ iter 87 340833185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37870354 ↔ P 340833185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 452. -/
theorem cell4_meet : iter 75 37870354 = iter 75 340833185 := by
  decide +kernel
/-- Cell 5 at j = 2054: u = 3 + 2054*64 = 131459, B = 75720466, arrivals 158/120. -/
theorem cell5_arrivals :
    iter 158 75720466 = 1 ∧ iter 120 681484193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75720466 ↔ P 681484193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 157, value 2. -/
theorem cell5_meet : iter 157 75720466 = iter 157 681484193 := by
  decide +kernel
/-- Cell 6 at j = 2054: u = 99 + 2054*128 = 263011, B = 151494418, arrivals 170/121. -/
theorem cell6_arrivals :
    iter 170 151494418 = 1 ∧ iter 121 1363449761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151494418 ↔ P 1363449761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151494418 ≠ iter k 1363449761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2054: u = 35 + 2054*256 = 525859, B = 302894866, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 302894866 = 1 ∧ iter 122 2726053793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302894866 ↔ P 2726053793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 303923. -/
theorem cell7_meet : iter 48 302894866 = iter 48 2726053793 := by
  decide +kernel
/-- Cell 8 at j = 2054: u = 419 + 2054*512 = 1052067, B = 605990674, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 605990674 = 1 ∧ iter 153 5453916065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605990674 ↔ P 5453916065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 2855. -/
theorem cell8_meet : iter 70 605990674 = iter 70 5453916065 := by
  decide +kernel
/-- Cell 9 at j = 2054: u = 675 + 2054*1024 = 2103971, B = 1211887378, arrivals 92/192. -/
theorem cell9_arrivals :
    iter 92 1211887378 = 1 ∧ iter 192 10906986401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1211887378 ↔ P 10906986401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 1211887378 = iter 191 10906986401 := by
  decide +kernel
/-- Cell 10 at j = 2054: u = 163 + 2054*2048 = 4206755, B = 2423090962, arrivals 79/193. -/
theorem cell10_arrivals :
    iter 79 2423090962 = 1 ∧ iter 193 21807818657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2423090962 ↔ P 21807818657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2423090962 = iter 192 21807818657 := by
  decide +kernel
/-- Cell 11 at j = 2054: u = 1187 + 2054*4096 = 8414371, B = 4846677778, arrivals 175/267. -/
theorem cell11_arrivals :
    iter 175 4846677778 = 1 ∧ iter 267 43620100001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4846677778 ↔ P 43620100001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 266, value 2. -/
theorem cell11_meet : iter 266 4846677778 = iter 266 43620100001 := by
  decide +kernel
/-- Cell 12 at j = 2054: u = 7331 + 2054*8192 = 16833699, B = 9696210706, arrivals 73/130. -/
theorem cell12_arrivals :
    iter 73 9696210706 = 1 ∧ iter 130 87265896353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9696210706 ↔ P 87265896353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9696210706 ≠ iter k 87265896353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2054: u = 3235 + 2054*16384 = 33655971, B = 19385839378, arrivals 112/204. -/
theorem cell13_arrivals :
    iter 112 19385839378 = 1 ∧ iter 204 174472554401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19385839378 ↔ P 174472554401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 19385839378 = iter 203 174472554401 := by
  decide +kernel
/-- Cell 14 at j = 2054: u = 11427 + 2054*32768 = 67316899, B = 38774533906, arrivals 113/140. -/
theorem cell14_arrivals :
    iter 113 38774533906 = 1 ∧ iter 140 348970805153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38774533906 ↔ P 348970805153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38774533906 ≠ iter k 348970805153 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2054: u = 27811 + 2054*131072 = 269249699, B = 155087826706, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 155087826706 = 1 ∧ iter 115 1395790440353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155087826706 ↔ P 1395790440353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 28883. -/
theorem cell16_meet : iter 81 155087826706 = iter 81 1395790440353 := by
  decide +kernel
/-- Cell 17 at j = 2054: u = 224419 + 2054*262144 = 538668195, B = 310272880402, arrivals 132/151. -/
theorem cell17_arrivals :
    iter 132 310272880402 = 1 ∧ iter 151 2792455923617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310272880402 ↔ P 2792455923617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 310272880402 ≠ iter k 2792455923617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2054: u = 93347 + 2054*524288 = 1076980899, B = 620340997906, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 620340997906 = 1 ∧ iter 117 5583068981153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620340997906 ↔ P 5583068981153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 5141. -/
theorem cell18_meet : iter 95 620340997906 = iter 95 5583068981153 := by
  decide +kernel
/-- Cell 28 at j = 2054: u = 409824419 + 2054*452984832 = 930840669347, B = 536164225543954, arrivals 179/179. -/
theorem cell28_arrivals :
    iter 179 536164225543954 = 1 ∧ iter 179 4825478029895585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536164225543954 ↔ P 4825478029895585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 36027767. -/
theorem cell28_meet : iter 111 536164225543954 = iter 111 4825478029895585 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2054: [3, 6, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18936082 ≠ iter k 170424737 ∧
    iter k 151494418 ≠ iter k 1363449761 ∧
    iter k 9696210706 ≠ iter k 87265896353 ∧
    iter k 38774533906 ≠ iter k 348970805153 ∧
    iter k 310272880402 ≠ iter k 2792455923617 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2054
