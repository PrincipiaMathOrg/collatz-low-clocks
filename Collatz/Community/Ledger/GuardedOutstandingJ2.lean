set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2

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



/-- Cell 0 at j = 2: u = 0 + 2*2 = 4, B = 2386, arrivals 67/35. -/
theorem cell0_arrivals :
    iter 67 2386 = 1 ∧ iter 35 21473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2386 ↔ P 21473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2

/-- Cell 0 first equal-clock meeting at clock 66, value 2. -/
theorem cell0_meet : iter 66 2386 = iter 66 21473 := by
  decide +kernel

/-- Cell 1 at j = 2: u = 1 + 2*4 = 9, B = 5266, arrivals 30/122. -/
theorem cell1_arrivals :
    iter 30 5266 = 1 ∧ iter 122 47393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5266 ↔ P 47393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2

/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 5266 = iter 121 47393 := by
  decide +kernel

/-- Cell 2 at j = 2: u = 7 + 2*8 = 23, B = 13330, arrivals 63/79. -/
theorem cell2_arrivals :
    iter 63 13330 = 1 ∧ iter 79 119969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13330 ↔ P 119969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2

/-- Cell 2 first equal-clock meeting at clock 78, value 2. -/
theorem cell2_meet : iter 78 13330 = iter 78 119969 := by
  decide +kernel

/-- Cell 3 at j = 2: u = 11 + 2*16 = 43, B = 24850, arrivals 64/64. -/
theorem cell3_arrivals :
    iter 64 24850 = 1 ∧ iter 64 223649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24850 ↔ P 223649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2

/-- Cell 3 first equal-clock meeting at clock 36, value 1262. -/
theorem cell3_meet : iter 36 24850 = iter 36 223649 := by
  decide +kernel

/-- Cell 4 at j = 2: u = 19 + 2*32 = 83, B = 47890, arrivals 65/206. -/
theorem cell4_arrivals :
    iter 65 47890 = 1 ∧ iter 206 431009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47890 ↔ P 431009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2

theorem cell4_never_meet (k : Nat) :
    iter k 47890 ≠ iter k 431009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k

/-- Cell 5 at j = 2: u = 3 + 2*64 = 131, B = 75538, arrivals 72/91. -/
theorem cell5_arrivals :
    iter 72 75538 = 1 ∧ iter 91 679841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75538 ↔ P 679841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2

theorem cell5_never_meet (k : Nat) :
    iter k 75538 ≠ iter k 679841 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k

/-- Cell 6 at j = 2: u = 99 + 2*128 = 355, B = 204562, arrivals 197/94. -/
theorem cell6_arrivals :
    iter 197 204562 = 1 ∧ iter 94 1841057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204562 ↔ P 1841057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2

theorem cell6_never_meet (k : Nat) :
    iter k 204562 ≠ iter k 1841057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k

/-- Cell 7 at j = 2: u = 35 + 2*256 = 547, B = 315154, arrivals 104/55. -/
theorem cell7_arrivals :
    iter 104 315154 = 1 ∧ iter 55 2836385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315154 ↔ P 2836385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2

theorem cell7_never_meet (k : Nat) :
    iter k 315154 ≠ iter k 2836385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k

/-- Cell 8 at j = 2: u = 419 + 2*512 = 1443, B = 831250, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 831250 = 1 ∧ iter 134 7481249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831250 ↔ P 7481249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2

/-- Cell 8 first equal-clock meeting at clock 28, value 44435. -/
theorem cell8_meet : iter 28 831250 = iter 28 7481249 := by
  decide +kernel

/-- Cell 9 at j = 2: u = 675 + 2*1024 = 2723, B = 1568530, arrivals 127/89. -/
theorem cell9_arrivals :
    iter 127 1568530 = 1 ∧ iter 89 14116769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1568530 ↔ P 14116769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2

/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 1568530 = iter 126 14116769 := by
  decide +kernel

/-- Cell 10 at j = 2: u = 163 + 2*2048 = 4259, B = 2453266, arrivals 134/96. -/
theorem cell10_arrivals :
    iter 134 2453266 = 1 ∧ iter 96 22079393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2453266 ↔ P 22079393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2

/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 2453266 = iter 133 22079393 := by
  decide +kernel

/-- Cell 11 at j = 2: u = 1187 + 2*4096 = 9379, B = 5402386, arrivals 78/124. -/
theorem cell11_arrivals :
    iter 78 5402386 = 1 ∧ iter 124 48621473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5402386 ↔ P 48621473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2

/-- Cell 11 first equal-clock meeting at clock 123, value 2. -/
theorem cell11_meet : iter 123 5402386 = iter 123 48621473 := by
  decide +kernel

/-- Cell 12 at j = 2: u = 7331 + 2*8192 = 23715, B = 13659922, arrivals 146/89. -/
theorem cell12_arrivals :
    iter 146 13659922 = 1 ∧ iter 89 122939297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13659922 ↔ P 122939297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2

theorem cell12_never_meet (k : Nat) :
    iter k 13659922 ≠ iter k 122939297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k

/-- Cell 13 at j = 2: u = 3235 + 2*16384 = 36003, B = 20737810, arrivals 72/145. -/
theorem cell13_arrivals :
    iter 72 20737810 = 1 ∧ iter 145 186640289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20737810 ↔ P 186640289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2

theorem cell13_never_meet (k : Nat) :
    iter k 20737810 ≠ iter k 186640289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k

/-- Cell 14 at j = 2: u = 11427 + 2*32768 = 76963, B = 44330770, arrivals 108/135. -/
theorem cell14_arrivals :
    iter 108 44330770 = 1 ∧ iter 135 398976929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44330770 ↔ P 398976929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2

theorem cell14_never_meet (k : Nat) :
    iter k 44330770 ≠ iter k 398976929 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k

/-- Cell 16 at j = 2: u = 27811 + 2*131072 = 289955, B = 167014162, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 167014162 = 1 ∧ iter 148 1503127457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167014162 ↔ P 1503127457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2

/-- Cell 16 first equal-clock meeting at clock 30, value 247988. -/
theorem cell16_meet : iter 30 167014162 = iter 30 1503127457 := by
  decide +kernel

/-- Cell 17 at j = 2: u = 224419 + 2*262144 = 748707, B = 431255314, arrivals 151/162. -/
theorem cell17_arrivals :
    iter 151 431255314 = 1 ∧ iter 162 3881297825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431255314 ↔ P 3881297825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2

theorem cell17_never_meet (k : Nat) :
    iter k 431255314 ≠ iter k 3881297825 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k

/-- Cell 18 at j = 2: u = 93347 + 2*524288 = 1141923, B = 657747730, arrivals 112/131. -/
theorem cell18_arrivals :
    iter 112 657747730 = 1 ∧ iter 131 5919729569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657747730 ↔ P 5919729569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2

theorem cell18_never_meet (k : Nat) :
    iter k 657747730 ≠ iter k 5919729569 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k

/-- Cell 28 at j = 2: u = 409824419 + 2*452984832 = 1315794083, B = 757897391890, arrivals 138/138. -/
theorem cell28_arrivals :
    iter 138 757897391890 = 1 ∧ iter 138 6821076527009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757897391890 ↔ P 6821076527009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2

/-- Cell 28 first equal-clock meeting at clock 70, value 3568718. -/
theorem cell28_meet : iter 70 757897391890 = iter 70 6821076527009 := by
  decide +kernel

/-- The nine opposite-parity cells at j = 2: [4, 5, 6, 7, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 47890 ≠ iter k 431009 ∧
    iter k 75538 ≠ iter k 679841 ∧
    iter k 204562 ≠ iter k 1841057 ∧
    iter k 315154 ≠ iter k 2836385 ∧
    iter k 13659922 ≠ iter k 122939297 ∧
    iter k 20737810 ≠ iter k 186640289 ∧
    iter k 44330770 ≠ iter k 398976929 ∧
    iter k 431255314 ≠ iter k 3881297825 ∧
    iter k 657747730 ≠ iter k 5919729569 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2
