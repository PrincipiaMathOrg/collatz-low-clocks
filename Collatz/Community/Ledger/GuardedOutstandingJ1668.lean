set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1668.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1668, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1668 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1668.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1668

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










/-- Cell 0 at j = 1668: u = 0 + 1668*2 = 3336, B = 1921618, arrivals 224/86. -/
theorem cell0_arrivals :
    iter 224 1921618 = 1 ∧ iter 86 17294561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1921618 ↔ P 17294561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 223, value 2. -/
theorem cell0_meet : iter 223 1921618 = iter 223 17294561 := by
  decide +kernel
/-- Cell 1 at j = 1668: u = 1 + 1668*4 = 6673, B = 3843730, arrivals 52/133. -/
theorem cell1_arrivals :
    iter 52 3843730 = 1 ∧ iter 133 34593569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3843730 ↔ P 34593569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3843730 ≠ iter k 34593569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1668: u = 7 + 1668*8 = 13351, B = 7690258, arrivals 153/88. -/
theorem cell2_arrivals :
    iter 153 7690258 = 1 ∧ iter 88 69212321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7690258 ↔ P 69212321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7690258 ≠ iter k 69212321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1668: u = 11 + 1668*16 = 26699, B = 15378706, arrivals 170/89. -/
theorem cell3_arrivals :
    iter 170 15378706 = 1 ∧ iter 89 138408353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15378706 ↔ P 138408353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15378706 ≠ iter k 138408353 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1668: u = 19 + 1668*32 = 53395, B = 30755602, arrivals 98/163. -/
theorem cell4_arrivals :
    iter 98 30755602 = 1 ∧ iter 163 276800417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30755602 ↔ P 276800417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30755602 ≠ iter k 276800417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1668: u = 3 + 1668*64 = 106755, B = 61490962, arrivals 164/107. -/
theorem cell5_arrivals :
    iter 164 61490962 = 1 ∧ iter 107 553418657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61490962 ↔ P 553418657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 61490962 ≠ iter k 553418657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1668: u = 99 + 1668*128 = 213603, B = 123035410, arrivals 92/222. -/
theorem cell6_arrivals :
    iter 92 123035410 = 1 ∧ iter 222 1107318689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123035410 ↔ P 1107318689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 221, value 2. -/
theorem cell6_meet : iter 221 123035410 = iter 221 1107318689 := by
  decide +kernel
/-- Cell 7 at j = 1668: u = 35 + 1668*256 = 427043, B = 245976850, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 245976850 = 1 ∧ iter 109 2213791649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245976850 ↔ P 2213791649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24625460. -/
theorem cell7_meet : iter 16 245976850 = iter 16 2213791649 := by
  decide +kernel
/-- Cell 8 at j = 1668: u = 419 + 1668*512 = 854435, B = 492154642, arrivals 75/110. -/
theorem cell8_arrivals :
    iter 75 492154642 = 1 ∧ iter 110 4429391777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492154642 ↔ P 4429391777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 492154642 ≠ iter k 4429391777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1668: u = 675 + 1668*1024 = 1708707, B = 984215314, arrivals 130/130. -/
theorem cell9_arrivals :
    iter 130 984215314 = 1 ∧ iter 130 8857937825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984215314 ↔ P 8857937825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 14431061. -/
theorem cell9_meet : iter 79 984215314 = iter 79 8857937825 := by
  decide +kernel
/-- Cell 10 at j = 1668: u = 163 + 1668*2048 = 3416227, B = 1967746834, arrivals 234/145. -/
theorem cell10_arrivals :
    iter 234 1967746834 = 1 ∧ iter 145 17709721505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1967746834 ↔ P 17709721505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1967746834 ≠ iter k 17709721505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1668: u = 1187 + 1668*4096 = 6833315, B = 3935989522, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 3935989522 = 1 ∧ iter 105 35423905697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3935989522 ↔ P 35423905697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 710078987. -/
theorem cell11_meet : iter 31 3935989522 = iter 31 35423905697 := by
  decide +kernel
/-- Cell 12 at j = 1668: u = 7331 + 1668*8192 = 13671587, B = 7874834194, arrivals 163/133. -/
theorem cell12_arrivals :
    iter 163 7874834194 = 1 ∧ iter 133 70873507745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7874834194 ↔ P 70873507745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 162, value 2. -/
theorem cell12_meet : iter 162 7874834194 = iter 162 70873507745 := by
  decide +kernel
/-- Cell 13 at j = 1668: u = 3235 + 1668*16384 = 27331747, B = 15743086354, arrivals 164/164. -/
theorem cell13_arrivals :
    iter 164 15743086354 = 1 ∧ iter 164 141687777185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15743086354 ↔ P 141687777185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 35, value 177509915. -/
theorem cell13_meet : iter 35 15743086354 = iter 35 141687777185 := by
  decide +kernel
/-- Cell 14 at j = 1668: u = 11427 + 1668*32768 = 54668451, B = 31489027858, arrivals 138/165. -/
theorem cell14_arrivals :
    iter 138 31489027858 = 1 ∧ iter 165 283401250721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31489027858 ↔ P 283401250721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31489027858 ≠ iter k 283401250721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1668: u = 27811 + 1668*131072 = 218655907, B = 125945802514, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 125945802514 = 1 ∧ iter 148 1133512222625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125945802514 ↔ P 1133512222625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 62, value 1874306. -/
theorem cell16_meet : iter 62 125945802514 = iter 62 1133512222625 := by
  decide +kernel
/-- Cell 17 at j = 1668: u = 224419 + 1668*262144 = 437480611, B = 251988832018, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 251988832018 = 1 ∧ iter 176 2267899488161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251988832018 ↔ P 2267899488161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 90001388. -/
theorem cell17_meet : iter 59 251988832018 = iter 59 2267899488161 := by
  decide +kernel
/-- Cell 18 at j = 1668: u = 93347 + 1668*524288 = 874605731, B = 503772901138, arrivals 150/169. -/
theorem cell18_arrivals :
    iter 150 503772901138 = 1 ∧ iter 169 4533956110241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503772901138 ↔ P 4533956110241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 503772901138 ≠ iter k 4533956110241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1668: u = 409824419 + 1668*452984832 = 755988524195, B = 435449389936402, arrivals 174/228. -/
theorem cell28_arrivals :
    iter 174 435449389936402 = 1 ∧ iter 228 3919044509427617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435449389936402 ↔ P 3919044509427617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 435449389936402 = iter 227 3919044509427617 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1668: [1, 2, 3, 4, 5, 8, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3843730 ≠ iter k 34593569 ∧
    iter k 7690258 ≠ iter k 69212321 ∧
    iter k 15378706 ≠ iter k 138408353 ∧
    iter k 30755602 ≠ iter k 276800417 ∧
    iter k 61490962 ≠ iter k 553418657 ∧
    iter k 492154642 ≠ iter k 4429391777 ∧
    iter k 1967746834 ≠ iter k 17709721505 ∧
    iter k 31489027858 ≠ iter k 283401250721 ∧
    iter k 503772901138 ≠ iter k 4533956110241 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1668
