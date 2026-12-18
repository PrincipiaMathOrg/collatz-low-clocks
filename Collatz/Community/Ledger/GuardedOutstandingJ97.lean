set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 97.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 97, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 97 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 97.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ97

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










/-- Cell 0 at j = 97: u = 0 + 97*2 = 194, B = 111826, arrivals 109/63. -/
theorem cell0_arrivals :
    iter 109 111826 = 1 ∧ iter 63 1006433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111826 ↔ P 1006433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 111826 = iter 108 1006433 := by
  decide +kernel
/-- Cell 1 at j = 97: u = 1 + 97*4 = 389, B = 224146, arrivals 121/159. -/
theorem cell1_arrivals :
    iter 121 224146 = 1 ∧ iter 159 2017313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224146 ↔ P 2017313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 224146 = iter 158 2017313 := by
  decide +kernel
/-- Cell 2 at j = 97: u = 7 + 97*8 = 783, B = 451090, arrivals 49/111. -/
theorem cell2_arrivals :
    iter 49 451090 = 1 ∧ iter 111 4059809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451090 ↔ P 4059809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 451090 = iter 110 4059809 := by
  decide +kernel
/-- Cell 3 at j = 97: u = 11 + 97*16 = 1563, B = 900370, arrivals 77/123. -/
theorem cell3_arrivals :
    iter 77 900370 = 1 ∧ iter 123 8103329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900370 ↔ P 8103329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 900370 = iter 122 8103329 := by
  decide +kernel
/-- Cell 4 at j = 97: u = 19 + 97*32 = 3123, B = 1798930, arrivals 62/94. -/
theorem cell4_arrivals :
    iter 62 1798930 = 1 ∧ iter 94 16190369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1798930 ↔ P 16190369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 2. -/
theorem cell4_meet : iter 93 1798930 = iter 93 16190369 := by
  decide +kernel
/-- Cell 5 at j = 97: u = 3 + 97*64 = 6211, B = 3577618, arrivals 68/171. -/
theorem cell5_arrivals :
    iter 68 3577618 = 1 ∧ iter 171 32198561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3577618 ↔ P 32198561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3577618 ≠ iter k 32198561 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 97: u = 99 + 97*128 = 12515, B = 7208722, arrivals 153/153. -/
theorem cell6_arrivals :
    iter 153 7208722 = 1 ∧ iter 153 64878497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7208722 ↔ P 64878497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 47. -/
theorem cell6_meet : iter 87 7208722 = iter 87 64878497 := by
  decide +kernel
/-- Cell 7 at j = 97: u = 35 + 97*256 = 24867, B = 14323474, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 14323474 = 1 ∧ iter 108 128911265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14323474 ↔ P 128911265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 2150948. -/
theorem cell7_meet : iter 17 14323474 = iter 17 128911265 := by
  decide +kernel
/-- Cell 8 at j = 97: u = 419 + 97*512 = 50083, B = 28847890, arrivals 182/120. -/
theorem cell8_arrivals :
    iter 182 28847890 = 1 ∧ iter 120 259631009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28847890 ↔ P 259631009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 181, value 2. -/
theorem cell8_meet : iter 181 28847890 = iter 181 259631009 := by
  decide +kernel
/-- Cell 9 at j = 97: u = 675 + 97*1024 = 100003, B = 57601810, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 57601810 = 1 ∧ iter 129 518416289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57601810 ↔ P 518416289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 3649232. -/
theorem cell9_meet : iter 23 57601810 = iter 23 518416289 := by
  decide +kernel
/-- Cell 10 at j = 97: u = 163 + 97*2048 = 198819, B = 114519826, arrivals 130/222. -/
theorem cell10_arrivals :
    iter 130 114519826 = 1 ∧ iter 222 1030678433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114519826 ↔ P 1030678433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 114519826 = iter 221 1030678433 := by
  decide +kernel
/-- Cell 11 at j = 97: u = 1187 + 97*4096 = 398499, B = 229535506, arrivals 131/153. -/
theorem cell11_arrivals :
    iter 131 229535506 = 1 ∧ iter 153 2065819553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229535506 ↔ P 2065819553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 229535506 = iter 152 2065819553 := by
  decide +kernel
/-- Cell 12 at j = 97: u = 7331 + 97*8192 = 801955, B = 461926162, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 461926162 = 1 ∧ iter 167 4157335457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461926162 ↔ P 4157335457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 461926162 ≠ iter k 4157335457 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 97: u = 3235 + 97*16384 = 1592483, B = 917270290, arrivals 152/106. -/
theorem cell13_arrivals :
    iter 152 917270290 = 1 ∧ iter 106 8255432609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917270290 ↔ P 8255432609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 151, value 2. -/
theorem cell13_meet : iter 151 917270290 = iter 151 8255432609 := by
  decide +kernel
/-- Cell 14 at j = 97: u = 11427 + 97*32768 = 3189923, B = 1837395730, arrivals 77/107. -/
theorem cell14_arrivals :
    iter 77 1837395730 = 1 ∧ iter 107 16536561569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1837395730 ↔ P 16536561569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 106, value 2. -/
theorem cell14_meet : iter 106 1837395730 = iter 106 16536561569 := by
  decide +kernel
/-- Cell 16 at j = 97: u = 27811 + 97*131072 = 12741795, B = 7339274002, arrivals 106/312. -/
theorem cell16_arrivals :
    iter 106 7339274002 = 1 ∧ iter 312 66053466017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7339274002 ↔ P 66053466017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 311, value 2. -/
theorem cell16_meet : iter 311 7339274002 = iter 311 66053466017 := by
  decide +kernel
/-- Cell 17 at j = 97: u = 224419 + 97*262144 = 25652387, B = 14775774994, arrivals 75/126. -/
theorem cell17_arrivals :
    iter 75 14775774994 = 1 ∧ iter 126 132981974945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14775774994 ↔ P 132981974945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 14775774994 ≠ iter k 132981974945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 97: u = 93347 + 97*524288 = 50949283, B = 29346787090, arrivals 108/184. -/
theorem cell18_arrivals :
    iter 108 29346787090 = 1 ∧ iter 184 264121083809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29346787090 ↔ P 264121083809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 29346787090 = iter 183 264121083809 := by
  decide +kernel
/-- Cell 28 at j = 97: u = 409824419 + 97*452984832 = 44349353123, B = 25545227398930, arrivals 178/197. -/
theorem cell28_arrivals :
    iter 178 25545227398930 = 1 ∧ iter 197 229907046590369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25545227398930 ↔ P 229907046590369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 25545227398930 ≠ iter k 229907046590369 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 97: [5, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3577618 ≠ iter k 32198561 ∧
    iter k 461926162 ≠ iter k 4157335457 ∧
    iter k 14775774994 ≠ iter k 132981974945 ∧
    iter k 25545227398930 ≠ iter k 229907046590369 :=
  ⟨cell5_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ97
