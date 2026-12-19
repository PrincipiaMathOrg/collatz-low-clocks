set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 722.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 722, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 722 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 722.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ722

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










/-- Cell 0 at j = 722: u = 0 + 722*2 = 1444, B = 831826, arrivals 153/134. -/
theorem cell0_arrivals :
    iter 153 831826 = 1 ∧ iter 134 7486433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831826 ↔ P 7486433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 831826 ≠ iter k 7486433 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 722: u = 1 + 722*4 = 2889, B = 1664146, arrivals 108/116. -/
theorem cell1_arrivals :
    iter 108 1664146 = 1 ∧ iter 116 14977313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1664146 ↔ P 14977313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 1664146 = iter 115 14977313 := by
  decide +kernel
/-- Cell 2 at j = 722: u = 7 + 722*8 = 5783, B = 3331090, arrivals 109/93. -/
theorem cell2_arrivals :
    iter 109 3331090 = 1 ∧ iter 93 29979809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3331090 ↔ P 29979809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 3331090 = iter 108 29979809 := by
  decide +kernel
/-- Cell 3 at j = 722: u = 11 + 722*16 = 11563, B = 6660370, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 6660370 = 1 ∧ iter 99 59943329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6660370 ↔ P 59943329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 75, value 2144. -/
theorem cell3_meet : iter 75 6660370 = iter 75 59943329 := by
  decide +kernel
/-- Cell 4 at j = 722: u = 19 + 722*32 = 23123, B = 13318930, arrivals 111/184. -/
theorem cell4_arrivals :
    iter 111 13318930 = 1 ∧ iter 184 119870369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13318930 ↔ P 119870369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13318930 ≠ iter k 119870369 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 722: u = 3 + 722*64 = 46211, B = 26617618, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 26617618 = 1 ∧ iter 158 239558561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26617618 ↔ P 239558561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 6077531. -/
theorem cell5_meet : iter 37 26617618 = iter 37 239558561 := by
  decide +kernel
/-- Cell 6 at j = 722: u = 99 + 722*128 = 92515, B = 53288722, arrivals 132/102. -/
theorem cell6_arrivals :
    iter 132 53288722 = 1 ∧ iter 102 479598497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53288722 ↔ P 479598497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 131, value 2. -/
theorem cell6_meet : iter 131 53288722 = iter 131 479598497 := by
  decide +kernel
/-- Cell 7 at j = 722: u = 35 + 722*256 = 184867, B = 106483474, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 106483474 = 1 ∧ iter 84 958351265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106483474 ↔ P 958351265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 47, value 23744. -/
theorem cell7_meet : iter 47 106483474 = iter 47 958351265 := by
  decide +kernel
/-- Cell 8 at j = 722: u = 419 + 722*512 = 370083, B = 213167890, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 213167890 = 1 ∧ iter 161 1918511009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213167890 ↔ P 1918511009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 36012701. -/
theorem cell8_meet : iter 20 213167890 = iter 20 1918511009 := by
  decide +kernel
/-- Cell 9 at j = 722: u = 675 + 722*1024 = 740003, B = 426241810, arrivals 116/143. -/
theorem cell9_arrivals :
    iter 116 426241810 = 1 ∧ iter 143 3836176289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426241810 ↔ P 3836176289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 426241810 ≠ iter k 3836176289 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 722: u = 163 + 722*2048 = 1478819, B = 851799826, arrivals 144/163. -/
theorem cell10_arrivals :
    iter 144 851799826 = 1 ∧ iter 163 7666198433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851799826 ↔ P 7666198433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 851799826 ≠ iter k 7666198433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 722: u = 1187 + 722*4096 = 2958499, B = 1704095506, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 1704095506 = 1 ∧ iter 102 15336859553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1704095506 ↔ P 15336859553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 65, value 28532. -/
theorem cell11_meet : iter 65 1704095506 = iter 65 15336859553 := by
  decide +kernel
/-- Cell 12 at j = 722: u = 7331 + 722*8192 = 5921955, B = 3411046162, arrivals 103/89. -/
theorem cell12_arrivals :
    iter 103 3411046162 = 1 ∧ iter 89 30699415457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3411046162 ↔ P 30699415457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 2. -/
theorem cell12_meet : iter 102 3411046162 = iter 102 30699415457 := by
  decide +kernel
/-- Cell 13 at j = 722: u = 3235 + 722*16384 = 11832483, B = 6815510290, arrivals 120/212. -/
theorem cell13_arrivals :
    iter 120 6815510290 = 1 ∧ iter 212 61339592609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6815510290 ↔ P 61339592609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 211, value 2. -/
theorem cell13_meet : iter 211 6815510290 = iter 211 61339592609 := by
  decide +kernel
/-- Cell 14 at j = 722: u = 11427 + 722*32768 = 23669923, B = 13633875730, arrivals 137/175. -/
theorem cell14_arrivals :
    iter 137 13633875730 = 1 ∧ iter 175 122704881569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13633875730 ↔ P 122704881569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 13633875730 = iter 174 122704881569 := by
  decide +kernel
/-- Cell 16 at j = 722: u = 27811 + 722*131072 = 94661795, B = 54525194002, arrivals 123/196. -/
theorem cell16_arrivals :
    iter 123 54525194002 = 1 ∧ iter 196 490726746017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54525194002 ↔ P 490726746017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 54525194002 ≠ iter k 490726746017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 722: u = 224419 + 722*262144 = 189492387, B = 109147614994, arrivals 124/197. -/
theorem cell17_arrivals :
    iter 124 109147614994 = 1 ∧ iter 197 982328534945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109147614994 ↔ P 982328534945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 109147614994 ≠ iter k 982328534945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 722: u = 93347 + 722*524288 = 378629283, B = 218090467090, arrivals 179/198. -/
theorem cell18_arrivals :
    iter 179 218090467090 = 1 ∧ iter 198 1962814203809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218090467090 ↔ P 1962814203809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 218090467090 ≠ iter k 1962814203809 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 722: u = 409824419 + 722*452984832 = 327464873123, B = 188619766918930, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 188619766918930 = 1 ∧ iter 203 1697577902270369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188619766918930 ↔ P 1697577902270369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 6230763092. -/
theorem cell28_meet : iter 45 188619766918930 = iter 45 1697577902270369 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 722: [0, 4, 9, 10, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 831826 ≠ iter k 7486433 ∧
    iter k 13318930 ≠ iter k 119870369 ∧
    iter k 426241810 ≠ iter k 3836176289 ∧
    iter k 851799826 ≠ iter k 7666198433 ∧
    iter k 54525194002 ≠ iter k 490726746017 ∧
    iter k 109147614994 ≠ iter k 982328534945 ∧
    iter k 218090467090 ≠ iter k 1962814203809 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ722
