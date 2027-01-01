set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1789.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1789, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1789 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1789.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1789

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










/-- Cell 0 at j = 1789: u = 0 + 1789*2 = 3578, B = 2061010, arrivals 40/167. -/
theorem cell0_arrivals :
    iter 40 2061010 = 1 ∧ iter 167 18549089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2061010 ↔ P 18549089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2061010 ≠ iter k 18549089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1789: u = 1 + 1789*4 = 7157, B = 4122514, arrivals 65/160. -/
theorem cell1_arrivals :
    iter 65 4122514 = 1 ∧ iter 160 37102625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4122514 ↔ P 37102625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4122514 ≠ iter k 37102625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1789: u = 7 + 1789*8 = 14319, B = 8247826, arrivals 234/112. -/
theorem cell2_arrivals :
    iter 234 8247826 = 1 ∧ iter 112 74230433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8247826 ↔ P 74230433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 233, value 2. -/
theorem cell2_meet : iter 233 8247826 = iter 233 74230433 := by
  decide +kernel
/-- Cell 3 at j = 1789: u = 11 + 1789*16 = 28635, B = 16493842, arrivals 170/67. -/
theorem cell3_arrivals :
    iter 170 16493842 = 1 ∧ iter 67 148444577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16493842 ↔ P 148444577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16493842 ≠ iter k 148444577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1789: u = 19 + 1789*32 = 57267, B = 32985874, arrivals 114/114. -/
theorem cell4_arrivals :
    iter 114 32985874 = 1 ∧ iter 114 296872865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32985874 ↔ P 296872865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 78455. -/
theorem cell4_meet : iter 42 32985874 = iter 42 296872865 := by
  decide +kernel
/-- Cell 5 at j = 1789: u = 3 + 1789*64 = 114499, B = 65951506, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 65951506 = 1 ∧ iter 115 593563553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65951506 ↔ P 593563553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 21152171. -/
theorem cell5_meet : iter 27 65951506 = iter 27 593563553 := by
  decide +kernel
/-- Cell 6 at j = 1789: u = 99 + 1789*128 = 229091, B = 131956498, arrivals 100/116. -/
theorem cell6_arrivals :
    iter 100 131956498 = 1 ∧ iter 116 1187608481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131956498 ↔ P 1187608481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 115, value 2. -/
theorem cell6_meet : iter 115 131956498 = iter 115 1187608481 := by
  decide +kernel
/-- Cell 7 at j = 1789: u = 35 + 1789*256 = 458019, B = 263819026, arrivals 79/155. -/
theorem cell7_arrivals :
    iter 79 263819026 = 1 ∧ iter 155 2374371233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263819026 ↔ P 2374371233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 263819026 = iter 154 2374371233 := by
  decide +kernel
/-- Cell 8 at j = 1789: u = 419 + 1789*512 = 916387, B = 527838994, arrivals 118/156. -/
theorem cell8_arrivals :
    iter 118 527838994 = 1 ∧ iter 156 4750550945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527838994 ↔ P 4750550945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 527838994 = iter 155 4750550945 := by
  decide +kernel
/-- Cell 9 at j = 1789: u = 675 + 1789*1024 = 1832611, B = 1055584018, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1055584018 = 1 ∧ iter 119 9500256161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055584018 ↔ P 9500256161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 56, value 12413. -/
theorem cell9_meet : iter 56 1055584018 = iter 56 9500256161 := by
  decide +kernel
/-- Cell 10 at j = 1789: u = 163 + 1789*2048 = 3664035, B = 2110484242, arrivals 158/204. -/
theorem cell10_arrivals :
    iter 158 2110484242 = 1 ∧ iter 204 18994358177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2110484242 ↔ P 18994358177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 2110484242 = iter 203 18994358177 := by
  decide +kernel
/-- Cell 11 at j = 1789: u = 1187 + 1789*4096 = 7328931, B = 4221464338, arrivals 121/151. -/
theorem cell11_arrivals :
    iter 121 4221464338 = 1 ∧ iter 151 37993179041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4221464338 ↔ P 37993179041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 4221464338 = iter 150 37993179041 := by
  decide +kernel
/-- Cell 12 at j = 1789: u = 7331 + 1789*8192 = 14662819, B = 8445783826, arrivals 122/233. -/
theorem cell12_arrivals :
    iter 122 8445783826 = 1 ∧ iter 233 76012054433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8445783826 ↔ P 76012054433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8445783826 ≠ iter k 76012054433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1789: u = 3235 + 1789*16384 = 29314211, B = 16884985618, arrivals 142/153. -/
theorem cell13_arrivals :
    iter 142 16884985618 = 1 ∧ iter 153 151964870561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16884985618 ↔ P 151964870561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16884985618 ≠ iter k 151964870561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1789: u = 11427 + 1789*32768 = 58633379, B = 33772826386, arrivals 173/173. -/
theorem cell14_arrivals :
    iter 173 33772826386 = 1 ∧ iter 173 303955437473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33772826386 ↔ P 303955437473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 33, value 507737081. -/
theorem cell14_meet : iter 33 33772826386 = iter 33 303955437473 := by
  decide +kernel
/-- Cell 16 at j = 1789: u = 27811 + 1789*131072 = 234515619, B = 135080996626, arrivals 229/229. -/
theorem cell16_arrivals :
    iter 229 135080996626 = 1 ∧ iter 229 1215728969633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135080996626 ↔ P 1215728969633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 715565. -/
theorem cell16_meet : iter 73 135080996626 = iter 73 1215728969633 := by
  decide +kernel
/-- Cell 17 at j = 1789: u = 224419 + 1789*262144 = 469200035, B = 270259220242, arrivals 127/211. -/
theorem cell17_arrivals :
    iter 127 270259220242 = 1 ∧ iter 211 2432332982177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270259220242 ↔ P 2432332982177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 210, value 2. -/
theorem cell17_meet : iter 210 270259220242 = iter 210 2432332982177 := by
  decide +kernel
/-- Cell 18 at j = 1789: u = 93347 + 1789*524288 = 938044579, B = 540313677586, arrivals 174/174. -/
theorem cell18_arrivals :
    iter 174 540313677586 = 1 ∧ iter 174 4862823098273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540313677586 ↔ P 4862823098273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 362657. -/
theorem cell18_meet : iter 95 540313677586 = iter 95 4862823098273 := by
  decide +kernel
/-- Cell 28 at j = 1789: u = 409824419 + 1789*452984832 = 810799688867, B = 467020620787474, arrivals 182/217. -/
theorem cell28_arrivals :
    iter 182 467020620787474 = 1 ∧ iter 217 4203185587087265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467020620787474 ↔ P 4203185587087265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 467020620787474 ≠ iter k 4203185587087265 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1789: [0, 1, 3, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2061010 ≠ iter k 18549089 ∧
    iter k 4122514 ≠ iter k 37102625 ∧
    iter k 16493842 ≠ iter k 148444577 ∧
    iter k 8445783826 ≠ iter k 76012054433 ∧
    iter k 16884985618 ≠ iter k 151964870561 ∧
    iter k 467020620787474 ≠ iter k 4203185587087265 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1789
