set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 131.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 131, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 131 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 131.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ131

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










/-- Cell 0 at j = 131: u = 0 + 131*2 = 262, B = 150994, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 150994 = 1 ∧ iter 130 1358945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150994 ↔ P 1358945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 6905. -/
theorem cell0_meet : iter 52 150994 = iter 52 1358945 := by
  decide +kernel
/-- Cell 1 at j = 131: u = 1 + 131*4 = 525, B = 302482, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 302482 = 1 ∧ iter 104 2722337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302482 ↔ P 2722337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 4259. -/
theorem cell1_meet : iter 22 302482 = iter 22 2722337 := by
  decide +kernel
/-- Cell 2 at j = 131: u = 7 + 131*8 = 1055, B = 607762, arrivals 59/132. -/
theorem cell2_arrivals :
    iter 59 607762 = 1 ∧ iter 132 5469857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607762 ↔ P 5469857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 607762 ≠ iter k 5469857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 131: u = 11 + 131*16 = 2107, B = 1213714, arrivals 133/171. -/
theorem cell3_arrivals :
    iter 133 1213714 = 1 ∧ iter 171 10923425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213714 ↔ P 10923425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 1213714 = iter 170 10923425 := by
  decide +kernel
/-- Cell 4 at j = 131: u = 19 + 131*32 = 4211, B = 2425618, arrivals 153/153. -/
theorem cell4_arrivals :
    iter 153 2425618 = 1 ∧ iter 153 21830561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2425618 ↔ P 21830561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 218801. -/
theorem cell4_meet : iter 32 2425618 = iter 32 21830561 := by
  decide +kernel
/-- Cell 5 at j = 131: u = 3 + 131*64 = 8387, B = 4830994, arrivals 108/97. -/
theorem cell5_arrivals :
    iter 108 4830994 = 1 ∧ iter 97 43478945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4830994 ↔ P 43478945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4830994 ≠ iter k 43478945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 131: u = 99 + 131*128 = 16867, B = 9715474, arrivals 174/155. -/
theorem cell6_arrivals :
    iter 174 9715474 = 1 ∧ iter 155 87439265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9715474 ↔ P 87439265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 9715474 ≠ iter k 87439265 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 131: u = 35 + 131*256 = 33571, B = 19336978, arrivals 156/83. -/
theorem cell7_arrivals :
    iter 156 19336978 = 1 ∧ iter 83 174032801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19336978 ↔ P 174032801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 19336978 ≠ iter k 174032801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 131: u = 419 + 131*512 = 67491, B = 38874898, arrivals 49/130. -/
theorem cell8_arrivals :
    iter 49 38874898 = 1 ∧ iter 130 349874081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38874898 ↔ P 349874081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 38874898 ≠ iter k 349874081 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 131: u = 675 + 131*1024 = 134819, B = 77655826, arrivals 139/204. -/
theorem cell9_arrivals :
    iter 139 77655826 = 1 ∧ iter 204 698902433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77655826 ↔ P 698902433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 77655826 ≠ iter k 698902433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 131: u = 163 + 131*2048 = 268451, B = 154627858, arrivals 102/159. -/
theorem cell10_arrivals :
    iter 102 154627858 = 1 ∧ iter 159 1391650721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154627858 ↔ P 1391650721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 154627858 ≠ iter k 1391650721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 131: u = 1187 + 131*4096 = 537763, B = 309751570, arrivals 87/106. -/
theorem cell11_arrivals :
    iter 87 309751570 = 1 ∧ iter 106 2787764129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309751570 ↔ P 2787764129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 309751570 ≠ iter k 2787764129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 131: u = 7331 + 131*8192 = 1080483, B = 622358290, arrivals 142/123. -/
theorem cell12_arrivals :
    iter 142 622358290 = 1 ∧ iter 123 5601224609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 622358290 ↔ P 5601224609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 622358290 ≠ iter k 5601224609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 131: u = 3235 + 131*16384 = 2149539, B = 1238134546, arrivals 143/143. -/
theorem cell13_arrivals :
    iter 143 1238134546 = 1 ∧ iter 143 11143210913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238134546 ↔ P 11143210913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 54, value 1572329. -/
theorem cell13_meet : iter 54 1238134546 = iter 54 11143210913 := by
  decide +kernel
/-- Cell 14 at j = 131: u = 11427 + 131*32768 = 4304035, B = 2479124242, arrivals 125/155. -/
theorem cell14_arrivals :
    iter 125 2479124242 = 1 ∧ iter 155 22312118177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2479124242 ↔ P 22312118177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 2479124242 = iter 154 22312118177 := by
  decide +kernel
/-- Cell 16 at j = 131: u = 27811 + 131*131072 = 17198243, B = 9906188050, arrivals 173/173. -/
theorem cell16_arrivals :
    iter 173 9906188050 = 1 ∧ iter 173 89155692449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9906188050 ↔ P 89155692449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 124, value 43193. -/
theorem cell16_meet : iter 124 9906188050 = iter 124 89155692449 := by
  decide +kernel
/-- Cell 17 at j = 131: u = 224419 + 131*262144 = 34565283, B = 19909603090, arrivals 166/101. -/
theorem cell17_arrivals :
    iter 166 19909603090 = 1 ∧ iter 101 179186427809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19909603090 ↔ P 179186427809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 19909603090 ≠ iter k 179186427809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 131: u = 93347 + 131*524288 = 68775075, B = 39614443282, arrivals 110/148. -/
theorem cell18_arrivals :
    iter 110 39614443282 = 1 ∧ iter 148 356529989537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39614443282 ↔ P 356529989537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 39614443282 = iter 147 356529989537 := by
  decide +kernel
/-- Cell 28 at j = 131: u = 409824419 + 131*452984832 = 59750837411, B = 34416482348818, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 34416482348818 = 1 ∧ iter 210 309748341139361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34416482348818 ↔ P 309748341139361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 36012701. -/
theorem cell28_meet : iter 69 34416482348818 = iter 69 309748341139361 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 131: [2, 5, 6, 7, 8, 9, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 607762 ≠ iter k 5469857 ∧
    iter k 4830994 ≠ iter k 43478945 ∧
    iter k 9715474 ≠ iter k 87439265 ∧
    iter k 19336978 ≠ iter k 174032801 ∧
    iter k 38874898 ≠ iter k 349874081 ∧
    iter k 77655826 ≠ iter k 698902433 ∧
    iter k 154627858 ≠ iter k 1391650721 ∧
    iter k 309751570 ≠ iter k 2787764129 ∧
    iter k 622358290 ≠ iter k 5601224609 ∧
    iter k 19909603090 ≠ iter k 179186427809 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ131
