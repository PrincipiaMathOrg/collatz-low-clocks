set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2961.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2961, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2961 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2961.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2961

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










/-- Cell 0 at j = 2961: u = 0 + 2961*2 = 5922, B = 3411154, arrivals 79/182. -/
theorem cell0_arrivals :
    iter 79 3411154 = 1 ∧ iter 182 30700385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3411154 ↔ P 30700385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3411154 ≠ iter k 30700385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2961: u = 1 + 2961*4 = 11845, B = 6822802, arrivals 72/72. -/
theorem cell1_arrivals :
    iter 72 6822802 = 1 ∧ iter 72 61405217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6822802 ↔ P 61405217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 24014. -/
theorem cell1_meet : iter 24 6822802 = iter 24 61405217 := by
  decide +kernel
/-- Cell 2 at j = 2961: u = 7 + 2961*8 = 23695, B = 13648402, arrivals 165/165. -/
theorem cell2_arrivals :
    iter 165 13648402 = 1 ∧ iter 165 122835617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13648402 ↔ P 122835617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 576443. -/
theorem cell2_meet : iter 22 13648402 = iter 22 122835617 := by
  decide +kernel
/-- Cell 3 at j = 2961: u = 11 + 2961*16 = 47387, B = 27294994, arrivals 74/166. -/
theorem cell3_arrivals :
    iter 74 27294994 = 1 ∧ iter 166 245654945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27294994 ↔ P 245654945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27294994 = iter 165 245654945 := by
  decide +kernel
/-- Cell 4 at j = 2961: u = 19 + 2961*32 = 94771, B = 54588178, arrivals 167/75. -/
theorem cell4_arrivals :
    iter 167 54588178 = 1 ∧ iter 75 491293601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54588178 ↔ P 491293601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 54588178 = iter 166 491293601 := by
  decide +kernel
/-- Cell 5 at j = 2961: u = 3 + 2961*64 = 189507, B = 109156114, arrivals 187/187. -/
theorem cell5_arrivals :
    iter 187 109156114 = 1 ∧ iter 187 982405025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109156114 ↔ P 982405025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 17504444. -/
theorem cell5_meet : iter 28 109156114 = iter 28 982405025 := by
  decide +kernel
/-- Cell 6 at j = 2961: u = 99 + 2961*128 = 379107, B = 218365714, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 218365714 = 1 ∧ iter 150 1965291425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218365714 ↔ P 1965291425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 18445412. -/
theorem cell6_meet : iter 21 218365714 = iter 21 1965291425 := by
  decide +kernel
/-- Cell 7 at j = 2961: u = 35 + 2961*256 = 758051, B = 436637458, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 436637458 = 1 ∧ iter 124 3929737121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436637458 ↔ P 3929737121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 65569574. -/
theorem cell7_meet : iter 17 436637458 = iter 17 3929737121 := by
  decide +kernel
/-- Cell 8 at j = 2961: u = 419 + 2961*512 = 1516451, B = 873475858, arrivals 98/163. -/
theorem cell8_arrivals :
    iter 98 873475858 = 1 ∧ iter 163 7861282721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873475858 ↔ P 7861282721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 873475858 ≠ iter k 7861282721 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2961: u = 675 + 2961*1024 = 3032739, B = 1746857746, arrivals 134/145. -/
theorem cell9_arrivals :
    iter 134 1746857746 = 1 ∧ iter 145 15721719713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1746857746 ↔ P 15721719713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1746857746 ≠ iter k 15721719713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2961: u = 163 + 2961*2048 = 6064291, B = 3493031698, arrivals 89/173. -/
theorem cell10_arrivals :
    iter 89 3493031698 = 1 ∧ iter 173 31437285281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3493031698 ↔ P 31437285281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3493031698 = iter 172 31437285281 := by
  decide +kernel
/-- Cell 11 at j = 2961: u = 1187 + 2961*4096 = 12129443, B = 6986559250, arrivals 323/166. -/
theorem cell11_arrivals :
    iter 323 6986559250 = 1 ∧ iter 166 62879033249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6986559250 ↔ P 62879033249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6986559250 ≠ iter k 62879033249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2961: u = 7331 + 2961*8192 = 24263843, B = 13975973650, arrivals 102/167. -/
theorem cell12_arrivals :
    iter 102 13975973650 = 1 ∧ iter 167 125783762849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13975973650 ↔ P 125783762849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13975973650 ≠ iter k 125783762849 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2961: u = 3235 + 2961*16384 = 48516259, B = 27945365266, arrivals 222/152. -/
theorem cell13_arrivals :
    iter 222 27945365266 = 1 ∧ iter 152 251508287393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27945365266 ↔ P 251508287393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 27945365266 = iter 221 251508287393 := by
  decide +kernel
/-- Cell 14 at j = 2961: u = 11427 + 2961*32768 = 97037475, B = 55893585682, arrivals 150/169. -/
theorem cell14_arrivals :
    iter 150 55893585682 = 1 ∧ iter 169 503042271137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55893585682 ↔ P 503042271137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55893585682 ≠ iter k 503042271137 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2961: u = 27811 + 2961*131072 = 388132003, B = 223564033810, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 223564033810 = 1 ∧ iter 225 2012076304289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223564033810 ↔ P 2012076304289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 89, value 9603542. -/
theorem cell16_meet : iter 89 223564033810 = iter 89 2012076304289 := by
  decide +kernel
/-- Cell 17 at j = 2961: u = 224419 + 2961*262144 = 776432803, B = 447225294610, arrivals 199/264. -/
theorem cell17_arrivals :
    iter 199 447225294610 = 1 ∧ iter 264 4025027651489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447225294610 ↔ P 4025027651489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 447225294610 ≠ iter k 4025027651489 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2961: u = 93347 + 2961*524288 = 1552510115, B = 894245826322, arrivals 143/200. -/
theorem cell18_arrivals :
    iter 143 894245826322 = 1 ∧ iter 200 8048212436897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894245826322 ↔ P 8048212436897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 894245826322 ≠ iter k 8048212436897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2961: u = 409824419 + 2961*452984832 = 1341697911971, B = 772817997295378, arrivals 205/251. -/
theorem cell28_arrivals :
    iter 205 772817997295378 = 1 ∧ iter 251 6955361975658401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772817997295378 ↔ P 6955361975658401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 250, value 2. -/
theorem cell28_meet : iter 250 772817997295378 = iter 250 6955361975658401 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2961: [0, 8, 9, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3411154 ≠ iter k 30700385 ∧
    iter k 873475858 ≠ iter k 7861282721 ∧
    iter k 1746857746 ≠ iter k 15721719713 ∧
    iter k 6986559250 ≠ iter k 62879033249 ∧
    iter k 13975973650 ≠ iter k 125783762849 ∧
    iter k 55893585682 ≠ iter k 503042271137 ∧
    iter k 447225294610 ≠ iter k 4025027651489 ∧
    iter k 894245826322 ≠ iter k 8048212436897 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2961
