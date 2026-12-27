set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 183.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 183, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 183 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 183.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ183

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










/-- Cell 0 at j = 183: u = 0 + 183*2 = 366, B = 210898, arrivals 105/70. -/
theorem cell0_arrivals :
    iter 105 210898 = 1 ∧ iter 70 1898081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210898 ↔ P 1898081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 210898 ≠ iter k 1898081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 183: u = 1 + 183*4 = 733, B = 422290, arrivals 160/87. -/
theorem cell1_arrivals :
    iter 160 422290 = 1 ∧ iter 87 3800609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422290 ↔ P 3800609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 422290 ≠ iter k 3800609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 183: u = 7 + 183*8 = 1471, B = 847378, arrivals 142/104. -/
theorem cell2_arrivals :
    iter 142 847378 = 1 ∧ iter 104 7626401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847378 ↔ P 7626401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 847378 = iter 141 7626401 := by
  decide +kernel
/-- Cell 3 at j = 183: u = 11 + 183*16 = 2939, B = 1692946, arrivals 89/73. -/
theorem cell3_arrivals :
    iter 89 1692946 = 1 ∧ iter 73 15236513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692946 ↔ P 15236513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 2. -/
theorem cell3_meet : iter 88 1692946 = iter 88 15236513 := by
  decide +kernel
/-- Cell 4 at j = 183: u = 19 + 183*32 = 5875, B = 3384082, arrivals 74/90. -/
theorem cell4_arrivals :
    iter 74 3384082 = 1 ∧ iter 90 30456737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3384082 ↔ P 30456737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 2. -/
theorem cell4_meet : iter 89 3384082 = iter 89 30456737 := by
  decide +kernel
/-- Cell 5 at j = 183: u = 3 + 183*64 = 11715, B = 6747922, arrivals 183/145. -/
theorem cell5_arrivals :
    iter 183 6747922 = 1 ∧ iter 145 60731297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6747922 ↔ P 60731297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 6747922 = iter 182 60731297 := by
  decide +kernel
/-- Cell 6 at j = 183: u = 99 + 183*128 = 23523, B = 13549330, arrivals 138/192. -/
theorem cell6_arrivals :
    iter 138 13549330 = 1 ∧ iter 192 121943969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13549330 ↔ P 121943969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 13549330 = iter 191 121943969 := by
  decide +kernel
/-- Cell 7 at j = 183: u = 35 + 183*256 = 46883, B = 27004690, arrivals 77/82. -/
theorem cell7_arrivals :
    iter 77 27004690 = 1 ∧ iter 82 243042209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27004690 ↔ P 243042209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 27004690 ≠ iter k 243042209 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 183: u = 419 + 183*512 = 94115, B = 54210322, arrivals 167/110. -/
theorem cell8_arrivals :
    iter 167 54210322 = 1 ∧ iter 110 487892897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54210322 ↔ P 487892897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 54210322 ≠ iter k 487892897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 183: u = 675 + 183*1024 = 188067, B = 108326674, arrivals 111/168. -/
theorem cell9_arrivals :
    iter 111 108326674 = 1 ∧ iter 168 974940065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108326674 ↔ P 974940065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 108326674 ≠ iter k 974940065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 183: u = 163 + 183*2048 = 374947, B = 215969554, arrivals 112/169. -/
theorem cell10_arrivals :
    iter 112 215969554 = 1 ∧ iter 169 1943725985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215969554 ↔ P 1943725985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 215969554 ≠ iter k 1943725985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 183: u = 1187 + 183*4096 = 750755, B = 432434962, arrivals 162/151. -/
theorem cell11_arrivals :
    iter 162 432434962 = 1 ∧ iter 151 3891914657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432434962 ↔ P 3891914657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 432434962 ≠ iter k 3891914657 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 183: u = 7331 + 183*8192 = 1506467, B = 867725074, arrivals 114/182. -/
theorem cell12_arrivals :
    iter 114 867725074 = 1 ∧ iter 182 7809525665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867725074 ↔ P 7809525665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 867725074 = iter 181 7809525665 := by
  decide +kernel
/-- Cell 13 at j = 183: u = 3235 + 183*16384 = 3001507, B = 1728868114, arrivals 107/167. -/
theorem cell13_arrivals :
    iter 107 1728868114 = 1 ∧ iter 167 15559813025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1728868114 ↔ P 15559813025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 1728868114 = iter 166 15559813025 := by
  decide +kernel
/-- Cell 14 at j = 183: u = 11427 + 183*32768 = 6007971, B = 3460591378, arrivals 173/173. -/
theorem cell14_arrivals :
    iter 173 3460591378 = 1 ∧ iter 173 31145322401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3460591378 ↔ P 31145322401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 52, value 17578658. -/
theorem cell14_meet : iter 52 3460591378 = iter 52 31145322401 := by
  decide +kernel
/-- Cell 16 at j = 183: u = 27811 + 183*131072 = 24013987, B = 13832056594, arrivals 194/213. -/
theorem cell16_arrivals :
    iter 194 13832056594 = 1 ∧ iter 213 124488509345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13832056594 ↔ P 124488509345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13832056594 ≠ iter k 124488509345 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 183: u = 224419 + 183*262144 = 48196771, B = 27761340178, arrivals 176/176. -/
theorem cell17_arrivals :
    iter 176 27761340178 = 1 ∧ iter 176 249852061601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27761340178 ↔ P 249852061601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 47. -/
theorem cell17_meet : iter 110 27761340178 = iter 110 249852061601 := by
  decide +kernel
/-- Cell 18 at j = 183: u = 93347 + 183*524288 = 96038051, B = 55317917458, arrivals 142/215. -/
theorem cell18_arrivals :
    iter 142 55317917458 = 1 ∧ iter 215 497861257121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55317917458 ↔ P 497861257121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 55317917458 ≠ iter k 497861257121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 183: u = 409824419 + 183*452984832 = 83306048675, B = 47984284036882, arrivals 209/209. -/
theorem cell28_arrivals :
    iter 209 47984284036882 = 1 ∧ iter 209 431858556331937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47984284036882 ↔ P 431858556331937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 4226898179. -/
theorem cell28_meet : iter 42 47984284036882 = iter 42 431858556331937 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 183: [0, 1, 7, 8, 9, 10, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 210898 ≠ iter k 1898081 ∧
    iter k 422290 ≠ iter k 3800609 ∧
    iter k 27004690 ≠ iter k 243042209 ∧
    iter k 54210322 ≠ iter k 487892897 ∧
    iter k 108326674 ≠ iter k 974940065 ∧
    iter k 215969554 ≠ iter k 1943725985 ∧
    iter k 432434962 ≠ iter k 3891914657 ∧
    iter k 13832056594 ≠ iter k 124488509345 ∧
    iter k 55317917458 ≠ iter k 497861257121 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ183
