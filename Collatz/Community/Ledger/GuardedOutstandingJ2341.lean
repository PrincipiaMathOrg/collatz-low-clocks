set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2341.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2341, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2341 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2341.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2341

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










/-- Cell 0 at j = 2341: u = 0 + 2341*2 = 4682, B = 2696914, arrivals 61/180. -/
theorem cell0_arrivals :
    iter 61 2696914 = 1 ∧ iter 180 24272225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2696914 ↔ P 24272225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2696914 ≠ iter k 24272225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2341: u = 1 + 2341*4 = 9365, B = 5394322, arrivals 78/62. -/
theorem cell1_arrivals :
    iter 78 5394322 = 1 ∧ iter 62 48548897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5394322 ↔ P 48548897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 2. -/
theorem cell1_meet : iter 77 5394322 = iter 77 48548897 := by
  decide +kernel
/-- Cell 2 at j = 2341: u = 7 + 2341*8 = 18735, B = 10791442, arrivals 79/152. -/
theorem cell2_arrivals :
    iter 79 10791442 = 1 ∧ iter 152 97122977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10791442 ↔ P 97122977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10791442 ≠ iter k 97122977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2341: u = 11 + 2341*16 = 37467, B = 21581074, arrivals 80/164. -/
theorem cell3_arrivals :
    iter 80 21581074 = 1 ∧ iter 164 194229665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21581074 ↔ P 194229665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 21581074 = iter 163 194229665 := by
  decide +kernel
/-- Cell 4 at j = 2341: u = 19 + 2341*32 = 74931, B = 43160338, arrivals 97/165. -/
theorem cell4_arrivals :
    iter 97 43160338 = 1 ∧ iter 165 388443041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43160338 ↔ P 388443041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 43160338 = iter 164 388443041 := by
  decide +kernel
/-- Cell 5 at j = 2341: u = 3 + 2341*64 = 149827, B = 86300434, arrivals 82/239. -/
theorem cell5_arrivals :
    iter 82 86300434 = 1 ∧ iter 239 776703905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86300434 ↔ P 776703905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 86300434 ≠ iter k 776703905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2341: u = 99 + 2341*128 = 299747, B = 172654354, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 172654354 = 1 ∧ iter 167 1553889185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172654354 ↔ P 1553889185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 32814362. -/
theorem cell6_meet : iter 23 172654354 = iter 23 1553889185 := by
  decide +kernel
/-- Cell 7 at j = 2341: u = 35 + 2341*256 = 599331, B = 345214738, arrivals 176/68. -/
theorem cell7_arrivals :
    iter 176 345214738 = 1 ∧ iter 68 3106932641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345214738 ↔ P 3106932641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 345214738 = iter 175 3106932641 := by
  decide +kernel
/-- Cell 8 at j = 2341: u = 419 + 2341*512 = 1199011, B = 690630418, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 690630418 = 1 ∧ iter 158 6215673761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690630418 ↔ P 6215673761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 21876653. -/
theorem cell8_meet : iter 24 690630418 = iter 24 6215673761 := by
  decide +kernel
/-- Cell 9 at j = 2341: u = 675 + 2341*1024 = 2397859, B = 1381166866, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1381166866 = 1 ∧ iter 170 12430501793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1381166866 ↔ P 12430501793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 4614293. -/
theorem cell9_meet : iter 32 1381166866 = iter 32 12430501793 := by
  decide +kernel
/-- Cell 10 at j = 2341: u = 163 + 2341*2048 = 4794531, B = 2761649938, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 2761649938 = 1 ∧ iter 103 24854849441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2761649938 ↔ P 24854849441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 173189. -/
theorem cell10_meet : iter 52 2761649938 = iter 52 24854849441 := by
  decide +kernel
/-- Cell 11 at j = 2341: u = 1187 + 2341*4096 = 9589923, B = 5523795730, arrivals 245/245. -/
theorem cell11_arrivals :
    iter 245 5523795730 = 1 ∧ iter 245 49714161569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5523795730 ↔ P 49714161569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 99, value 56315. -/
theorem cell11_meet : iter 99 5523795730 = iter 99 49714161569 := by
  decide +kernel
/-- Cell 12 at j = 2341: u = 7331 + 2341*8192 = 19184803, B = 11050446610, arrivals 154/173. -/
theorem cell12_arrivals :
    iter 154 11050446610 = 1 ∧ iter 173 99454019489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11050446610 ↔ P 99454019489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11050446610 ≠ iter k 99454019489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2341: u = 3235 + 2341*16384 = 38358179, B = 22094311186, arrivals 193/155. -/
theorem cell13_arrivals :
    iter 193 22094311186 = 1 ∧ iter 155 198848800673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22094311186 ↔ P 198848800673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 22094311186 = iter 192 198848800673 := by
  decide +kernel
/-- Cell 14 at j = 2341: u = 11427 + 2341*32768 = 76721315, B = 44191477522, arrivals 107/175. -/
theorem cell14_arrivals :
    iter 107 44191477522 = 1 ∧ iter 175 397723297697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44191477522 ↔ P 397723297697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 174, value 2. -/
theorem cell14_meet : iter 174 44191477522 = iter 174 397723297697 := by
  decide +kernel
/-- Cell 16 at j = 2341: u = 27811 + 2341*131072 = 306867363, B = 176755601170, arrivals 109/112. -/
theorem cell16_arrivals :
    iter 109 176755601170 = 1 ∧ iter 112 1590800410529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176755601170 ↔ P 1590800410529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 176755601170 ≠ iter k 1590800410529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2341: u = 224419 + 2341*262144 = 613903523, B = 353608429330, arrivals 121/148. -/
theorem cell17_arrivals :
    iter 121 353608429330 = 1 ∧ iter 148 3182475863969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353608429330 ↔ P 3182475863969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 353608429330 ≠ iter k 3182475863969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2341: u = 93347 + 2341*524288 = 1227451555, B = 707012095762, arrivals 252/233. -/
theorem cell18_arrivals :
    iter 252 707012095762 = 1 ∧ iter 233 6363108861857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707012095762 ↔ P 6363108861857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 707012095762 ≠ iter k 6363108861857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2341: u = 409824419 + 2341*452984832 = 1060847316131, B = 611048054091538, arrivals 184/238. -/
theorem cell28_arrivals :
    iter 184 611048054091538 = 1 ∧ iter 238 5499432486823841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611048054091538 ↔ P 5499432486823841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 611048054091538 = iter 237 5499432486823841 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2341: [0, 2, 5, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2696914 ≠ iter k 24272225 ∧
    iter k 10791442 ≠ iter k 97122977 ∧
    iter k 86300434 ≠ iter k 776703905 ∧
    iter k 11050446610 ≠ iter k 99454019489 ∧
    iter k 176755601170 ≠ iter k 1590800410529 ∧
    iter k 353608429330 ≠ iter k 3182475863969 ∧
    iter k 707012095762 ≠ iter k 6363108861857 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2341
