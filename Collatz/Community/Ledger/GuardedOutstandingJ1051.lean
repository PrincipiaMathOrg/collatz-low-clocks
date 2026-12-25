set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1051.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1051, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1051 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1051.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1051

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










/-- Cell 0 at j = 1051: u = 0 + 1051*2 = 2102, B = 1210834, arrivals 114/190. -/
theorem cell0_arrivals :
    iter 114 1210834 = 1 ∧ iter 190 10897505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1210834 ↔ P 10897505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 189, value 2. -/
theorem cell0_meet : iter 189 1210834 = iter 189 10897505 := by
  decide +kernel
/-- Cell 1 at j = 1051: u = 1 + 1051*4 = 4205, B = 2422162, arrivals 77/172. -/
theorem cell1_arrivals :
    iter 77 2422162 = 1 ∧ iter 172 21799457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2422162 ↔ P 21799457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2422162 ≠ iter k 21799457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1051: u = 7 + 1051*8 = 8415, B = 4847122, arrivals 135/78. -/
theorem cell2_arrivals :
    iter 135 4847122 = 1 ∧ iter 78 43624097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4847122 ↔ P 43624097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4847122 ≠ iter k 43624097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1051: u = 11 + 1051*16 = 16827, B = 9692434, arrivals 117/220. -/
theorem cell3_arrivals :
    iter 117 9692434 = 1 ∧ iter 220 87231905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9692434 ↔ P 87231905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9692434 ≠ iter k 87231905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1051: u = 19 + 1051*32 = 33651, B = 19383058, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 19383058 = 1 ∧ iter 156 174447521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19383058 ↔ P 174447521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 23051. -/
theorem cell4_meet : iter 43 19383058 = iter 43 174447521 := by
  decide +kernel
/-- Cell 5 at j = 1051: u = 3 + 1051*64 = 67267, B = 38745874, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 38745874 = 1 ∧ iter 195 348712865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38745874 ↔ P 348712865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 3161. -/
theorem cell5_meet : iter 96 38745874 = iter 96 348712865 := by
  decide +kernel
/-- Cell 6 at j = 1051: u = 99 + 1051*128 = 134627, B = 77545234, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 77545234 = 1 ∧ iter 120 697907105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77545234 ↔ P 697907105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 7869197. -/
theorem cell6_meet : iter 35 77545234 = iter 35 697907105 := by
  decide +kernel
/-- Cell 7 at j = 1051: u = 35 + 1051*256 = 269091, B = 154996498, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 154996498 = 1 ∧ iter 167 1394968481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154996498 ↔ P 1394968481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 265125089. -/
theorem cell7_meet : iter 23 154996498 = iter 23 1394968481 := by
  decide +kernel
/-- Cell 8 at j = 1051: u = 419 + 1051*512 = 538531, B = 310193938, arrivals 84/114. -/
theorem cell8_arrivals :
    iter 84 310193938 = 1 ∧ iter 114 2791745441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310193938 ↔ P 2791745441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 113, value 2. -/
theorem cell8_meet : iter 113 310193938 = iter 113 2791745441 := by
  decide +kernel
/-- Cell 9 at j = 1051: u = 675 + 1051*1024 = 1076899, B = 620293906, arrivals 161/207. -/
theorem cell9_arrivals :
    iter 161 620293906 = 1 ∧ iter 207 5582645153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 620293906 ↔ P 5582645153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 620293906 = iter 206 5582645153 := by
  decide +kernel
/-- Cell 10 at j = 1051: u = 163 + 1051*2048 = 2152611, B = 1239904018, arrivals 124/154. -/
theorem cell10_arrivals :
    iter 124 1239904018 = 1 ∧ iter 154 11159136161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239904018 ↔ P 11159136161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 1239904018 = iter 153 11159136161 := by
  decide +kernel
/-- Cell 11 at j = 1051: u = 1187 + 1051*4096 = 4306083, B = 2480303890, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 2480303890 = 1 ∧ iter 209 22322735009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2480303890 ↔ P 22322735009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 33145445. -/
theorem cell11_meet : iter 30 2480303890 = iter 30 22322735009 := by
  decide +kernel
/-- Cell 12 at j = 1051: u = 7331 + 1051*8192 = 8617123, B = 4963462930, arrivals 118/145. -/
theorem cell12_arrivals :
    iter 118 4963462930 = 1 ∧ iter 145 44671166369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4963462930 ↔ P 44671166369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4963462930 ≠ iter k 44671166369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1051: u = 3235 + 1051*16384 = 17222819, B = 9920343826, arrivals 211/211. -/
theorem cell13_arrivals :
    iter 211 9920343826 = 1 ∧ iter 211 89283094433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9920343826 ↔ P 89283094433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 3317996. -/
theorem cell13_meet : iter 48 9920343826 = iter 48 89283094433 := by
  decide +kernel
/-- Cell 14 at j = 1051: u = 11427 + 1051*32768 = 34450595, B = 19843542802, arrivals 166/212. -/
theorem cell14_arrivals :
    iter 166 19843542802 = 1 ∧ iter 212 178591885217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19843542802 ↔ P 178591885217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 19843542802 = iter 211 178591885217 := by
  decide +kernel
/-- Cell 16 at j = 1051: u = 27811 + 1051*131072 = 137784483, B = 79363862290, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 79363862290 = 1 ∧ iter 168 714274760609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79363862290 ↔ P 714274760609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 157122353. -/
theorem cell16_meet : iter 28 79363862290 = iter 28 714274760609 := by
  decide +kernel
/-- Cell 17 at j = 1051: u = 224419 + 1051*262144 = 275737763, B = 158824951570, arrivals 112/112. -/
theorem cell17_arrivals :
    iter 112 158824951570 = 1 ∧ iter 112 1429424564129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158824951570 ↔ P 1429424564129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 3320075. -/
theorem cell17_meet : iter 52 158824951570 = iter 52 1429424564129 := by
  decide +kernel
/-- Cell 18 at j = 1051: u = 93347 + 1051*524288 = 551120035, B = 317445140242, arrivals 216/132. -/
theorem cell18_arrivals :
    iter 216 317445140242 = 1 ∧ iter 132 2857006262177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317445140242 ↔ P 2857006262177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 317445140242 = iter 215 2857006262177 := by
  decide +kernel
/-- Cell 28 at j = 1051: u = 409824419 + 1051*452984832 = 476496882851, B = 274462204522258, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 274462204522258 = 1 ∧ iter 213 2470159840700321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274462204522258 ↔ P 2470159840700321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 95730536. -/
theorem cell28_meet : iter 69 274462204522258 = iter 69 2470159840700321 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1051: [1, 2, 3, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2422162 ≠ iter k 21799457 ∧
    iter k 4847122 ≠ iter k 43624097 ∧
    iter k 9692434 ≠ iter k 87231905 ∧
    iter k 4963462930 ≠ iter k 44671166369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1051
