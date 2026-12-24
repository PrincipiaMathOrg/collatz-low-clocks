set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1194.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1194, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1194 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1194.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1194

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










/-- Cell 0 at j = 1194: u = 0 + 1194*2 = 2388, B = 1375570, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 1375570 = 1 ∧ iter 111 12380129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1375570 ↔ P 12380129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 38. -/
theorem cell0_meet : iter 96 1375570 = iter 96 12380129 := by
  decide +kernel
/-- Cell 1 at j = 1194: u = 1 + 1194*4 = 4777, B = 2751634, arrivals 74/112. -/
theorem cell1_arrivals :
    iter 74 2751634 = 1 ∧ iter 112 24764705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2751634 ↔ P 24764705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2751634 = iter 111 24764705 := by
  decide +kernel
/-- Cell 2 at j = 1194: u = 7 + 1194*8 = 9559, B = 5506066, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 5506066 = 1 ∧ iter 113 49554593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5506066 ↔ P 49554593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 26912. -/
theorem cell2_meet : iter 79 5506066 = iter 79 49554593 := by
  decide +kernel
/-- Cell 3 at j = 1194: u = 11 + 1194*16 = 19115, B = 11010322, arrivals 133/114. -/
theorem cell3_arrivals :
    iter 133 11010322 = 1 ∧ iter 114 99092897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11010322 ↔ P 99092897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11010322 ≠ iter k 99092897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1194: u = 19 + 1194*32 = 38227, B = 22018834, arrivals 134/115. -/
theorem cell4_arrivals :
    iter 134 22018834 = 1 ∧ iter 115 198169505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22018834 ↔ P 198169505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22018834 ≠ iter k 198169505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1194: u = 3 + 1194*64 = 76419, B = 44017426, arrivals 116/154. -/
theorem cell5_arrivals :
    iter 116 44017426 = 1 ∧ iter 154 396156833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44017426 ↔ P 396156833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 44017426 = iter 153 396156833 := by
  decide +kernel
/-- Cell 6 at j = 1194: u = 99 + 1194*128 = 152931, B = 88088338, arrivals 120/109. -/
theorem cell6_arrivals :
    iter 120 88088338 = 1 ∧ iter 109 792795041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88088338 ↔ P 792795041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88088338 ≠ iter k 792795041 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1194: u = 35 + 1194*256 = 305699, B = 176082706, arrivals 202/80. -/
theorem cell7_arrivals :
    iter 202 176082706 = 1 ∧ iter 80 1584744353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176082706 ↔ P 1584744353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 201, value 2. -/
theorem cell7_meet : iter 201 176082706 = iter 201 1584744353 := by
  decide +kernel
/-- Cell 8 at j = 1194: u = 419 + 1194*512 = 611747, B = 352366354, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 352366354 = 1 ∧ iter 184 3171297185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352366354 ↔ P 3171297185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 89293448. -/
theorem cell8_meet : iter 21 352366354 = iter 21 3171297185 := by
  decide +kernel
/-- Cell 9 at j = 1194: u = 675 + 1194*1024 = 1223331, B = 704638738, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 704638738 = 1 ∧ iter 139 6341748641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704638738 ↔ P 6341748641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 1986275. -/
theorem cell9_meet : iter 37 704638738 = iter 37 6341748641 := by
  decide +kernel
/-- Cell 10 at j = 1194: u = 163 + 1194*2048 = 2445475, B = 1408593682, arrivals 205/121. -/
theorem cell10_arrivals :
    iter 205 1408593682 = 1 ∧ iter 121 12677343137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408593682 ↔ P 12677343137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 1408593682 = iter 204 12677343137 := by
  decide +kernel
/-- Cell 11 at j = 1194: u = 1187 + 1194*4096 = 4891811, B = 2817683218, arrivals 122/152. -/
theorem cell11_arrivals :
    iter 122 2817683218 = 1 ∧ iter 152 25359148961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2817683218 ↔ P 25359148961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 2817683218 = iter 151 25359148961 := by
  decide +kernel
/-- Cell 12 at j = 1194: u = 7331 + 1194*8192 = 9788579, B = 5638221586, arrivals 123/199. -/
theorem cell12_arrivals :
    iter 123 5638221586 = 1 ∧ iter 199 50743994273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5638221586 ↔ P 50743994273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 5638221586 = iter 198 50743994273 := by
  decide +kernel
/-- Cell 13 at j = 1194: u = 3235 + 1194*16384 = 19565731, B = 11269861138, arrivals 154/124. -/
theorem cell13_arrivals :
    iter 154 11269861138 = 1 ∧ iter 124 101428750241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11269861138 ↔ P 101428750241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 11269861138 = iter 153 101428750241 := by
  decide +kernel
/-- Cell 14 at j = 1194: u = 11427 + 1194*32768 = 39136419, B = 22542577426, arrivals 125/228. -/
theorem cell14_arrivals :
    iter 125 22542577426 = 1 ∧ iter 228 202883196833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22542577426 ↔ P 202883196833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22542577426 ≠ iter k 202883196833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1194: u = 27811 + 1194*131072 = 156527779, B = 90160000786, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 90160000786 = 1 ∧ iter 127 811440007073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90160000786 ↔ P 811440007073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 6701168. -/
theorem cell16_meet : iter 47 90160000786 = iter 47 811440007073 := by
  decide +kernel
/-- Cell 17 at j = 1194: u = 224419 + 1194*262144 = 313224355, B = 180417228562, arrivals 109/109. -/
theorem cell17_arrivals :
    iter 109 180417228562 = 1 ∧ iter 109 1623755057057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180417228562 ↔ P 1623755057057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 283178. -/
theorem cell17_meet : iter 70 180417228562 = iter 70 1623755057057 := by
  decide +kernel
/-- Cell 18 at j = 1194: u = 93347 + 1194*524288 = 626093219, B = 360629694226, arrivals 178/232. -/
theorem cell18_arrivals :
    iter 178 360629694226 = 1 ∧ iter 232 3245667248033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360629694226 ↔ P 3245667248033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 360629694226 = iter 231 3245667248033 := by
  decide +kernel
/-- Cell 28 at j = 1194: u = 409824419 + 1194*452984832 = 541273713827, B = 311773659164434, arrivals 210/218. -/
theorem cell28_arrivals :
    iter 210 311773659164434 = 1 ∧ iter 218 2805962932479905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311773659164434 ↔ P 2805962932479905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 217, value 2. -/
theorem cell28_meet : iter 217 311773659164434 = iter 217 2805962932479905 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1194: [3, 4, 6, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11010322 ≠ iter k 99092897 ∧
    iter k 22018834 ≠ iter k 198169505 ∧
    iter k 88088338 ≠ iter k 792795041 ∧
    iter k 22542577426 ≠ iter k 202883196833 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1194
