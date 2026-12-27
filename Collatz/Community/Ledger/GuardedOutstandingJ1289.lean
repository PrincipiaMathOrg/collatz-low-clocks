set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1289.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1289, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1289 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1289.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1289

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










/-- Cell 0 at j = 1289: u = 0 + 1289*2 = 2578, B = 1485010, arrivals 108/157. -/
theorem cell0_arrivals :
    iter 108 1485010 = 1 ∧ iter 157 13365089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1485010 ↔ P 13365089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1485010 ≠ iter k 13365089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1289: u = 1 + 1289*4 = 5157, B = 2970514, arrivals 66/82. -/
theorem cell1_arrivals :
    iter 66 2970514 = 1 ∧ iter 82 26734625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2970514 ↔ P 26734625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 2970514 = iter 81 26734625 := by
  decide +kernel
/-- Cell 2 at j = 1289: u = 7 + 1289*8 = 10319, B = 5943826, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 5943826 = 1 ∧ iter 113 53494433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5943826 ↔ P 53494433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 134039. -/
theorem cell2_meet : iter 34 5943826 = iter 34 53494433 := by
  decide +kernel
/-- Cell 3 at j = 1289: u = 11 + 1289*16 = 20635, B = 11885842, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 11885842 = 1 ∧ iter 84 106972577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11885842 ↔ P 106972577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 100514. -/
theorem cell3_meet : iter 37 11885842 = iter 37 106972577 := by
  decide +kernel
/-- Cell 4 at j = 1289: u = 19 + 1289*32 = 41267, B = 23769874, arrivals 207/123. -/
theorem cell4_arrivals :
    iter 207 23769874 = 1 ∧ iter 123 213928865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23769874 ↔ P 213928865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 23769874 = iter 206 213928865 := by
  decide +kernel
/-- Cell 5 at j = 1289: u = 3 + 1289*64 = 82499, B = 47519506, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 47519506 = 1 ∧ iter 132 427675553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47519506 ↔ P 427675553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 8027972. -/
theorem cell5_meet : iter 20 47519506 = iter 20 427675553 := by
  decide +kernel
/-- Cell 6 at j = 1289: u = 99 + 1289*128 = 165091, B = 95092498, arrivals 125/133. -/
theorem cell6_arrivals :
    iter 125 95092498 = 1 ∧ iter 133 855832481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95092498 ↔ P 855832481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 95092498 = iter 132 855832481 := by
  decide +kernel
/-- Cell 7 at j = 1289: u = 35 + 1289*256 = 330019, B = 190091026, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 190091026 = 1 ∧ iter 88 1710819233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190091026 ↔ P 1710819233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 28545851. -/
theorem cell7_meet : iter 17 190091026 = iter 17 1710819233 := by
  decide +kernel
/-- Cell 8 at j = 1289: u = 419 + 1289*512 = 660387, B = 380382994, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 380382994 = 1 ∧ iter 127 3423446945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380382994 ↔ P 3423446945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 21420704. -/
theorem cell8_meet : iter 20 380382994 = iter 20 3423446945 := by
  decide +kernel
/-- Cell 9 at j = 1289: u = 675 + 1289*1024 = 1320611, B = 760672018, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 760672018 = 1 ∧ iter 128 6846048161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 760672018 ↔ P 6846048161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 21418058. -/
theorem cell9_meet : iter 21 760672018 = iter 21 6846048161 := by
  decide +kernel
/-- Cell 10 at j = 1289: u = 163 + 1289*2048 = 2640035, B = 1520660242, arrivals 167/137. -/
theorem cell10_arrivals :
    iter 167 1520660242 = 1 ∧ iter 137 13685942177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1520660242 ↔ P 13685942177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 1520660242 = iter 166 13685942177 := by
  decide +kernel
/-- Cell 11 at j = 1289: u = 1187 + 1289*4096 = 5280931, B = 3041816338, arrivals 138/260. -/
theorem cell11_arrivals :
    iter 138 3041816338 = 1 ∧ iter 260 27376347041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3041816338 ↔ P 27376347041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 259, value 2. -/
theorem cell11_meet : iter 259 3041816338 = iter 259 27376347041 := by
  decide +kernel
/-- Cell 12 at j = 1289: u = 7331 + 1289*8192 = 10566819, B = 6086487826, arrivals 77/139. -/
theorem cell12_arrivals :
    iter 77 6086487826 = 1 ∧ iter 139 54778390433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6086487826 ↔ P 54778390433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 6086487826 = iter 138 54778390433 := by
  decide +kernel
/-- Cell 13 at j = 1289: u = 3235 + 1289*16384 = 21122211, B = 12166393618, arrivals 216/159. -/
theorem cell13_arrivals :
    iter 216 12166393618 = 1 ∧ iter 159 109497542561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12166393618 ↔ P 109497542561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12166393618 ≠ iter k 109497542561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1289: u = 11427 + 1289*32768 = 42249379, B = 24335642386, arrivals 179/125. -/
theorem cell14_arrivals :
    iter 179 24335642386 = 1 ∧ iter 125 219020781473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24335642386 ↔ P 219020781473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 24335642386 = iter 178 219020781473 := by
  decide +kernel
/-- Cell 16 at j = 1289: u = 27811 + 1289*131072 = 168979619, B = 97332260626, arrivals 165/143. -/
theorem cell16_arrivals :
    iter 165 97332260626 = 1 ∧ iter 143 875990345633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97332260626 ↔ P 875990345633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 97332260626 = iter 164 875990345633 := by
  decide +kernel
/-- Cell 17 at j = 1289: u = 224419 + 1289*262144 = 338128035, B = 194761748242, arrivals 182/212. -/
theorem cell17_arrivals :
    iter 182 194761748242 = 1 ∧ iter 212 1752855734177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194761748242 ↔ P 1752855734177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 194761748242 = iter 211 1752855734177 := by
  decide +kernel
/-- Cell 18 at j = 1289: u = 93347 + 1289*524288 = 675900579, B = 389318733586, arrivals 99/126. -/
theorem cell18_arrivals :
    iter 99 389318733586 = 1 ∧ iter 126 3503868602273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389318733586 ↔ P 3503868602273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 389318733586 ≠ iter k 3503868602273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1289: u = 409824419 + 1289*452984832 = 584307272867, B = 336560989171474, arrivals 291/207. -/
theorem cell28_arrivals :
    iter 291 336560989171474 = 1 ∧ iter 207 3029048902543265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336560989171474 ↔ P 3029048902543265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 336560989171474 = iter 290 3029048902543265 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1289: [0, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1485010 ≠ iter k 13365089 ∧
    iter k 12166393618 ≠ iter k 109497542561 ∧
    iter k 389318733586 ≠ iter k 3503868602273 :=
  ⟨cell0_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1289
