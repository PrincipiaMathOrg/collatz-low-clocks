set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1452.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1452, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1452 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1452.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1452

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










/-- Cell 0 at j = 1452: u = 0 + 1452*2 = 2904, B = 1672786, arrivals 105/200. -/
theorem cell0_arrivals :
    iter 105 1672786 = 1 ∧ iter 200 15055073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1672786 ↔ P 15055073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1672786 ≠ iter k 15055073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1452: u = 1 + 1452*4 = 5809, B = 3346066, arrivals 109/106. -/
theorem cell1_arrivals :
    iter 109 3346066 = 1 ∧ iter 106 30114593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3346066 ↔ P 30114593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3346066 ≠ iter k 30114593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1452: u = 7 + 1452*8 = 11623, B = 6694930, arrivals 80/137. -/
theorem cell2_arrivals :
    iter 80 6694930 = 1 ∧ iter 137 60254369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6694930 ↔ P 60254369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6694930 ≠ iter k 60254369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1452: u = 11 + 1452*16 = 23243, B = 13388050, arrivals 111/184. -/
theorem cell3_arrivals :
    iter 111 13388050 = 1 ∧ iter 184 120492449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13388050 ↔ P 120492449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13388050 ≠ iter k 120492449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1452: u = 19 + 1452*32 = 46483, B = 26774290, arrivals 109/93. -/
theorem cell4_arrivals :
    iter 109 26774290 = 1 ∧ iter 93 240968609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26774290 ↔ P 240968609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 26774290 = iter 108 240968609 := by
  decide +kernel
/-- Cell 5 at j = 1452: u = 3 + 1452*64 = 92931, B = 53528338, arrivals 170/113. -/
theorem cell5_arrivals :
    iter 170 53528338 = 1 ∧ iter 113 481755041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53528338 ↔ P 481755041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 53528338 ≠ iter k 481755041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1452: u = 99 + 1452*128 = 185955, B = 107110162, arrivals 141/141. -/
theorem cell6_arrivals :
    iter 141 107110162 = 1 ∧ iter 141 963991457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107110162 ↔ P 963991457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 50, value 8957. -/
theorem cell6_meet : iter 50 107110162 = iter 50 963991457 := by
  decide +kernel
/-- Cell 7 at j = 1452: u = 35 + 1452*256 = 371747, B = 214126354, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 214126354 = 1 ∧ iter 142 1927137185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214126354 ↔ P 1927137185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21436814. -/
theorem cell7_meet : iter 16 214126354 = iter 16 1927137185 := by
  decide +kernel
/-- Cell 8 at j = 1452: u = 419 + 1452*512 = 743843, B = 428453650, arrivals 132/143. -/
theorem cell8_arrivals :
    iter 132 428453650 = 1 ∧ iter 143 3856082849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428453650 ↔ P 3856082849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 428453650 ≠ iter k 3856082849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1452: u = 675 + 1452*1024 = 1487523, B = 856813330, arrivals 190/190. -/
theorem cell9_arrivals :
    iter 190 856813330 = 1 ∧ iter 190 7711319969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 856813330 ↔ P 7711319969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 120899. -/
theorem cell9_meet : iter 54 856813330 = iter 54 7711319969 := by
  decide +kernel
/-- Cell 10 at j = 1452: u = 163 + 1452*2048 = 2973859, B = 1712942866, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 1712942866 = 1 ∧ iter 145 15416485793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1712942866 ↔ P 15416485793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 56585. -/
theorem cell10_meet : iter 45 1712942866 = iter 45 15416485793 := by
  decide +kernel
/-- Cell 11 at j = 1452: u = 1187 + 1452*4096 = 5948579, B = 3426381586, arrivals 173/146. -/
theorem cell11_arrivals :
    iter 173 3426381586 = 1 ∧ iter 146 30837434273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3426381586 ↔ P 30837434273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3426381586 ≠ iter k 30837434273 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1452: u = 7331 + 1452*8192 = 11902115, B = 6855618322, arrivals 147/174. -/
theorem cell12_arrivals :
    iter 147 6855618322 = 1 ∧ iter 174 61700564897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6855618322 ↔ P 61700564897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6855618322 ≠ iter k 61700564897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1452: u = 3235 + 1452*16384 = 23792803, B = 13704654610, arrivals 137/202. -/
theorem cell13_arrivals :
    iter 137 13704654610 = 1 ∧ iter 202 123341891489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13704654610 ↔ P 123341891489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13704654610 ≠ iter k 123341891489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1452: u = 11427 + 1452*32768 = 47590563, B = 27412164370, arrivals 138/122. -/
theorem cell14_arrivals :
    iter 138 27412164370 = 1 ∧ iter 122 246709479329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27412164370 ↔ P 246709479329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 2. -/
theorem cell14_meet : iter 137 27412164370 = iter 137 246709479329 := by
  decide +kernel
/-- Cell 16 at j = 1452: u = 27811 + 1452*131072 = 190344355, B = 109638348562, arrivals 143/235. -/
theorem cell16_arrivals :
    iter 143 109638348562 = 1 ∧ iter 235 986745137057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109638348562 ↔ P 986745137057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 234, value 2. -/
theorem cell16_meet : iter 234 109638348562 = iter 234 986745137057 := by
  decide +kernel
/-- Cell 17 at j = 1452: u = 224419 + 1452*262144 = 380857507, B = 219373924114, arrivals 179/190. -/
theorem cell17_arrivals :
    iter 179 219373924114 = 1 ∧ iter 190 1974365317025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219373924114 ↔ P 1974365317025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 219373924114 ≠ iter k 1974365317025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1452: u = 93347 + 1452*524288 = 761359523, B = 438543085330, arrivals 126/191. -/
theorem cell18_arrivals :
    iter 126 438543085330 = 1 ∧ iter 191 3946887767969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438543085330 ↔ P 3946887767969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 438543085330 ≠ iter k 3946887767969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1452: u = 409824419 + 1452*452984832 = 658143800483, B = 379090829078290, arrivals 261/185. -/
theorem cell28_arrivals :
    iter 261 379090829078290 = 1 ∧ iter 185 3411817461704609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379090829078290 ↔ P 3411817461704609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 379090829078290 = iter 260 3411817461704609 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1452: [0, 1, 2, 3, 5, 8, 11, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1672786 ≠ iter k 15055073 ∧
    iter k 3346066 ≠ iter k 30114593 ∧
    iter k 6694930 ≠ iter k 60254369 ∧
    iter k 13388050 ≠ iter k 120492449 ∧
    iter k 53528338 ≠ iter k 481755041 ∧
    iter k 428453650 ≠ iter k 3856082849 ∧
    iter k 3426381586 ≠ iter k 30837434273 ∧
    iter k 6855618322 ≠ iter k 61700564897 ∧
    iter k 13704654610 ≠ iter k 123341891489 ∧
    iter k 219373924114 ≠ iter k 1974365317025 ∧
    iter k 438543085330 ≠ iter k 3946887767969 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1452
