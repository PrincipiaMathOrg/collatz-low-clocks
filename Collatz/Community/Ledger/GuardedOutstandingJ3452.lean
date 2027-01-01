set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3452.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3452, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3452 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3452.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3452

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










/-- Cell 0 at j = 3452: u = 0 + 3452*2 = 6904, B = 3976786, arrivals 103/149. -/
theorem cell0_arrivals :
    iter 103 3976786 = 1 ∧ iter 149 35791073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3976786 ↔ P 35791073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 3976786 = iter 148 35791073 := by
  decide +kernel
/-- Cell 1 at j = 3452: u = 1 + 3452*4 = 13809, B = 7954066, arrivals 123/85. -/
theorem cell1_arrivals :
    iter 123 7954066 = 1 ∧ iter 85 71586593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7954066 ↔ P 71586593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7954066 = iter 122 71586593 := by
  decide +kernel
/-- Cell 2 at j = 3452: u = 7 + 3452*8 = 27623, B = 15910930, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15910930 = 1 ∧ iter 86 143198369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15910930 ↔ P 143198369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 1701002. -/
theorem cell2_meet : iter 27 15910930 = iter 27 143198369 := by
  decide +kernel
/-- Cell 3 at j = 3452: u = 11 + 3452*16 = 55243, B = 31820050, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 31820050 = 1 ∧ iter 114 286380449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31820050 ↔ P 286380449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 42, value 681131. -/
theorem cell3_meet : iter 42 31820050 = iter 42 286380449 := by
  decide +kernel
/-- Cell 4 at j = 3452: u = 19 + 3452*32 = 110483, B = 63638290, arrivals 88/183. -/
theorem cell4_arrivals :
    iter 88 63638290 = 1 ∧ iter 183 572744609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63638290 ↔ P 572744609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63638290 ≠ iter k 572744609 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3452: u = 3 + 3452*64 = 220931, B = 127256338, arrivals 154/108. -/
theorem cell5_arrivals :
    iter 154 127256338 = 1 ∧ iter 108 1145307041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127256338 ↔ P 1145307041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 127256338 = iter 153 1145307041 := by
  decide +kernel
/-- Cell 6 at j = 3452: u = 99 + 3452*128 = 441955, B = 254566162, arrivals 109/90. -/
theorem cell6_arrivals :
    iter 109 254566162 = 1 ∧ iter 90 2291095457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254566162 ↔ P 2291095457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 254566162 ≠ iter k 2291095457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3452: u = 35 + 3452*256 = 883747, B = 509038354, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 509038354 = 1 ∧ iter 118 4581345185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509038354 ↔ P 4581345185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50961314. -/
theorem cell7_meet : iter 16 509038354 = iter 16 4581345185 := by
  decide +kernel
/-- Cell 8 at j = 3452: u = 419 + 3452*512 = 1767843, B = 1018277650, arrivals 92/92. -/
theorem cell8_arrivals :
    iter 92 1018277650 = 1 ∧ iter 92 9164498849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018277650 ↔ P 9164498849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 8063831. -/
theorem cell8_meet : iter 26 1018277650 = iter 26 9164498849 := by
  decide +kernel
/-- Cell 9 at j = 3452: u = 675 + 3452*1024 = 3535523, B = 2036461330, arrivals 112/204. -/
theorem cell9_arrivals :
    iter 112 2036461330 = 1 ∧ iter 204 18328151969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2036461330 ↔ P 18328151969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 203, value 2. -/
theorem cell9_meet : iter 203 2036461330 = iter 203 18328151969 := by
  decide +kernel
/-- Cell 10 at j = 3452: u = 163 + 3452*2048 = 7069859, B = 4072238866, arrivals 113/281. -/
theorem cell10_arrivals :
    iter 113 4072238866 = 1 ∧ iter 281 36650149793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4072238866 ↔ P 36650149793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 280, value 2. -/
theorem cell10_meet : iter 280 4072238866 = iter 280 36650149793 := by
  decide +kernel
/-- Cell 11 at j = 3452: u = 1187 + 3452*4096 = 14140579, B = 8144973586, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8144973586 = 1 ∧ iter 122 73304762273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8144973586 ↔ P 73304762273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 96751145. -/
theorem cell11_meet : iter 27 8144973586 = iter 27 73304762273 := by
  decide +kernel
/-- Cell 12 at j = 3452: u = 7331 + 3452*8192 = 28286115, B = 16292802322, arrivals 180/245. -/
theorem cell12_arrivals :
    iter 180 16292802322 = 1 ∧ iter 245 146635220897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16292802322 ↔ P 146635220897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16292802322 ≠ iter k 146635220897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3452: u = 3235 + 3452*16384 = 56560803, B = 32579022610, arrivals 200/265. -/
theorem cell13_arrivals :
    iter 200 32579022610 = 1 ∧ iter 265 293211203489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32579022610 ↔ P 293211203489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32579022610 ≠ iter k 293211203489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3452: u = 11427 + 3452*32768 = 113126563, B = 65160900370, arrivals 98/98. -/
theorem cell14_arrivals :
    iter 98 65160900370 = 1 ∧ iter 98 586448103329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65160900370 ↔ P 586448103329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 83, value 38. -/
theorem cell14_meet : iter 83 65160900370 = iter 83 586448103329 := by
  decide +kernel
/-- Cell 16 at j = 3452: u = 27811 + 3452*131072 = 452488355, B = 260633292562, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 260633292562 = 1 ∧ iter 165 2345699633057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260633292562 ↔ P 2345699633057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 2092137383. -/
theorem cell16_meet : iter 45 260633292562 = iter 45 2345699633057 := by
  decide +kernel
/-- Cell 17 at j = 3452: u = 224419 + 3452*262144 = 905145507, B = 521363812114, arrivals 204/223. -/
theorem cell17_arrivals :
    iter 204 521363812114 = 1 ∧ iter 223 4692274309025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521363812114 ↔ P 4692274309025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 521363812114 ≠ iter k 4692274309025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3452: u = 93347 + 3452*524288 = 1809935523, B = 1042522861330, arrivals 251/197. -/
theorem cell18_arrivals :
    iter 251 1042522861330 = 1 ∧ iter 197 9382705751969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042522861330 ↔ P 9382705751969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1042522861330 = iter 250 9382705751969 := by
  decide +kernel
/-- Cell 28 at j = 3452: u = 409824419 + 3452*452984832 = 1564113464483, B = 900929355542290, arrivals 229/229. -/
theorem cell28_arrivals :
    iter 229 900929355542290 = 1 ∧ iter 229 8108364199880609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900929355542290 ↔ P 8108364199880609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 535694611583. -/
theorem cell28_meet : iter 44 900929355542290 = iter 44 8108364199880609 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3452: [4, 6, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 63638290 ≠ iter k 572744609 ∧
    iter k 254566162 ≠ iter k 2291095457 ∧
    iter k 16292802322 ≠ iter k 146635220897 ∧
    iter k 32579022610 ≠ iter k 293211203489 ∧
    iter k 521363812114 ≠ iter k 4692274309025 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3452
