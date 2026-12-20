set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 842.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 842, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 842 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 842.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ842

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










/-- Cell 0 at j = 842: u = 0 + 842*2 = 1684, B = 970066, arrivals 131/101. -/
theorem cell0_arrivals :
    iter 131 970066 = 1 ∧ iter 101 8730593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970066 ↔ P 8730593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 970066 = iter 130 8730593 := by
  decide +kernel
/-- Cell 1 at j = 842: u = 1 + 842*4 = 3369, B = 1940626, arrivals 121/83. -/
theorem cell1_arrivals :
    iter 121 1940626 = 1 ∧ iter 83 17465633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940626 ↔ P 17465633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 1940626 = iter 120 17465633 := by
  decide +kernel
/-- Cell 2 at j = 842: u = 7 + 842*8 = 6743, B = 3884050, arrivals 122/141. -/
theorem cell2_arrivals :
    iter 122 3884050 = 1 ∧ iter 141 34956449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3884050 ↔ P 34956449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3884050 ≠ iter k 34956449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 842: u = 11 + 842*16 = 13483, B = 7766290, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 7766290 = 1 ∧ iter 104 69896609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7766290 ↔ P 69896609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 591086. -/
theorem cell3_meet : iter 37 7766290 = iter 37 69896609 := by
  decide +kernel
/-- Cell 4 at j = 842: u = 19 + 842*32 = 26963, B = 15530770, arrivals 70/154. -/
theorem cell4_arrivals :
    iter 70 15530770 = 1 ∧ iter 154 139776929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15530770 ↔ P 139776929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 15530770 = iter 153 139776929 := by
  decide +kernel
/-- Cell 5 at j = 842: u = 3 + 842*64 = 53891, B = 31041298, arrivals 182/182. -/
theorem cell5_arrivals :
    iter 182 31041298 = 1 ∧ iter 182 279371681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31041298 ↔ P 279371681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 122, value 182. -/
theorem cell5_meet : iter 122 31041298 = iter 122 279371681 := by
  decide +kernel
/-- Cell 6 at j = 842: u = 99 + 842*128 = 107875, B = 62136082, arrivals 107/145. -/
theorem cell6_arrivals :
    iter 107 62136082 = 1 ∧ iter 145 559224737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62136082 ↔ P 559224737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 62136082 = iter 144 559224737 := by
  decide +kernel
/-- Cell 7 at j = 842: u = 35 + 842*256 = 215587, B = 124178194, arrivals 100/62. -/
theorem cell7_arrivals :
    iter 100 124178194 = 1 ∧ iter 62 1117603745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124178194 ↔ P 1117603745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 99, value 2. -/
theorem cell7_meet : iter 99 124178194 = iter 99 1117603745 := by
  decide +kernel
/-- Cell 8 at j = 842: u = 419 + 842*512 = 431523, B = 248557330, arrivals 231/120. -/
theorem cell8_arrivals :
    iter 231 248557330 = 1 ∧ iter 120 2237015969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248557330 ↔ P 2237015969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 248557330 ≠ iter k 2237015969 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 842: u = 675 + 842*1024 = 862883, B = 497020690, arrivals 232/129. -/
theorem cell9_arrivals :
    iter 232 497020690 = 1 ∧ iter 129 4473186209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497020690 ↔ P 4473186209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 497020690 ≠ iter k 4473186209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 842: u = 163 + 842*2048 = 1724579, B = 993357586, arrivals 195/214. -/
theorem cell10_arrivals :
    iter 195 993357586 = 1 ∧ iter 214 8940218273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993357586 ↔ P 8940218273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 993357586 ≠ iter k 8940218273 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 842: u = 1187 + 842*4096 = 3450019, B = 1987211026, arrivals 188/93. -/
theorem cell11_arrivals :
    iter 188 1987211026 = 1 ∧ iter 93 17884899233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1987211026 ↔ P 17884899233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1987211026 ≠ iter k 17884899233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 842: u = 7331 + 842*8192 = 6904995, B = 3977277202, arrivals 151/208. -/
theorem cell12_arrivals :
    iter 151 3977277202 = 1 ∧ iter 208 35795494817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3977277202 ↔ P 35795494817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3977277202 ≠ iter k 35795494817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 842: u = 3235 + 842*16384 = 13798563, B = 7947972370, arrivals 198/106. -/
theorem cell13_arrivals :
    iter 198 7947972370 = 1 ∧ iter 106 71531751329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7947972370 ↔ P 71531751329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 7947972370 = iter 197 71531751329 := by
  decide +kernel
/-- Cell 14 at j = 842: u = 11427 + 842*32768 = 27602083, B = 15898799890, arrivals 96/218. -/
theorem cell14_arrivals :
    iter 96 15898799890 = 1 ∧ iter 218 143089199009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15898799890 ↔ P 143089199009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 15898799890 = iter 217 143089199009 := by
  decide +kernel
/-- Cell 16 at j = 842: u = 27811 + 842*131072 = 110390435, B = 63584890642, arrivals 193/163. -/
theorem cell16_arrivals :
    iter 193 63584890642 = 1 ∧ iter 163 572264015777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63584890642 ↔ P 572264015777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 63584890642 = iter 192 572264015777 := by
  decide +kernel
/-- Cell 17 at j = 842: u = 224419 + 842*262144 = 220949667, B = 127267008274, arrivals 132/259. -/
theorem cell17_arrivals :
    iter 132 127267008274 = 1 ∧ iter 259 1145403074465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127267008274 ↔ P 1145403074465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 127267008274 ≠ iter k 1145403074465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 842: u = 93347 + 842*524288 = 441543843, B = 254329253650, arrivals 195/260. -/
theorem cell18_arrivals :
    iter 195 254329253650 = 1 ∧ iter 260 2288963282849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254329253650 ↔ P 2288963282849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 254329253650 ≠ iter k 2288963282849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 842: u = 409824419 + 842*452984832 = 381823052963, B = 219930078506770, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 219930078506770 = 1 ∧ iter 170 1979370706560929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219930078506770 ↔ P 1979370706560929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 3854. -/
theorem cell28_meet : iter 134 219930078506770 = iter 134 1979370706560929 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 842: [2, 8, 9, 10, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3884050 ≠ iter k 34956449 ∧
    iter k 248557330 ≠ iter k 2237015969 ∧
    iter k 497020690 ≠ iter k 4473186209 ∧
    iter k 993357586 ≠ iter k 8940218273 ∧
    iter k 1987211026 ≠ iter k 17884899233 ∧
    iter k 3977277202 ≠ iter k 35795494817 ∧
    iter k 127267008274 ≠ iter k 1145403074465 ∧
    iter k 254329253650 ≠ iter k 2288963282849 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ842
