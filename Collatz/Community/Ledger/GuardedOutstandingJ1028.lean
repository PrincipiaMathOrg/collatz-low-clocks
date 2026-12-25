set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1028.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1028, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1028 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1028.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1028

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










/-- Cell 0 at j = 1028: u = 0 + 1028*2 = 2056, B = 1184338, arrivals 125/144. -/
theorem cell0_arrivals :
    iter 125 1184338 = 1 ∧ iter 144 10659041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184338 ↔ P 10659041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1184338 ≠ iter k 10659041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1028: u = 1 + 1028*4 = 4113, B = 2369170, arrivals 126/83. -/
theorem cell1_arrivals :
    iter 126 2369170 = 1 ∧ iter 83 21322529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2369170 ↔ P 21322529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2369170 ≠ iter k 21322529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1028: u = 7 + 1028*8 = 8231, B = 4741138, arrivals 173/84. -/
theorem cell2_arrivals :
    iter 173 4741138 = 1 ∧ iter 84 42670241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4741138 ↔ P 42670241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4741138 ≠ iter k 42670241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1028: u = 11 + 1028*16 = 16459, B = 9480466, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 9480466 = 1 ∧ iter 85 85324193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9480466 ↔ P 85324193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 541163. -/
theorem cell3_meet : iter 39 9480466 = iter 39 85324193 := by
  decide +kernel
/-- Cell 4 at j = 1028: u = 19 + 1028*32 = 32915, B = 18959122, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 18959122 = 1 ∧ iter 86 170632097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18959122 ↔ P 170632097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 533828. -/
theorem cell4_meet : iter 21 18959122 = iter 21 170632097 := by
  decide +kernel
/-- Cell 5 at j = 1028: u = 3 + 1028*64 = 65795, B = 37898002, arrivals 122/87. -/
theorem cell5_arrivals :
    iter 122 37898002 = 1 ∧ iter 87 341082017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37898002 ↔ P 341082017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 37898002 ≠ iter k 341082017 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1028: u = 99 + 1028*128 = 131683, B = 75849490, arrivals 112/177. -/
theorem cell6_arrivals :
    iter 112 75849490 = 1 ∧ iter 177 682645409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75849490 ↔ P 682645409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 75849490 ≠ iter k 682645409 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1028: u = 35 + 1028*256 = 263203, B = 151605010, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 151605010 = 1 ∧ iter 140 1364445089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151605010 ↔ P 1364445089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15177620. -/
theorem cell7_meet : iter 16 151605010 = iter 16 1364445089 := by
  decide +kernel
/-- Cell 8 at j = 1028: u = 419 + 1028*512 = 526755, B = 303410962, arrivals 122/90. -/
theorem cell8_arrivals :
    iter 122 303410962 = 1 ∧ iter 90 2730698657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303410962 ↔ P 2730698657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 2. -/
theorem cell8_meet : iter 121 303410962 = iter 121 2730698657 := by
  decide +kernel
/-- Cell 9 at j = 1028: u = 675 + 1028*1024 = 1053347, B = 606727954, arrivals 180/123. -/
theorem cell9_arrivals :
    iter 180 606727954 = 1 ∧ iter 123 5460551585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606727954 ↔ P 5460551585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 606727954 ≠ iter k 5460551585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1028: u = 163 + 1028*2048 = 2105507, B = 1212772114, arrivals 108/108. -/
theorem cell10_arrivals :
    iter 108 1212772114 = 1 ∧ iter 108 10914949025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1212772114 ↔ P 10914949025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 63, value 27074. -/
theorem cell10_meet : iter 63 1212772114 = iter 63 10914949025 := by
  decide +kernel
/-- Cell 11 at j = 1028: u = 1187 + 1028*4096 = 4211875, B = 2426040082, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 2426040082 = 1 ∧ iter 109 21834360737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426040082 ↔ P 21834360737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 9118208. -/
theorem cell11_meet : iter 35 2426040082 = iter 35 21834360737 := by
  decide +kernel
/-- Cell 12 at j = 1028: u = 7331 + 1028*8192 = 8428707, B = 4854935314, arrivals 94/126. -/
theorem cell12_arrivals :
    iter 94 4854935314 = 1 ∧ iter 126 43694417825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4854935314 ↔ P 43694417825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 2. -/
theorem cell12_meet : iter 125 4854935314 = iter 125 43694417825 := by
  decide +kernel
/-- Cell 13 at j = 1028: u = 3235 + 1028*16384 = 16845987, B = 9703288594, arrivals 111/146. -/
theorem cell13_arrivals :
    iter 111 9703288594 = 1 ∧ iter 146 87329597345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9703288594 ↔ P 87329597345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9703288594 ≠ iter k 87329597345 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1028: u = 11427 + 1028*32768 = 33696931, B = 19409432338, arrivals 166/96. -/
theorem cell14_arrivals :
    iter 166 19409432338 = 1 ∧ iter 96 174684891041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19409432338 ↔ P 174684891041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 19409432338 = iter 165 174684891041 := by
  decide +kernel
/-- Cell 16 at j = 1028: u = 27811 + 1028*131072 = 134769827, B = 77627420434, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 77627420434 = 1 ∧ iter 198 698646783905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77627420434 ↔ P 698646783905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 37983269. -/
theorem cell16_meet : iter 95 77627420434 = iter 95 698646783905 := by
  decide +kernel
/-- Cell 17 at j = 1028: u = 224419 + 1028*262144 = 269708451, B = 155352067858, arrivals 199/199. -/
theorem cell17_arrivals :
    iter 199 155352067858 = 1 ∧ iter 199 1398168610721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155352067858 ↔ P 1398168610721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 98, value 117308. -/
theorem cell17_meet : iter 98 155352067858 = iter 98 1398168610721 := by
  decide +kernel
/-- Cell 18 at j = 1028: u = 93347 + 1028*524288 = 539061411, B = 310499372818, arrivals 235/235. -/
theorem cell18_arrivals :
    iter 235 310499372818 = 1 ∧ iter 235 2794494355361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310499372818 ↔ P 2794494355361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 93571247. -/
theorem cell18_meet : iter 64 310499372818 = iter 64 2794494355361 := by
  decide +kernel
/-- Cell 28 at j = 1028: u = 409824419 + 1028*452984832 = 466078231715, B = 268461061467922, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 268461061467922 = 1 ∧ iter 221 2416149553211297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268461061467922 ↔ P 2416149553211297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 134, value 3428525. -/
theorem cell28_meet : iter 134 268461061467922 = iter 134 2416149553211297 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1028: [0, 1, 2, 5, 6, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1184338 ≠ iter k 10659041 ∧
    iter k 2369170 ≠ iter k 21322529 ∧
    iter k 4741138 ≠ iter k 42670241 ∧
    iter k 37898002 ≠ iter k 341082017 ∧
    iter k 75849490 ≠ iter k 682645409 ∧
    iter k 606727954 ≠ iter k 5460551585 ∧
    iter k 9703288594 ≠ iter k 87329597345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1028
