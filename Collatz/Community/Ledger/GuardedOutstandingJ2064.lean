set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2064.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2064, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2064 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2064.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2064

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










/-- Cell 0 at j = 2064: u = 0 + 2064*2 = 4128, B = 2377810, arrivals 53/107. -/
theorem cell0_arrivals :
    iter 53 2377810 = 1 ∧ iter 107 21400289 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377810 ↔ P 21400289 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2377810 = iter 106 21400289 := by
  decide +kernel
/-- Cell 1 at j = 2064: u = 1 + 2064*4 = 8257, B = 4756114, arrivals 116/100. -/
theorem cell1_arrivals :
    iter 116 4756114 = 1 ∧ iter 100 42805025 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4756114 ↔ P 42805025 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 4756114 = iter 115 42805025 := by
  decide +kernel
/-- Cell 2 at j = 2064: u = 7 + 2064*8 = 16519, B = 9515026, arrivals 71/117. -/
theorem cell2_arrivals :
    iter 71 9515026 = 1 ∧ iter 117 85635233 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9515026 ↔ P 85635233 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 116, value 2. -/
theorem cell2_meet : iter 116 9515026 = iter 116 85635233 := by
  decide +kernel
/-- Cell 3 at j = 2064: u = 11 + 2064*16 = 33035, B = 19028242, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 19028242 = 1 ∧ iter 118 171254177 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19028242 ↔ P 171254177 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 429104. -/
theorem cell3_meet : iter 34 19028242 = iter 34 171254177 := by
  decide +kernel
/-- Cell 4 at j = 2064: u = 19 + 2064*32 = 66067, B = 38054674, arrivals 119/195. -/
theorem cell4_arrivals :
    iter 119 38054674 = 1 ∧ iter 195 342492065 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38054674 ↔ P 342492065 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 194, value 2. -/
theorem cell4_meet : iter 194 38054674 = iter 194 342492065 := by
  decide +kernel
/-- Cell 5 at j = 2064: u = 3 + 2064*64 = 132099, B = 76089106, arrivals 104/112. -/
theorem cell5_arrivals :
    iter 104 76089106 = 1 ∧ iter 112 684801953 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76089106 ↔ P 684801953 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 76089106 = iter 111 684801953 := by
  decide +kernel
/-- Cell 6 at j = 2064: u = 99 + 2064*128 = 264291, B = 152231698, arrivals 208/105. -/
theorem cell6_arrivals :
    iter 208 152231698 = 1 ∧ iter 105 1370085281 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152231698 ↔ P 1370085281 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 152231698 ≠ iter k 1370085281 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2064: u = 35 + 2064*256 = 528419, B = 304369426, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 304369426 = 1 ∧ iter 106 2739324833 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304369426 ↔ P 2739324833 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30471311. -/
theorem cell7_meet : iter 16 304369426 = iter 16 2739324833 := by
  decide +kernel
/-- Cell 8 at j = 2064: u = 419 + 2064*512 = 1057187, B = 608939794, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 608939794 = 1 ∧ iter 123 5480458145 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608939794 ↔ P 5480458145 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45722054. -/
theorem cell8_meet : iter 18 608939794 = iter 18 5480458145 := by
  decide +kernel
/-- Cell 9 at j = 2064: u = 675 + 2064*1024 = 2114211, B = 1217785618, arrivals 181/162. -/
theorem cell9_arrivals :
    iter 181 1217785618 = 1 ∧ iter 162 10960070561 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217785618 ↔ P 10960070561 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1217785618 ≠ iter k 10960070561 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2064: u = 163 + 2064*2048 = 4227235, B = 2434887442, arrivals 63/163. -/
theorem cell10_arrivals :
    iter 63 2434887442 = 1 ∧ iter 163 21913986977 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434887442 ↔ P 21913986977 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2434887442 = iter 162 21913986977 := by
  decide +kernel
/-- Cell 11 at j = 2064: u = 1187 + 2064*4096 = 8455331, B = 4870270738, arrivals 110/164. -/
theorem cell11_arrivals :
    iter 110 4870270738 = 1 ∧ iter 164 43832436641 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4870270738 ↔ P 43832436641 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 4870270738 = iter 163 43832436641 := by
  decide +kernel
/-- Cell 12 at j = 2064: u = 7331 + 2064*8192 = 16915619, B = 9743396626, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9743396626 = 1 ∧ iter 157 87690569633 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9743396626 ↔ P 87690569633 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 56, value 3093329. -/
theorem cell12_meet : iter 56 9743396626 = iter 56 87690569633 := by
  decide +kernel
/-- Cell 13 at j = 2064: u = 3235 + 2064*16384 = 33819811, B = 19480211218, arrivals 196/315. -/
theorem cell13_arrivals :
    iter 196 19480211218 = 1 ∧ iter 315 175321900961 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19480211218 ↔ P 175321900961 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19480211218 ≠ iter k 175321900961 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2064: u = 11427 + 2064*32768 = 67644579, B = 38963277586, arrivals 113/121. -/
theorem cell14_arrivals :
    iter 113 38963277586 = 1 ∧ iter 121 350669498273 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38963277586 ↔ P 350669498273 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 120, value 2. -/
theorem cell14_meet : iter 120 38963277586 = iter 120 350669498273 := by
  decide +kernel
/-- Cell 16 at j = 2064: u = 27811 + 2064*131072 = 270560419, B = 155842801426, arrivals 169/169. -/
theorem cell16_arrivals :
    iter 169 155842801426 = 1 ∧ iter 169 1402585212833 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155842801426 ↔ P 1402585212833 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 94, value 627608. -/
theorem cell16_meet : iter 94 155842801426 = iter 94 1402585212833 := by
  decide +kernel
/-- Cell 17 at j = 2064: u = 224419 + 2064*262144 = 541289635, B = 311782829842, arrivals 189/132. -/
theorem cell17_arrivals :
    iter 189 311782829842 = 1 ∧ iter 132 2806045468577 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311782829842 ↔ P 2806045468577 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 311782829842 ≠ iter k 2806045468577 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2064: u = 93347 + 2064*524288 = 1082223779, B = 623360896786, arrivals 133/201. -/
theorem cell18_arrivals :
    iter 133 623360896786 = 1 ∧ iter 201 5610248071073 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623360896786 ↔ P 5610248071073 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 623360896786 = iter 200 5610248071073 := by
  decide +kernel
/-- Cell 28 at j = 2064: u = 409824419 + 2064*452984832 = 935370517667, B = 538773418176274, arrivals 298/298. -/
theorem cell28_arrivals :
    iter 298 538773418176274 = 1 ∧ iter 298 4848960763586465 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538773418176274 ↔ P 4848960763586465 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 640711761041. -/
theorem cell28_meet : iter 43 538773418176274 = iter 43 4848960763586465 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2064: [6, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 152231698 ≠ iter k 1370085281 ∧
    iter k 1217785618 ≠ iter k 10960070561 ∧
    iter k 19480211218 ≠ iter k 175321900961 ∧
    iter k 311782829842 ≠ iter k 2806045468577 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2064
