set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2548.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2548, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2548 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2548.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2548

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










/-- Cell 0 at j = 2548: u = 0 + 2548*2 = 5096, B = 2935378, arrivals 101/112. -/
theorem cell0_arrivals :
    iter 101 2935378 = 1 ∧ iter 112 26418401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2935378 ↔ P 26418401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2935378 ≠ iter k 26418401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2548: u = 1 + 2548*4 = 10193, B = 5871250, arrivals 102/64. -/
theorem cell1_arrivals :
    iter 102 5871250 = 1 ∧ iter 64 52841249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5871250 ↔ P 52841249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 101, value 2. -/
theorem cell1_meet : iter 101 5871250 = iter 101 52841249 := by
  decide +kernel
/-- Cell 2 at j = 2548: u = 7 + 2548*8 = 20391, B = 11745298, arrivals 187/225. -/
theorem cell2_arrivals :
    iter 187 11745298 = 1 ∧ iter 225 105707681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11745298 ↔ P 105707681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 224, value 2. -/
theorem cell2_meet : iter 224 11745298 = iter 224 105707681 := by
  decide +kernel
/-- Cell 3 at j = 2548: u = 11 + 2548*16 = 40779, B = 23488786, arrivals 104/134. -/
theorem cell3_arrivals :
    iter 104 23488786 = 1 ∧ iter 134 211399073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23488786 ↔ P 211399073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 23488786 = iter 133 211399073 := by
  decide +kernel
/-- Cell 4 at j = 2548: u = 19 + 2548*32 = 81555, B = 46975762, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 46975762 = 1 ∧ iter 105 422781857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46975762 ↔ P 422781857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 29, value 1255520. -/
theorem cell4_meet : iter 29 46975762 = iter 29 422781857 := by
  decide +kernel
/-- Cell 5 at j = 2548: u = 3 + 2548*64 = 163075, B = 93931282, arrivals 106/125. -/
theorem cell5_arrivals :
    iter 106 93931282 = 1 ∧ iter 125 845381537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93931282 ↔ P 845381537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93931282 ≠ iter k 845381537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2548: u = 99 + 2548*128 = 326243, B = 187916050, arrivals 229/164. -/
theorem cell6_arrivals :
    iter 229 187916050 = 1 ∧ iter 164 1691244449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187916050 ↔ P 1691244449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 187916050 ≠ iter k 1691244449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2548: u = 35 + 2548*256 = 652323, B = 375738130, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 375738130 = 1 ∧ iter 119 3381643169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375738130 ↔ P 3381643169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37616240. -/
theorem cell7_meet : iter 16 375738130 = iter 16 3381643169 := by
  decide +kernel
/-- Cell 8 at j = 2548: u = 419 + 2548*512 = 1304995, B = 751677202, arrivals 166/136. -/
theorem cell8_arrivals :
    iter 166 751677202 = 1 ∧ iter 136 6765094817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751677202 ↔ P 6765094817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 751677202 = iter 165 6765094817 := by
  decide +kernel
/-- Cell 9 at j = 2548: u = 675 + 2548*1024 = 2609827, B = 1503260434, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 1503260434 = 1 ∧ iter 110 13529343905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1503260434 ↔ P 13529343905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 228823562. -/
theorem cell9_meet : iter 36 1503260434 = iter 36 13529343905 := by
  decide +kernel
/-- Cell 10 at j = 2548: u = 163 + 2548*2048 = 5218467, B = 3005837074, arrivals 111/214. -/
theorem cell10_arrivals :
    iter 111 3005837074 = 1 ∧ iter 214 27052533665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3005837074 ↔ P 27052533665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3005837074 ≠ iter k 27052533665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2548: u = 1187 + 2548*4096 = 10437795, B = 6012170002, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6012170002 = 1 ∧ iter 112 54109530017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6012170002 ↔ P 54109530017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 63481205. -/
theorem cell11_meet : iter 24 6012170002 = iter 24 54109530017 := by
  decide +kernel
/-- Cell 12 at j = 2548: u = 7331 + 2548*8192 = 20880547, B = 12027195154, arrivals 113/113. -/
theorem cell12_arrivals :
    iter 113 12027195154 = 1 ∧ iter 113 108244756385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12027195154 ↔ P 108244756385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 98, value 38. -/
theorem cell12_meet : iter 98 12027195154 = iter 98 108244756385 := by
  decide +kernel
/-- Cell 13 at j = 2548: u = 3235 + 2548*16384 = 41749667, B = 24047808274, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 24047808274 = 1 ∧ iter 133 216430274465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24047808274 ↔ P 216430274465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 91928. -/
theorem cell13_meet : iter 102 24047808274 = iter 102 216430274465 := by
  decide +kernel
/-- Cell 14 at j = 2548: u = 11427 + 2548*32768 = 83504291, B = 48098471698, arrivals 237/115. -/
theorem cell14_arrivals :
    iter 237 48098471698 = 1 ∧ iter 115 432886245281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48098471698 ↔ P 432886245281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 48098471698 = iter 236 432886245281 := by
  decide +kernel
/-- Cell 16 at j = 2548: u = 27811 + 2548*131072 = 333999267, B = 192383577874, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 192383577874 = 1 ∧ iter 201 1731452200865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192383577874 ↔ P 1731452200865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 147, value 17711. -/
theorem cell16_meet : iter 147 192383577874 = iter 147 1731452200865 := by
  decide +kernel
/-- Cell 17 at j = 2548: u = 224419 + 2548*262144 = 668167331, B = 384864382738, arrivals 132/202. -/
theorem cell17_arrivals :
    iter 132 384864382738 = 1 ∧ iter 202 3463779444641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384864382738 ↔ P 3463779444641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 384864382738 = iter 201 3463779444641 := by
  decide +kernel
/-- Cell 18 at j = 2548: u = 93347 + 2548*524288 = 1335979171, B = 769524002578, arrivals 119/138. -/
theorem cell18_arrivals :
    iter 119 769524002578 = 1 ∧ iter 138 6925716023201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769524002578 ↔ P 6925716023201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 769524002578 ≠ iter k 6925716023201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2548: u = 409824419 + 2548*452984832 = 1154615176355, B = 665058341580562, arrivals 170/311. -/
theorem cell28_arrivals :
    iter 170 665058341580562 = 1 ∧ iter 311 5985525074225057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665058341580562 ↔ P 5985525074225057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 665058341580562 ≠ iter k 5985525074225057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2548: [0, 5, 6, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2935378 ≠ iter k 26418401 ∧
    iter k 93931282 ≠ iter k 845381537 ∧
    iter k 187916050 ≠ iter k 1691244449 ∧
    iter k 3005837074 ≠ iter k 27052533665 ∧
    iter k 769524002578 ≠ iter k 6925716023201 ∧
    iter k 665058341580562 ≠ iter k 5985525074225057 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2548
