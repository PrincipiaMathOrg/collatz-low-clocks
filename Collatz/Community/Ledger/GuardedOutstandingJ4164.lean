set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4164.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4164, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4164 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4164.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4164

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










/-- Cell 0 at j = 4164: u = 0 + 4164*2 = 8328, B = 4797010, arrivals 127/149. -/
theorem cell0_arrivals :
    iter 127 4797010 = 1 ∧ iter 149 43173089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4797010 ↔ P 43173089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4797010 = iter 148 43173089 := by
  decide +kernel
/-- Cell 1 at j = 4164: u = 1 + 4164*4 = 16657, B = 9594514, arrivals 147/98. -/
theorem cell1_arrivals :
    iter 147 9594514 = 1 ∧ iter 98 86350625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9594514 ↔ P 86350625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9594514 ≠ iter k 86350625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4164: u = 7 + 4164*8 = 33319, B = 19191826, arrivals 83/167. -/
theorem cell2_arrivals :
    iter 83 19191826 = 1 ∧ iter 167 172726433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19191826 ↔ P 172726433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 19191826 = iter 166 172726433 := by
  decide +kernel
/-- Cell 3 at j = 4164: u = 11 + 4164*16 = 66635, B = 38381842, arrivals 157/84. -/
theorem cell3_arrivals :
    iter 157 38381842 = 1 ∧ iter 84 345436577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38381842 ↔ P 345436577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38381842 ≠ iter k 345436577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4164: u = 19 + 4164*32 = 133267, B = 76761874, arrivals 101/150. -/
theorem cell4_arrivals :
    iter 101 76761874 = 1 ∧ iter 150 690856865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76761874 ↔ P 690856865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76761874 ≠ iter k 690856865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4164: u = 3 + 4164*64 = 266499, B = 153503506, arrivals 86/170. -/
theorem cell5_arrivals :
    iter 86 153503506 = 1 ∧ iter 170 1381531553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153503506 ↔ P 1381531553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 153503506 = iter 169 1381531553 := by
  decide +kernel
/-- Cell 6 at j = 4164: u = 99 + 4164*128 = 533091, B = 307060498, arrivals 141/114. -/
theorem cell6_arrivals :
    iter 141 307060498 = 1 ∧ iter 114 2763544481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307060498 ↔ P 2763544481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 307060498 ≠ iter k 2763544481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4164: u = 35 + 4164*256 = 1066019, B = 614027026, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 614027026 = 1 ∧ iter 104 5526243233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614027026 ↔ P 5526243233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 61472036. -/
theorem cell7_meet : iter 16 614027026 = iter 16 5526243233 := by
  decide +kernel
/-- Cell 8 at j = 4164: u = 419 + 4164*512 = 2132387, B = 1228254994, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1228254994 = 1 ∧ iter 173 11054294945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228254994 ↔ P 11054294945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 49241216. -/
theorem cell8_meet : iter 30 1228254994 = iter 30 11054294945 := by
  decide +kernel
/-- Cell 9 at j = 4164: u = 675 + 4164*1024 = 4264611, B = 2456416018, arrivals 144/212. -/
theorem cell9_arrivals :
    iter 144 2456416018 = 1 ∧ iter 212 22107744161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2456416018 ↔ P 22107744161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2456416018 = iter 211 22107744161 := by
  decide +kernel
/-- Cell 10 at j = 4164: u = 163 + 4164*2048 = 8528035, B = 4912148242, arrivals 175/175. -/
theorem cell10_arrivals :
    iter 175 4912148242 = 1 ∧ iter 175 44209334177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4912148242 ↔ P 44209334177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 911. -/
theorem cell10_meet : iter 146 4912148242 = iter 146 44209334177 := by
  decide +kernel
/-- Cell 11 at j = 4164: u = 1187 + 4164*4096 = 17056931, B = 9824792338, arrivals 92/92. -/
theorem cell11_arrivals :
    iter 92 9824792338 = 1 ∧ iter 92 88423131041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9824792338 ↔ P 88423131041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 233410187. -/
theorem cell11_meet : iter 26 9824792338 = iter 26 88423131041 := by
  decide +kernel
/-- Cell 12 at j = 4164: u = 7331 + 4164*8192 = 34118819, B = 19652439826, arrivals 82/93. -/
theorem cell12_arrivals :
    iter 82 19652439826 = 1 ∧ iter 93 176871958433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19652439826 ↔ P 176871958433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19652439826 ≠ iter k 176871958433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4164: u = 3235 + 4164*16384 = 68226211, B = 39298297618, arrivals 178/110. -/
theorem cell13_arrivals :
    iter 178 39298297618 = 1 ∧ iter 110 353684678561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39298297618 ↔ P 353684678561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 39298297618 = iter 177 353684678561 := by
  decide +kernel
/-- Cell 14 at j = 4164: u = 11427 + 4164*32768 = 136457379, B = 78599450386, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 78599450386 = 1 ∧ iter 187 707395053473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78599450386 ↔ P 707395053473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 266172761. -/
theorem cell14_meet : iter 51 78599450386 = iter 51 707395053473 := by
  decide +kernel
/-- Cell 16 at j = 4164: u = 27811 + 4164*131072 = 545811619, B = 314387492626, arrivals 181/113. -/
theorem cell16_arrivals :
    iter 181 314387492626 = 1 ∧ iter 113 2829487433633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314387492626 ↔ P 2829487433633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 314387492626 = iter 180 2829487433633 := by
  decide +kernel
/-- Cell 17 at j = 4164: u = 224419 + 4164*262144 = 1091792035, B = 628872212242, arrivals 125/282. -/
theorem cell17_arrivals :
    iter 125 628872212242 = 1 ∧ iter 282 5659849910177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628872212242 ↔ P 5659849910177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 628872212242 ≠ iter k 5659849910177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4164: u = 93347 + 4164*524288 = 2183228579, B = 1257539661586, arrivals 115/115. -/
theorem cell18_arrivals :
    iter 115 1257539661586 = 1 ∧ iter 115 11317856954273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257539661586 ↔ P 11317856954273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 68, value 2631728. -/
theorem cell18_meet : iter 68 1257539661586 = iter 68 11317856954273 := by
  decide +kernel
/-- Cell 28 at j = 4164: u = 409824419 + 4164*452984832 = 1886638664867, B = 1086703870963474, arrivals 226/326. -/
theorem cell28_arrivals :
    iter 226 1086703870963474 = 1 ∧ iter 326 9780334838671265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086703870963474 ↔ P 9780334838671265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 325, value 2. -/
theorem cell28_meet : iter 325 1086703870963474 = iter 325 9780334838671265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4164: [1, 3, 4, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9594514 ≠ iter k 86350625 ∧
    iter k 38381842 ≠ iter k 345436577 ∧
    iter k 76761874 ≠ iter k 690856865 ∧
    iter k 307060498 ≠ iter k 2763544481 ∧
    iter k 19652439826 ≠ iter k 176871958433 ∧
    iter k 628872212242 ≠ iter k 5659849910177 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4164
