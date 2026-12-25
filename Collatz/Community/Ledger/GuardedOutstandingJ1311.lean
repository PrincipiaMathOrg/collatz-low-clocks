set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1311.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1311, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1311 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1311.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1311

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










/-- Cell 0 at j = 1311: u = 0 + 1311*2 = 2622, B = 1510354, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 1510354 = 1 ∧ iter 138 13593185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510354 ↔ P 13593185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 16166. -/
theorem cell0_meet : iter 43 1510354 = iter 43 13593185 := by
  decide +kernel
/-- Cell 1 at j = 1311: u = 1 + 1311*4 = 5245, B = 3021202, arrivals 120/66. -/
theorem cell1_arrivals :
    iter 120 3021202 = 1 ∧ iter 66 27190817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3021202 ↔ P 27190817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 3021202 = iter 119 27190817 := by
  decide +kernel
/-- Cell 2 at j = 1311: u = 7 + 1311*8 = 10495, B = 6045202, arrivals 91/91. -/
theorem cell2_arrivals :
    iter 91 6045202 = 1 ∧ iter 91 54406817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6045202 ↔ P 54406817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 641. -/
theorem cell2_meet : iter 56 6045202 = iter 56 54406817 := by
  decide +kernel
/-- Cell 3 at j = 1311: u = 11 + 1311*16 = 20987, B = 12088594, arrivals 65/206. -/
theorem cell3_arrivals :
    iter 65 12088594 = 1 ∧ iter 206 108797345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12088594 ↔ P 108797345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12088594 ≠ iter k 108797345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1311: u = 19 + 1311*32 = 41971, B = 24175378, arrivals 66/104. -/
theorem cell4_arrivals :
    iter 66 24175378 = 1 ∧ iter 104 217578401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24175378 ↔ P 217578401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 24175378 = iter 103 217578401 := by
  decide +kernel
/-- Cell 5 at j = 1311: u = 3 + 1311*64 = 83907, B = 48330514, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 48330514 = 1 ∧ iter 132 434974625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48330514 ↔ P 434974625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 209. -/
theorem cell5_meet : iter 105 48330514 = iter 105 434974625 := by
  decide +kernel
/-- Cell 6 at j = 1311: u = 99 + 1311*128 = 167907, B = 96714514, arrivals 144/71. -/
theorem cell6_arrivals :
    iter 144 96714514 = 1 ∧ iter 71 870430625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96714514 ↔ P 870430625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 96714514 ≠ iter k 870430625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1311: u = 35 + 1311*256 = 335651, B = 193335058, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 193335058 = 1 ∧ iter 99 1740015521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193335058 ↔ P 1740015521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 43549508. -/
theorem cell7_meet : iter 18 193335058 = iter 18 1740015521 := by
  decide +kernel
/-- Cell 8 at j = 1311: u = 419 + 1311*512 = 671651, B = 386871058, arrivals 135/73. -/
theorem cell8_arrivals :
    iter 135 386871058 = 1 ∧ iter 73 3481839521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386871058 ↔ P 3481839521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 386871058 = iter 134 3481839521 := by
  decide +kernel
/-- Cell 9 at j = 1311: u = 675 + 1311*1024 = 1343139, B = 773648146, arrivals 147/136. -/
theorem cell9_arrivals :
    iter 147 773648146 = 1 ∧ iter 136 6962833313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773648146 ↔ P 6962833313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 773648146 ≠ iter k 6962833313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1311: u = 163 + 1311*2048 = 2685091, B = 1546612498, arrivals 75/148. -/
theorem cell10_arrivals :
    iter 75 1546612498 = 1 ∧ iter 148 13919512481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546612498 ↔ P 13919512481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1546612498 ≠ iter k 13919512481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1311: u = 1187 + 1311*4096 = 5371043, B = 3093720850, arrivals 111/241. -/
theorem cell11_arrivals :
    iter 111 3093720850 = 1 ∧ iter 241 27843487649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3093720850 ↔ P 27843487649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 240, value 2. -/
theorem cell11_meet : iter 240 3093720850 = iter 240 27843487649 := by
  decide +kernel
/-- Cell 12 at j = 1311: u = 7331 + 1311*8192 = 10747043, B = 6190296850, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 6190296850 = 1 ∧ iter 188 55712671649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6190296850 ↔ P 55712671649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6190296850 ≠ iter k 55712671649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1311: u = 3235 + 1311*16384 = 21482659, B = 12374011666, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 12374011666 = 1 ∧ iter 151 111366104993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12374011666 ↔ P 111366104993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 776000. -/
theorem cell13_meet : iter 52 12374011666 = iter 52 111366104993 := by
  decide +kernel
/-- Cell 14 at j = 1311: u = 11427 + 1311*32768 = 42970275, B = 24750878482, arrivals 152/187. -/
theorem cell14_arrivals :
    iter 152 24750878482 = 1 ∧ iter 187 222757906337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24750878482 ↔ P 222757906337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24750878482 ≠ iter k 222757906337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1311: u = 27811 + 1311*131072 = 171863203, B = 98993205010, arrivals 154/143. -/
theorem cell16_arrivals :
    iter 154 98993205010 = 1 ∧ iter 143 890938845089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98993205010 ↔ P 890938845089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 98993205010 ≠ iter k 890938845089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1311: u = 224419 + 1311*262144 = 343895203, B = 198083637010, arrivals 117/155. -/
theorem cell17_arrivals :
    iter 117 198083637010 = 1 ∧ iter 155 1782752733089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198083637010 ↔ P 1782752733089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 154, value 2. -/
theorem cell17_meet : iter 154 198083637010 = iter 154 1782752733089 := by
  decide +kernel
/-- Cell 18 at j = 1311: u = 93347 + 1311*524288 = 687434915, B = 395962511122, arrivals 110/145. -/
theorem cell18_arrivals :
    iter 110 395962511122 = 1 ∧ iter 145 3563662600097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395962511122 ↔ P 3563662600097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 395962511122 ≠ iter k 3563662600097 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1311: u = 409824419 + 1311*452984832 = 594272939171, B = 342301212962578, arrivals 272/169. -/
theorem cell28_arrivals :
    iter 272 342301212962578 = 1 ∧ iter 169 3080710916663201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342301212962578 ↔ P 3080710916663201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 342301212962578 ≠ iter k 3080710916663201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1311: [3, 6, 9, 10, 12, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12088594 ≠ iter k 108797345 ∧
    iter k 96714514 ≠ iter k 870430625 ∧
    iter k 773648146 ≠ iter k 6962833313 ∧
    iter k 1546612498 ≠ iter k 13919512481 ∧
    iter k 6190296850 ≠ iter k 55712671649 ∧
    iter k 24750878482 ≠ iter k 222757906337 ∧
    iter k 98993205010 ≠ iter k 890938845089 ∧
    iter k 395962511122 ≠ iter k 3563662600097 ∧
    iter k 342301212962578 ≠ iter k 3080710916663201 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1311
