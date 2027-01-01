set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3523.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3523, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3523 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3523.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3523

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










/-- Cell 0 at j = 3523: u = 0 + 3523*2 = 7046, B = 4058578, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4058578 = 1 ∧ iter 149 36527201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4058578 ↔ P 36527201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 144632. -/
theorem cell0_meet : iter 27 4058578 = iter 27 36527201 := by
  decide +kernel
/-- Cell 1 at j = 3523: u = 1 + 3523*4 = 14093, B = 8117650, arrivals 93/50. -/
theorem cell1_arrivals :
    iter 93 8117650 = 1 ∧ iter 50 73058849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8117650 ↔ P 73058849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8117650 ≠ iter k 73058849 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3523: u = 7 + 3523*8 = 28191, B = 16238098, arrivals 113/189. -/
theorem cell2_arrivals :
    iter 113 16238098 = 1 ∧ iter 189 146142881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16238098 ↔ P 146142881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 16238098 = iter 188 146142881 := by
  decide +kernel
/-- Cell 3 at j = 3523: u = 11 + 3523*16 = 56379, B = 32474386, arrivals 79/133. -/
theorem cell3_arrivals :
    iter 79 32474386 = 1 ∧ iter 133 292269473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32474386 ↔ P 292269473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 32474386 = iter 132 292269473 := by
  decide +kernel
/-- Cell 4 at j = 3523: u = 19 + 3523*32 = 112755, B = 64946962, arrivals 191/172. -/
theorem cell4_arrivals :
    iter 191 64946962 = 1 ∧ iter 172 584522657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64946962 ↔ P 584522657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64946962 ≠ iter k 584522657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3523: u = 3 + 3523*64 = 225475, B = 129873682, arrivals 97/181. -/
theorem cell5_arrivals :
    iter 97 129873682 = 1 ∧ iter 181 1168863137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129873682 ↔ P 1168863137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 129873682 = iter 180 1168863137 := by
  decide +kernel
/-- Cell 6 at j = 3523: u = 99 + 3523*128 = 451043, B = 259800850, arrivals 258/163. -/
theorem cell6_arrivals :
    iter 258 259800850 = 1 ∧ iter 163 2338207649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259800850 ↔ P 2338207649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 259800850 ≠ iter k 2338207649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3523: u = 35 + 3523*256 = 901923, B = 519507730, arrivals 137/148. -/
theorem cell7_arrivals :
    iter 137 519507730 = 1 ∧ iter 148 4675569569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519507730 ↔ P 4675569569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 519507730 ≠ iter k 4675569569 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3523: u = 419 + 3523*512 = 1804195, B = 1039216402, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1039216402 = 1 ∧ iter 100 9352947617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039216402 ↔ P 9352947617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 488234. -/
theorem cell8_meet : iter 38 1039216402 = iter 38 9352947617 := by
  decide +kernel
/-- Cell 9 at j = 3523: u = 675 + 3523*1024 = 3608227, B = 2078338834, arrivals 85/139. -/
theorem cell9_arrivals :
    iter 85 2078338834 = 1 ∧ iter 139 18705049505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078338834 ↔ P 18705049505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2078338834 = iter 138 18705049505 := by
  decide +kernel
/-- Cell 10 at j = 3523: u = 163 + 3523*2048 = 7215267, B = 4155993874, arrivals 124/140. -/
theorem cell10_arrivals :
    iter 124 4155993874 = 1 ∧ iter 140 37403944865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4155993874 ↔ P 37403944865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4155993874 = iter 139 37403944865 := by
  decide +kernel
/-- Cell 11 at j = 3523: u = 1187 + 3523*4096 = 14431395, B = 8312483602, arrivals 198/125. -/
theorem cell11_arrivals :
    iter 198 8312483602 = 1 ∧ iter 125 74812352417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8312483602 ↔ P 74812352417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8312483602 ≠ iter k 74812352417 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3523: u = 7331 + 3523*8192 = 28867747, B = 16627822354, arrivals 161/199. -/
theorem cell12_arrivals :
    iter 161 16627822354 = 1 ∧ iter 199 149650401185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16627822354 ↔ P 149650401185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 198, value 2. -/
theorem cell12_meet : iter 198 16627822354 = iter 198 149650401185 := by
  decide +kernel
/-- Cell 13 at j = 3523: u = 3235 + 3523*16384 = 57724067, B = 33249062674, arrivals 200/143. -/
theorem cell13_arrivals :
    iter 200 33249062674 = 1 ∧ iter 143 299241564065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33249062674 ↔ P 299241564065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33249062674 ≠ iter k 299241564065 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3523: u = 11427 + 3523*32768 = 115453091, B = 66500980498, arrivals 90/163. -/
theorem cell14_arrivals :
    iter 90 66500980498 = 1 ∧ iter 163 598508824481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66500980498 ↔ P 598508824481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66500980498 ≠ iter k 598508824481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3523: u = 27811 + 3523*131072 = 461794467, B = 265993613074, arrivals 146/157. -/
theorem cell16_arrivals :
    iter 146 265993613074 = 1 ∧ iter 157 2393942517665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265993613074 ↔ P 2393942517665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 265993613074 ≠ iter k 2393942517665 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3523: u = 224419 + 3523*262144 = 923757731, B = 532084453138, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 532084453138 = 1 ∧ iter 131 4788760078241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532084453138 ↔ P 4788760078241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 99, value 22322. -/
theorem cell17_meet : iter 99 532084453138 = iter 99 4788760078241 := by
  decide +kernel
/-- Cell 18 at j = 3523: u = 93347 + 3523*524288 = 1847159971, B = 1063964143378, arrivals 148/132. -/
theorem cell18_arrivals :
    iter 148 1063964143378 = 1 ∧ iter 132 9575677290401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063964143378 ↔ P 9575677290401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 1063964143378 = iter 147 9575677290401 := by
  decide +kernel
/-- Cell 28 at j = 3523: u = 409824419 + 3523*452984832 = 1596275387555, B = 919454623231762, arrivals 153/256. -/
theorem cell28_arrivals :
    iter 153 919454623231762 = 1 ∧ iter 256 8275091609085857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919454623231762 ↔ P 8275091609085857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 919454623231762 ≠ iter k 8275091609085857 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3523: [1, 4, 6, 7, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8117650 ≠ iter k 73058849 ∧
    iter k 64946962 ≠ iter k 584522657 ∧
    iter k 259800850 ≠ iter k 2338207649 ∧
    iter k 519507730 ≠ iter k 4675569569 ∧
    iter k 8312483602 ≠ iter k 74812352417 ∧
    iter k 33249062674 ≠ iter k 299241564065 ∧
    iter k 66500980498 ≠ iter k 598508824481 ∧
    iter k 265993613074 ≠ iter k 2393942517665 ∧
    iter k 919454623231762 ≠ iter k 8275091609085857 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3523
