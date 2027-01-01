set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 74.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 74, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 74 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 74.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ74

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










/-- Cell 0 at j = 74: u = 0 + 74*2 = 148, B = 85330, arrivals 69/72. -/
theorem cell0_arrivals :
    iter 69 85330 = 1 ∧ iter 72 767969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85330 ↔ P 767969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 85330 ≠ iter k 767969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 74: u = 1 + 74*4 = 297, B = 171154, arrivals 54/127. -/
theorem cell1_arrivals :
    iter 54 171154 = 1 ∧ iter 127 1540385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171154 ↔ P 1540385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 171154 ≠ iter k 1540385 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 74: u = 7 + 74*8 = 599, B = 345106, arrivals 90/120. -/
theorem cell2_arrivals :
    iter 90 345106 = 1 ∧ iter 120 3105953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345106 ↔ P 3105953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 345106 = iter 119 3105953 := by
  decide +kernel
/-- Cell 3 at j = 74: u = 11 + 74*16 = 1195, B = 688402, arrivals 64/110. -/
theorem cell3_arrivals :
    iter 64 688402 = 1 ∧ iter 110 6195617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688402 ↔ P 6195617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 688402 = iter 109 6195617 := by
  decide +kernel
/-- Cell 4 at j = 74: u = 19 + 74*32 = 2387, B = 1374994, arrivals 73/111. -/
theorem cell4_arrivals :
    iter 73 1374994 = 1 ∧ iter 111 12374945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1374994 ↔ P 12374945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 1374994 = iter 110 12374945 := by
  decide +kernel
/-- Cell 5 at j = 74: u = 3 + 74*64 = 4739, B = 2729746, arrivals 104/150. -/
theorem cell5_arrivals :
    iter 104 2729746 = 1 ∧ iter 150 24567713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2729746 ↔ P 24567713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 149, value 2. -/
theorem cell5_meet : iter 149 2729746 = iter 149 24567713 := by
  decide +kernel
/-- Cell 6 at j = 74: u = 99 + 74*128 = 9571, B = 5512978, arrivals 75/75. -/
theorem cell6_arrivals :
    iter 75 5512978 = 1 ∧ iter 75 49616801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5512978 ↔ P 49616801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 165764. -/
theorem cell6_meet : iter 32 5512978 = iter 32 49616801 := by
  decide +kernel
/-- Cell 7 at j = 74: u = 35 + 74*256 = 18979, B = 10931986, arrivals 106/133. -/
theorem cell7_arrivals :
    iter 106 10931986 = 1 ∧ iter 133 98387873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10931986 ↔ P 98387873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 10931986 ≠ iter k 98387873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 74: u = 419 + 74*512 = 38307, B = 22064914, arrivals 142/134. -/
theorem cell8_arrivals :
    iter 142 22064914 = 1 ∧ iter 134 198584225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22064914 ↔ P 198584225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 141, value 2. -/
theorem cell8_meet : iter 141 22064914 = iter 141 198584225 := by
  decide +kernel
/-- Cell 9 at j = 74: u = 675 + 74*1024 = 76451, B = 44035858, arrivals 219/173. -/
theorem cell9_arrivals :
    iter 219 44035858 = 1 ∧ iter 173 396322721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44035858 ↔ P 396322721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 218, value 2. -/
theorem cell9_meet : iter 218 44035858 = iter 218 396322721 := by
  decide +kernel
/-- Cell 10 at j = 74: u = 163 + 74*2048 = 151715, B = 87387922, arrivals 155/174. -/
theorem cell10_arrivals :
    iter 155 87387922 = 1 ∧ iter 174 786491297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87387922 ↔ P 786491297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 87387922 ≠ iter k 786491297 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 74: u = 1187 + 74*4096 = 304291, B = 175271698, arrivals 194/80. -/
theorem cell11_arrivals :
    iter 194 175271698 = 1 ∧ iter 80 1577445281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175271698 ↔ P 1577445281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 193, value 2. -/
theorem cell11_meet : iter 193 175271698 = iter 193 1577445281 := by
  decide +kernel
/-- Cell 12 at j = 74: u = 7331 + 74*8192 = 613539, B = 353398546, arrivals 100/176. -/
theorem cell12_arrivals :
    iter 100 353398546 = 1 ∧ iter 176 3180586913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353398546 ↔ P 3180586913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 353398546 = iter 175 3180586913 := by
  decide +kernel
/-- Cell 13 at j = 74: u = 3235 + 74*16384 = 1215651, B = 700215058, arrivals 66/196. -/
theorem cell13_arrivals :
    iter 66 700215058 = 1 ∧ iter 196 6301935521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700215058 ↔ P 6301935521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 195, value 2. -/
theorem cell13_meet : iter 195 700215058 = iter 195 6301935521 := by
  decide +kernel
/-- Cell 14 at j = 74: u = 11427 + 74*32768 = 2436259, B = 1403285266, arrivals 178/178. -/
theorem cell14_arrivals :
    iter 178 1403285266 = 1 ∧ iter 178 12629567393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1403285266 ↔ P 12629567393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 62, value 62651. -/
theorem cell14_meet : iter 62 1403285266 = iter 62 12629567393 := by
  decide +kernel
/-- Cell 16 at j = 74: u = 27811 + 74*131072 = 9727139, B = 5602832146, arrivals 134/123. -/
theorem cell16_arrivals :
    iter 134 5602832146 = 1 ∧ iter 123 50425489313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5602832146 ↔ P 50425489313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 5602832146 ≠ iter k 50425489313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 74: u = 224419 + 74*262144 = 19623075, B = 11302891282, arrivals 189/189. -/
theorem cell17_arrivals :
    iter 189 11302891282 = 1 ∧ iter 189 101726021537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11302891282 ↔ P 101726021537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 121385. -/
theorem cell17_meet : iter 91 11302891282 = iter 91 101726021537 := by
  decide +kernel
/-- Cell 18 at j = 74: u = 93347 + 74*524288 = 38890659, B = 22401019666, arrivals 98/228. -/
theorem cell18_arrivals :
    iter 98 22401019666 = 1 ∧ iter 228 201609176993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22401019666 ↔ P 201609176993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 227, value 2. -/
theorem cell18_meet : iter 227 22401019666 = iter 227 201609176993 := by
  decide +kernel
/-- Cell 28 at j = 74: u = 409824419 + 74*452984832 = 33930701987, B = 19544084344594, arrivals 233/149. -/
theorem cell28_arrivals :
    iter 233 19544084344594 = 1 ∧ iter 149 175896759101345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19544084344594 ↔ P 175896759101345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 19544084344594 = iter 232 175896759101345 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 74: [0, 1, 7, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 85330 ≠ iter k 767969 ∧
    iter k 171154 ≠ iter k 1540385 ∧
    iter k 10931986 ≠ iter k 98387873 ∧
    iter k 87387922 ≠ iter k 786491297 ∧
    iter k 5602832146 ≠ iter k 50425489313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ74
