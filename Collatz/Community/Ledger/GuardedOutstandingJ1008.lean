set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1008.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1008, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1008 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1008.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1008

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










/-- Cell 0 at j = 1008: u = 0 + 1008*2 = 2016, B = 1161298, arrivals 125/106. -/
theorem cell0_arrivals :
    iter 125 1161298 = 1 ∧ iter 106 10451681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1161298 ↔ P 10451681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1161298 ≠ iter k 10451681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1008: u = 1 + 1008*4 = 4033, B = 2323090, arrivals 69/118. -/
theorem cell1_arrivals :
    iter 69 2323090 = 1 ∧ iter 118 20907809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2323090 ↔ P 20907809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2323090 ≠ iter k 20907809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1008: u = 7 + 1008*8 = 8071, B = 4648978, arrivals 108/73. -/
theorem cell2_arrivals :
    iter 108 4648978 = 1 ∧ iter 73 41840801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4648978 ↔ P 41840801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4648978 ≠ iter k 41840801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1008: u = 11 + 1008*16 = 16139, B = 9296146, arrivals 174/147. -/
theorem cell3_arrivals :
    iter 174 9296146 = 1 ∧ iter 147 83665313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9296146 ↔ P 83665313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9296146 ≠ iter k 83665313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1008: u = 19 + 1008*32 = 32275, B = 18590482, arrivals 64/91. -/
theorem cell4_arrivals :
    iter 64 18590482 = 1 ∧ iter 91 167314337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18590482 ↔ P 167314337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18590482 ≠ iter k 167314337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1008: u = 3 + 1008*64 = 64515, B = 37160722, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 37160722 = 1 ∧ iter 149 334446497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37160722 ↔ P 334446497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 3138977. -/
theorem cell5_meet : iter 21 37160722 = iter 21 334446497 := by
  decide +kernel
/-- Cell 6 at j = 1008: u = 99 + 1008*128 = 129123, B = 74374930, arrivals 139/188. -/
theorem cell6_arrivals :
    iter 139 74374930 = 1 ∧ iter 188 669374369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74374930 ↔ P 669374369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74374930 ≠ iter k 669374369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1008: u = 35 + 1008*256 = 258083, B = 148655890, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 148655890 = 1 ∧ iter 116 1337903009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148655890 ↔ P 1337903009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 14882375. -/
theorem cell7_meet : iter 16 148655890 = iter 16 1337903009 := by
  decide +kernel
/-- Cell 8 at j = 1008: u = 419 + 1008*512 = 516515, B = 297512722, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 297512722 = 1 ∧ iter 133 2677614497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297512722 ↔ P 2677614497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 22338650. -/
theorem cell8_meet : iter 18 297512722 = iter 18 2677614497 := by
  decide +kernel
/-- Cell 9 at j = 1008: u = 675 + 1008*1024 = 1032867, B = 594931474, arrivals 80/80. -/
theorem cell9_arrivals :
    iter 80 594931474 = 1 ∧ iter 80 5354383265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594931474 ↔ P 5354383265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 7066973. -/
theorem cell9_meet : iter 27 594931474 = iter 27 5354383265 := by
  decide +kernel
/-- Cell 10 at j = 1008: u = 163 + 1008*2048 = 2064547, B = 1189179154, arrivals 116/119. -/
theorem cell10_arrivals :
    iter 116 1189179154 = 1 ∧ iter 119 10702612385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189179154 ↔ P 10702612385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1189179154 ≠ iter k 10702612385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1008: u = 1187 + 1008*4096 = 4129955, B = 2378854162, arrivals 147/174. -/
theorem cell11_arrivals :
    iter 147 2378854162 = 1 ∧ iter 174 21409687457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2378854162 ↔ P 21409687457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2378854162 ≠ iter k 21409687457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1008: u = 7331 + 1008*8192 = 8264867, B = 4760563474, arrivals 118/194. -/
theorem cell12_arrivals :
    iter 118 4760563474 = 1 ∧ iter 194 42845071265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4760563474 ↔ P 42845071265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 4760563474 = iter 193 42845071265 := by
  decide +kernel
/-- Cell 13 at j = 1008: u = 3235 + 1008*16384 = 16518307, B = 9514544914, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 9514544914 = 1 ∧ iter 119 85630904225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9514544914 ↔ P 85630904225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 57280871. -/
theorem cell13_meet : iter 47 9514544914 = iter 47 85630904225 := by
  decide +kernel
/-- Cell 14 at j = 1008: u = 11427 + 1008*32768 = 33041571, B = 19031944978, arrivals 101/147. -/
theorem cell14_arrivals :
    iter 101 19031944978 = 1 ∧ iter 147 171287504801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19031944978 ↔ P 171287504801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 19031944978 = iter 146 171287504801 := by
  decide +kernel
/-- Cell 16 at j = 1008: u = 27811 + 1008*131072 = 132148387, B = 76117470994, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 76117470994 = 1 ∧ iter 198 685057238945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76117470994 ↔ P 685057238945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 183508436. -/
theorem cell16_meet : iter 61 76117470994 = iter 61 685057238945 := by
  decide +kernel
/-- Cell 17 at j = 1008: u = 224419 + 1008*262144 = 264465571, B = 152332168978, arrivals 150/150. -/
theorem cell17_arrivals :
    iter 150 152332168978 = 1 ∧ iter 150 1370989520801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152332168978 ↔ P 1370989520801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 115, value 641. -/
theorem cell17_meet : iter 115 152332168978 = iter 115 1370989520801 := by
  decide +kernel
/-- Cell 18 at j = 1008: u = 93347 + 1008*524288 = 528575651, B = 304459575058, arrivals 181/189. -/
theorem cell18_arrivals :
    iter 181 304459575058 = 1 ∧ iter 189 2740136175521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304459575058 ↔ P 2740136175521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 304459575058 = iter 188 2740136175521 := by
  decide +kernel
/-- Cell 28 at j = 1008: u = 409824419 + 1008*452984832 = 457018535075, B = 263242676203282, arrivals 354/213. -/
theorem cell28_arrivals :
    iter 354 263242676203282 = 1 ∧ iter 213 2369184085829537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263242676203282 ↔ P 2369184085829537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 263242676203282 ≠ iter k 2369184085829537 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1008: [0, 1, 2, 3, 4, 6, 10, 11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1161298 ≠ iter k 10451681 ∧
    iter k 2323090 ≠ iter k 20907809 ∧
    iter k 4648978 ≠ iter k 41840801 ∧
    iter k 9296146 ≠ iter k 83665313 ∧
    iter k 18590482 ≠ iter k 167314337 ∧
    iter k 74374930 ≠ iter k 669374369 ∧
    iter k 1189179154 ≠ iter k 10702612385 ∧
    iter k 2378854162 ≠ iter k 21409687457 ∧
    iter k 263242676203282 ≠ iter k 2369184085829537 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1008
