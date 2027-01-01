set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2743.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2743, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2743 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2743.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2743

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










/-- Cell 0 at j = 2743: u = 0 + 2743*2 = 5486, B = 3160018, arrivals 174/174. -/
theorem cell0_arrivals :
    iter 174 3160018 = 1 ∧ iter 174 28440161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3160018 ↔ P 28440161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 73, value 4070. -/
theorem cell0_meet : iter 73 3160018 = iter 73 28440161 := by
  decide +kernel
/-- Cell 1 at j = 2743: u = 1 + 2743*4 = 10973, B = 6320530, arrivals 129/102. -/
theorem cell1_arrivals :
    iter 129 6320530 = 1 ∧ iter 102 56884769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6320530 ↔ P 56884769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6320530 ≠ iter k 56884769 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2743: u = 7 + 2743*8 = 21951, B = 12643858, arrivals 157/176. -/
theorem cell2_arrivals :
    iter 157 12643858 = 1 ∧ iter 176 113794721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12643858 ↔ P 113794721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12643858 ≠ iter k 113794721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2743: u = 11 + 2743*16 = 43899, B = 25285906, arrivals 88/177. -/
theorem cell3_arrivals :
    iter 88 25285906 = 1 ∧ iter 177 227573153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25285906 ↔ P 227573153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 25285906 ≠ iter k 227573153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2743: u = 19 + 2743*32 = 87795, B = 50570002, arrivals 178/178. -/
theorem cell4_arrivals :
    iter 178 50570002 = 1 ∧ iter 178 455130017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50570002 ↔ P 455130017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 218. -/
theorem cell4_meet : iter 105 50570002 = iter 105 455130017 := by
  decide +kernel
/-- Cell 5 at j = 2743: u = 3 + 2743*64 = 175555, B = 101119762, arrivals 125/179. -/
theorem cell5_arrivals :
    iter 125 101119762 = 1 ∧ iter 179 910077857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101119762 ↔ P 910077857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 101119762 = iter 178 910077857 := by
  decide +kernel
/-- Cell 6 at j = 2743: u = 99 + 2743*128 = 351203, B = 202293010, arrivals 191/191. -/
theorem cell6_arrivals :
    iter 191 202293010 = 1 ∧ iter 191 1820637089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202293010 ↔ P 1820637089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 685055. -/
theorem cell6_meet : iter 51 202293010 = iter 51 1820637089 := by
  decide +kernel
/-- Cell 7 at j = 2743: u = 35 + 2743*256 = 702243, B = 404492050, arrivals 181/181. -/
theorem cell7_arrivals :
    iter 181 404492050 = 1 ∧ iter 181 3640428449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404492050 ↔ P 3640428449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 32, value 4054061. -/
theorem cell7_meet : iter 32 404492050 = iter 32 3640428449 := by
  decide +kernel
/-- Cell 8 at j = 2743: u = 419 + 2743*512 = 1404835, B = 809185042, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 809185042 = 1 ∧ iter 128 7282665377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809185042 ↔ P 7282665377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 38448047. -/
theorem cell8_meet : iter 25 809185042 = iter 25 7282665377 := by
  decide +kernel
/-- Cell 9 at j = 2743: u = 675 + 2743*1024 = 2809507, B = 1618276114, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1618276114 = 1 ∧ iter 94 14564485025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1618276114 ↔ P 14564485025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 76, value 1073. -/
theorem cell9_meet : iter 76 1618276114 = iter 76 14564485025 := by
  decide +kernel
/-- Cell 10 at j = 2743: u = 163 + 2743*2048 = 5617827, B = 3235868434, arrivals 111/127. -/
theorem cell10_arrivals :
    iter 111 3235868434 = 1 ∧ iter 127 29122815905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3235868434 ↔ P 29122815905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 2. -/
theorem cell10_meet : iter 126 3235868434 = iter 126 29122815905 := by
  decide +kernel
/-- Cell 11 at j = 2743: u = 1187 + 2743*4096 = 11236515, B = 6472232722, arrivals 185/185. -/
theorem cell11_arrivals :
    iter 185 6472232722 = 1 ∧ iter 185 58250094497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6472232722 ↔ P 58250094497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 17317820. -/
theorem cell11_meet : iter 45 6472232722 = iter 45 58250094497 := by
  decide +kernel
/-- Cell 12 at j = 2743: u = 7331 + 2743*8192 = 22477987, B = 12947320594, arrivals 167/167. -/
theorem cell12_arrivals :
    iter 167 12947320594 = 1 ∧ iter 167 116525885345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12947320594 ↔ P 116525885345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 8363. -/
theorem cell12_meet : iter 122 12947320594 = iter 122 116525885345 := by
  decide +kernel
/-- Cell 13 at j = 2743: u = 3235 + 2743*16384 = 44944547, B = 25888059154, arrivals 149/187. -/
theorem cell13_arrivals :
    iter 149 25888059154 = 1 ∧ iter 187 232992532385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25888059154 ↔ P 232992532385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 25888059154 = iter 186 232992532385 := by
  decide +kernel
/-- Cell 14 at j = 2743: u = 11427 + 2743*32768 = 89894051, B = 51778973458, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 51778973458 = 1 ∧ iter 188 466010761121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51778973458 ↔ P 466010761121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 110961569. -/
theorem cell14_meet : iter 58 51778973458 = iter 58 466010761121 := by
  decide +kernel
/-- Cell 16 at j = 2743: u = 27811 + 2743*131072 = 359558307, B = 207105584914, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 207105584914 = 1 ∧ iter 101 1863950264225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207105584914 ↔ P 1863950264225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 518933891. -/
theorem cell16_meet : iter 34 207105584914 = iter 34 1863950264225 := by
  decide +kernel
/-- Cell 17 at j = 2743: u = 224419 + 2743*262144 = 719285411, B = 414308396818, arrivals 191/153. -/
theorem cell17_arrivals :
    iter 191 414308396818 = 1 ∧ iter 153 3728775571361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414308396818 ↔ P 3728775571361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 414308396818 = iter 190 3728775571361 := by
  decide +kernel
/-- Cell 18 at j = 2743: u = 93347 + 2743*524288 = 1438215331, B = 828412030738, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 828412030738 = 1 ∧ iter 138 7455708276641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828412030738 ↔ P 7455708276641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 185348. -/
theorem cell18_meet : iter 95 828412030738 = iter 95 7455708276641 := by
  decide +kernel
/-- Cell 28 at j = 2743: u = 409824419 + 2743*452984832 = 1242947218595, B = 715937597910802, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 715937597910802 = 1 ∧ iter 159 6443438381197217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715937597910802 ↔ P 6443438381197217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 13303065575. -/
theorem cell28_meet : iter 49 715937597910802 = iter 49 6443438381197217 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2743: [1, 2, 3]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6320530 ≠ iter k 56884769 ∧
    iter k 12643858 ≠ iter k 113794721 ∧
    iter k 25285906 ≠ iter k 227573153 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k⟩

end GuardedOutstandingJ2743
