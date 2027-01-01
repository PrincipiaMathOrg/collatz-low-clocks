set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3923.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3923, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3923 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3923.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3923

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










/-- Cell 0 at j = 3923: u = 0 + 3923*2 = 7846, B = 4519378, arrivals 108/165. -/
theorem cell0_arrivals :
    iter 108 4519378 = 1 ∧ iter 165 40674401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4519378 ↔ P 40674401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4519378 ≠ iter k 40674401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3923: u = 1 + 3923*4 = 15693, B = 9039250, arrivals 109/147. -/
theorem cell1_arrivals :
    iter 109 9039250 = 1 ∧ iter 147 81353249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9039250 ↔ P 81353249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 9039250 = iter 146 81353249 := by
  decide +kernel
/-- Cell 2 at j = 3923: u = 7 + 3923*8 = 31391, B = 18081298, arrivals 167/110. -/
theorem cell2_arrivals :
    iter 167 18081298 = 1 ∧ iter 110 162731681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18081298 ↔ P 162731681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18081298 ≠ iter k 162731681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3923: u = 11 + 3923*16 = 62779, B = 36160786, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36160786 = 1 ∧ iter 168 325447073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36160786 ↔ P 325447073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 12260. -/
theorem cell3_meet : iter 67 36160786 = iter 67 325447073 := by
  decide +kernel
/-- Cell 4 at j = 3923: u = 19 + 3923*32 = 125555, B = 72319762, arrivals 169/104. -/
theorem cell4_arrivals :
    iter 169 72319762 = 1 ∧ iter 104 650877857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72319762 ↔ P 650877857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72319762 ≠ iter k 650877857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3923: u = 3 + 3923*64 = 251075, B = 144619282, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 144619282 = 1 ∧ iter 151 1301573537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144619282 ↔ P 1301573537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 123, value 1262. -/
theorem cell5_meet : iter 123 144619282 = iter 123 1301573537 := by
  decide +kernel
/-- Cell 6 at j = 3923: u = 99 + 3923*128 = 502243, B = 289292050, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 289292050 = 1 ∧ iter 171 2603628449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289292050 ↔ P 2603628449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 13745576. -/
theorem cell6_meet : iter 25 289292050 = iter 25 2603628449 := by
  decide +kernel
/-- Cell 7 at j = 3923: u = 35 + 3923*256 = 1004323, B = 578490130, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 578490130 = 1 ∧ iter 153 5206411169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578490130 ↔ P 5206411169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 195460877. -/
theorem cell7_meet : iter 19 578490130 = iter 19 5206411169 := by
  decide +kernel
/-- Cell 8 at j = 3923: u = 419 + 3923*512 = 2008995, B = 1157181202, arrivals 173/154. -/
theorem cell8_arrivals :
    iter 173 1157181202 = 1 ∧ iter 154 10414630817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157181202 ↔ P 10414630817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1157181202 ≠ iter k 10414630817 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3923: u = 675 + 3923*1024 = 4017827, B = 2314268434, arrivals 117/212. -/
theorem cell9_arrivals :
    iter 117 2314268434 = 1 ∧ iter 212 20828415905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2314268434 ↔ P 20828415905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2314268434 ≠ iter k 20828415905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3923: u = 163 + 3923*2048 = 8034467, B = 4627853074, arrivals 72/156. -/
theorem cell10_arrivals :
    iter 72 4627853074 = 1 ∧ iter 156 41650677665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4627853074 ↔ P 41650677665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4627853074 = iter 155 41650677665 := by
  decide +kernel
/-- Cell 11 at j = 3923: u = 1187 + 3923*4096 = 16069795, B = 9256202002, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 9256202002 = 1 ∧ iter 119 83305818017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9256202002 ↔ P 83305818017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 40, value 9784460. -/
theorem cell11_meet : iter 40 9256202002 = iter 40 83305818017 := by
  decide +kernel
/-- Cell 12 at j = 3923: u = 7331 + 3923*8192 = 32144547, B = 18515259154, arrivals 261/215. -/
theorem cell12_arrivals :
    iter 261 18515259154 = 1 ∧ iter 215 166637332385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18515259154 ↔ P 166637332385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 260, value 2. -/
theorem cell12_meet : iter 260 18515259154 = iter 260 166637332385 := by
  decide +kernel
/-- Cell 13 at j = 3923: u = 3235 + 3923*16384 = 64277667, B = 37023936274, arrivals 121/205. -/
theorem cell13_arrivals :
    iter 121 37023936274 = 1 ∧ iter 205 333215426465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37023936274 ↔ P 333215426465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 37023936274 = iter 204 333215426465 := by
  decide +kernel
/-- Cell 14 at j = 3923: u = 11427 + 3923*32768 = 128560291, B = 74050727698, arrivals 179/160. -/
theorem cell14_arrivals :
    iter 179 74050727698 = 1 ∧ iter 160 666456549281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74050727698 ↔ P 666456549281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74050727698 ≠ iter k 666456549281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3923: u = 27811 + 3923*131072 = 514223267, B = 296192601874, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 296192601874 = 1 ∧ iter 208 2665733416865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296192601874 ↔ P 2665733416865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1319386097. -/
theorem cell16_meet : iter 30 296192601874 = iter 30 2665733416865 := by
  decide +kernel
/-- Cell 17 at j = 3923: u = 224419 + 3923*262144 = 1028615331, B = 592482430738, arrivals 182/266. -/
theorem cell17_arrivals :
    iter 182 592482430738 = 1 ∧ iter 266 5332341876641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 592482430738 ↔ P 5332341876641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 592482430738 = iter 265 5332341876641 := by
  decide +kernel
/-- Cell 18 at j = 3923: u = 93347 + 3923*524288 = 2056875171, B = 1184760098578, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1184760098578 = 1 ∧ iter 164 10662840887201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1184760098578 ↔ P 10662840887201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 200. -/
theorem cell18_meet : iter 145 1184760098578 = iter 145 10662840887201 := by
  decide +kernel
/-- Cell 28 at j = 3923: u = 409824419 + 3923*452984832 = 1777469320355, B = 1023822328524562, arrivals 245/245. -/
theorem cell28_arrivals :
    iter 245 1023822328524562 = 1 ∧ iter 245 9214400956721057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1023822328524562 ↔ P 9214400956721057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 381339128. -/
theorem cell28_meet : iter 80 1023822328524562 = iter 80 9214400956721057 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3923: [0, 2, 4, 8, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4519378 ≠ iter k 40674401 ∧
    iter k 18081298 ≠ iter k 162731681 ∧
    iter k 72319762 ≠ iter k 650877857 ∧
    iter k 1157181202 ≠ iter k 10414630817 ∧
    iter k 2314268434 ≠ iter k 20828415905 ∧
    iter k 74050727698 ≠ iter k 666456549281 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3923
