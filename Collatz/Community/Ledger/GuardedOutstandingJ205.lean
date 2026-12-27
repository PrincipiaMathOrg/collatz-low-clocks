set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 205.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 205, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 205 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 205.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ205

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










/-- Cell 0 at j = 205: u = 0 + 205*2 = 410, B = 236242, arrivals 53/129. -/
theorem cell0_arrivals :
    iter 53 236242 = 1 ∧ iter 129 2126177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236242 ↔ P 2126177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 128, value 2. -/
theorem cell0_meet : iter 128 236242 = iter 128 2126177 := by
  decide +kernel
/-- Cell 1 at j = 205: u = 1 + 205*4 = 821, B = 472978, arrivals 54/195. -/
theorem cell1_arrivals :
    iter 54 472978 = 1 ∧ iter 195 4256801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472978 ↔ P 4256801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 472978 ≠ iter k 4256801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 205: u = 7 + 205*8 = 1647, B = 948754, arrivals 85/158. -/
theorem cell2_arrivals :
    iter 85 948754 = 1 ∧ iter 158 8538785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948754 ↔ P 8538785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 948754 ≠ iter k 8538785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 205: u = 11 + 205*16 = 3291, B = 1895698, arrivals 140/143. -/
theorem cell3_arrivals :
    iter 140 1895698 = 1 ∧ iter 143 17061281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1895698 ↔ P 17061281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1895698 ≠ iter k 17061281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 205: u = 19 + 205*32 = 6579, B = 3789586, arrivals 95/87. -/
theorem cell4_arrivals :
    iter 95 3789586 = 1 ∧ iter 87 34106273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3789586 ↔ P 34106273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 3789586 = iter 94 34106273 := by
  decide +kernel
/-- Cell 5 at j = 205: u = 3 + 205*64 = 13123, B = 7558930, arrivals 107/142. -/
theorem cell5_arrivals :
    iter 107 7558930 = 1 ∧ iter 142 68030369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7558930 ↔ P 68030369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 7558930 ≠ iter k 68030369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 205: u = 99 + 205*128 = 26339, B = 15171346, arrivals 89/89. -/
theorem cell6_arrivals :
    iter 89 15171346 = 1 ∧ iter 89 136542113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15171346 ↔ P 136542113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 54, value 57800. -/
theorem cell6_meet : iter 54 15171346 = iter 54 136542113 := by
  decide +kernel
/-- Cell 7 at j = 205: u = 35 + 205*256 = 52515, B = 30248722, arrivals 79/44. -/
theorem cell7_arrivals :
    iter 79 30248722 = 1 ∧ iter 44 272238497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30248722 ↔ P 272238497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 30248722 ≠ iter k 272238497 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 205: u = 419 + 205*512 = 105379, B = 60698386, arrivals 75/183. -/
theorem cell8_arrivals :
    iter 75 60698386 = 1 ∧ iter 183 546285473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60698386 ↔ P 546285473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 182, value 2. -/
theorem cell8_meet : iter 182 60698386 = iter 182 546285473 := by
  decide +kernel
/-- Cell 9 at j = 205: u = 675 + 205*1024 = 210595, B = 121302802, arrivals 127/157. -/
theorem cell9_arrivals :
    iter 127 121302802 = 1 ∧ iter 157 1091725217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121302802 ↔ P 1091725217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 121302802 = iter 156 1091725217 := by
  decide +kernel
/-- Cell 10 at j = 205: u = 163 + 205*2048 = 420003, B = 241921810, arrivals 109/109. -/
theorem cell10_arrivals :
    iter 109 241921810 = 1 ∧ iter 109 2177296289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241921810 ↔ P 2177296289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 18227. -/
theorem cell10_meet : iter 66 241921810 = iter 66 2177296289 := by
  decide +kernel
/-- Cell 11 at j = 205: u = 1187 + 205*4096 = 840867, B = 484339474, arrivals 167/113. -/
theorem cell11_arrivals :
    iter 167 484339474 = 1 ∧ iter 113 4359055265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484339474 ↔ P 4359055265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 484339474 = iter 166 4359055265 := by
  decide +kernel
/-- Cell 12 at j = 205: u = 7331 + 205*8192 = 1686691, B = 971534098, arrivals 149/195. -/
theorem cell12_arrivals :
    iter 149 971534098 = 1 ∧ iter 195 8743806881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971534098 ↔ P 8743806881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 971534098 = iter 194 8743806881 := by
  decide +kernel
/-- Cell 13 at j = 205: u = 3235 + 205*16384 = 3361955, B = 1936486162, arrivals 115/188. -/
theorem cell13_arrivals :
    iter 115 1936486162 = 1 ∧ iter 188 17428375457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1936486162 ↔ P 17428375457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1936486162 ≠ iter k 17428375457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 205: u = 11427 + 205*32768 = 6728867, B = 3875827474, arrivals 165/81. -/
theorem cell14_arrivals :
    iter 165 3875827474 = 1 ∧ iter 81 34882447265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3875827474 ↔ P 34882447265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 3875827474 = iter 164 34882447265 := by
  decide +kernel
/-- Cell 16 at j = 205: u = 27811 + 205*131072 = 26897571, B = 15493000978, arrivals 172/191. -/
theorem cell16_arrivals :
    iter 172 15493000978 = 1 ∧ iter 191 139437008801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15493000978 ↔ P 139437008801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 15493000978 ≠ iter k 139437008801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 205: u = 224419 + 205*262144 = 53963939, B = 31083228946, arrivals 100/135. -/
theorem cell17_arrivals :
    iter 100 31083228946 = 1 ∧ iter 135 279749060513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31083228946 ↔ P 279749060513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 31083228946 ≠ iter k 279749060513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 205: u = 93347 + 205*524288 = 107572387, B = 61961694994, arrivals 120/185. -/
theorem cell18_arrivals :
    iter 120 61961694994 = 1 ∧ iter 185 557655254945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61961694994 ↔ P 557655254945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 61961694994 ≠ iter k 557655254945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 205: u = 409824419 + 205*452984832 = 93271714979, B = 53724507827986, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 53724507827986 = 1 ∧ iter 206 483520570451873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53724507827986 ↔ P 483520570451873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 142, value 24122. -/
theorem cell28_meet : iter 142 53724507827986 = iter 142 483520570451873 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 205: [1, 2, 3, 5, 7, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 472978 ≠ iter k 4256801 ∧
    iter k 948754 ≠ iter k 8538785 ∧
    iter k 1895698 ≠ iter k 17061281 ∧
    iter k 7558930 ≠ iter k 68030369 ∧
    iter k 30248722 ≠ iter k 272238497 ∧
    iter k 1936486162 ≠ iter k 17428375457 ∧
    iter k 15493000978 ≠ iter k 139437008801 ∧
    iter k 31083228946 ≠ iter k 279749060513 ∧
    iter k 61961694994 ≠ iter k 557655254945 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ205
