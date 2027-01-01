set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 99.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 99, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 99 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 99.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ99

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










/-- Cell 0 at j = 99: u = 0 + 99*2 = 198, B = 114130, arrivals 128/71. -/
theorem cell0_arrivals :
    iter 128 114130 = 1 ∧ iter 71 1027169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114130 ↔ P 1027169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 114130 ≠ iter k 1027169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 99: u = 1 + 99*4 = 397, B = 228754, arrivals 102/137. -/
theorem cell1_arrivals :
    iter 102 228754 = 1 ∧ iter 137 2058785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228754 ↔ P 2058785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 228754 ≠ iter k 2058785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 99: u = 7 + 99*8 = 799, B = 460306, arrivals 130/176. -/
theorem cell2_arrivals :
    iter 130 460306 = 1 ∧ iter 176 4142753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460306 ↔ P 4142753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 460306 = iter 175 4142753 := by
  decide +kernel
/-- Cell 3 at j = 99: u = 11 + 99*16 = 1595, B = 918802, arrivals 74/112. -/
theorem cell3_arrivals :
    iter 74 918802 = 1 ∧ iter 112 8269217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918802 ↔ P 8269217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 918802 = iter 111 8269217 := by
  decide +kernel
/-- Cell 4 at j = 99: u = 19 + 99*32 = 3187, B = 1835794, arrivals 113/124. -/
theorem cell4_arrivals :
    iter 113 1835794 = 1 ∧ iter 124 16522145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1835794 ↔ P 16522145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1835794 ≠ iter k 16522145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 99: u = 3 + 99*64 = 6339, B = 3651346, arrivals 76/128. -/
theorem cell5_arrivals :
    iter 76 3651346 = 1 ∧ iter 128 32862113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3651346 ↔ P 32862113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 127, value 2. -/
theorem cell5_meet : iter 127 3651346 = iter 127 32862113 := by
  decide +kernel
/-- Cell 6 at j = 99: u = 99 + 99*128 = 12771, B = 7356178, arrivals 77/96. -/
theorem cell6_arrivals :
    iter 77 7356178 = 1 ∧ iter 96 66205601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7356178 ↔ P 66205601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7356178 ≠ iter k 66205601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 99: u = 35 + 99*256 = 25379, B = 14618386, arrivals 97/173. -/
theorem cell7_arrivals :
    iter 97 14618386 = 1 ∧ iter 173 131565473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14618386 ↔ P 131565473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 172, value 2. -/
theorem cell7_meet : iter 172 14618386 = iter 172 131565473 := by
  decide +kernel
/-- Cell 8 at j = 99: u = 419 + 99*512 = 51107, B = 29437714, arrivals 71/117. -/
theorem cell8_arrivals :
    iter 71 29437714 = 1 ∧ iter 117 264939425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29437714 ↔ P 264939425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 116, value 2. -/
theorem cell8_meet : iter 116 29437714 = iter 116 264939425 := by
  decide +kernel
/-- Cell 9 at j = 99: u = 675 + 99*1024 = 102051, B = 58781458, arrivals 137/145. -/
theorem cell9_arrivals :
    iter 137 58781458 = 1 ∧ iter 145 529033121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58781458 ↔ P 529033121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 144, value 2. -/
theorem cell9_meet : iter 144 58781458 = iter 144 529033121 := by
  decide +kernel
/-- Cell 10 at j = 99: u = 163 + 99*2048 = 202915, B = 116879122, arrivals 100/84. -/
theorem cell10_arrivals :
    iter 100 116879122 = 1 ∧ iter 84 1051912097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116879122 ↔ P 1051912097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 2. -/
theorem cell10_meet : iter 99 116879122 = iter 99 1051912097 := by
  decide +kernel
/-- Cell 11 at j = 99: u = 1187 + 99*4096 = 406691, B = 234254098, arrivals 166/177. -/
theorem cell11_arrivals :
    iter 166 234254098 = 1 ∧ iter 177 2108286881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234254098 ↔ P 2108286881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 234254098 ≠ iter k 2108286881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 99: u = 7331 + 99*8192 = 818339, B = 471363346, arrivals 186/205. -/
theorem cell12_arrivals :
    iter 186 471363346 = 1 ∧ iter 205 4242270113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471363346 ↔ P 4242270113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 471363346 ≠ iter k 4242270113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 99: u = 3235 + 99*16384 = 1625251, B = 936144658, arrivals 84/206. -/
theorem cell13_arrivals :
    iter 84 936144658 = 1 ∧ iter 206 8425301921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936144658 ↔ P 8425301921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 936144658 = iter 205 8425301921 := by
  decide +kernel
/-- Cell 14 at j = 99: u = 11427 + 99*32768 = 3255459, B = 1875144466, arrivals 180/169. -/
theorem cell14_arrivals :
    iter 180 1875144466 = 1 ∧ iter 169 16876300193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1875144466 ↔ P 16876300193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1875144466 ≠ iter k 16876300193 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 99: u = 27811 + 99*131072 = 13003939, B = 7490268946, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 7490268946 = 1 ∧ iter 182 67412420513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7490268946 ↔ P 67412420513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 22243538. -/
theorem cell16_meet : iter 29 7490268946 = iter 29 67412420513 := by
  decide +kernel
/-- Cell 17 at j = 99: u = 224419 + 99*262144 = 26176675, B = 15077764882, arrivals 137/267. -/
theorem cell17_arrivals :
    iter 137 15077764882 = 1 ∧ iter 267 135699883937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15077764882 ↔ P 135699883937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 266, value 2. -/
theorem cell17_meet : iter 266 15077764882 = iter 266 135699883937 := by
  decide +kernel
/-- Cell 18 at j = 99: u = 93347 + 99*524288 = 51997859, B = 29950766866, arrivals 92/141. -/
theorem cell18_arrivals :
    iter 92 29950766866 = 1 ∧ iter 141 269556901793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29950766866 ↔ P 269556901793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 29950766866 ≠ iter k 269556901793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 99: u = 409824419 + 99*452984832 = 45255322787, B = 26067065925394, arrivals 189/235. -/
theorem cell28_arrivals :
    iter 189 26067065925394 = 1 ∧ iter 235 234603593328545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26067065925394 ↔ P 234603593328545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 26067065925394 = iter 234 234603593328545 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 99: [0, 1, 4, 6, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 114130 ≠ iter k 1027169 ∧
    iter k 228754 ≠ iter k 2058785 ∧
    iter k 1835794 ≠ iter k 16522145 ∧
    iter k 7356178 ≠ iter k 66205601 ∧
    iter k 234254098 ≠ iter k 2108286881 ∧
    iter k 471363346 ≠ iter k 4242270113 ∧
    iter k 1875144466 ≠ iter k 16876300193 ∧
    iter k 29950766866 ≠ iter k 269556901793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ99
