set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3188.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3188, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3188 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3188.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3188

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










/-- Cell 0 at j = 3188: u = 0 + 3188*2 = 6376, B = 3672658, arrivals 179/114. -/
theorem cell0_arrivals :
    iter 179 3672658 = 1 ∧ iter 114 33053921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3672658 ↔ P 33053921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3672658 ≠ iter k 33053921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3188: u = 1 + 3188*4 = 12753, B = 7345810, arrivals 80/107. -/
theorem cell1_arrivals :
    iter 80 7345810 = 1 ∧ iter 107 66112289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7345810 ↔ P 66112289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7345810 ≠ iter k 66112289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3188: u = 7 + 3188*8 = 25511, B = 14694418, arrivals 135/81. -/
theorem cell2_arrivals :
    iter 135 14694418 = 1 ∧ iter 81 132249761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14694418 ↔ P 132249761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14694418 = iter 134 132249761 := by
  decide +kernel
/-- Cell 3 at j = 3188: u = 11 + 3188*16 = 51019, B = 29387026, arrivals 182/136. -/
theorem cell3_arrivals :
    iter 182 29387026 = 1 ∧ iter 136 264483233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29387026 ↔ P 264483233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 29387026 = iter 181 264483233 := by
  decide +kernel
/-- Cell 4 at j = 3188: u = 19 + 3188*32 = 102035, B = 58772242, arrivals 118/137. -/
theorem cell4_arrivals :
    iter 118 58772242 = 1 ∧ iter 137 528950177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58772242 ↔ P 528950177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58772242 ≠ iter k 528950177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3188: u = 3 + 3188*64 = 204035, B = 117524242, arrivals 119/195. -/
theorem cell5_arrivals :
    iter 119 117524242 = 1 ∧ iter 195 1057718177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117524242 ↔ P 1057718177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 194, value 2. -/
theorem cell5_meet : iter 194 117524242 = iter 194 1057718177 := by
  decide +kernel
/-- Cell 6 at j = 3188: u = 99 + 3188*128 = 408163, B = 235101970, arrivals 85/139. -/
theorem cell6_arrivals :
    iter 85 235101970 = 1 ∧ iter 139 2115917729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235101970 ↔ P 2115917729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 235101970 = iter 138 2115917729 := by
  decide +kernel
/-- Cell 7 at j = 3188: u = 35 + 3188*256 = 816163, B = 470109970, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 470109970 = 1 ∧ iter 113 4230989729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470109970 ↔ P 4230989729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47064080. -/
theorem cell7_meet : iter 16 470109970 = iter 16 4230989729 := by
  decide +kernel
/-- Cell 8 at j = 3188: u = 419 + 3188*512 = 1632675, B = 940420882, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 940420882 = 1 ∧ iter 122 8463787937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940420882 ↔ P 8463787937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 51, value 353855. -/
theorem cell8_meet : iter 51 940420882 = iter 51 8463787937 := by
  decide +kernel
/-- Cell 9 at j = 3188: u = 675 + 3188*1024 = 3265187, B = 1880747794, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1880747794 = 1 ∧ iter 188 16926730145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1880747794 ↔ P 16926730145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 15356. -/
theorem cell9_meet : iter 112 1880747794 = iter 112 16926730145 := by
  decide +kernel
/-- Cell 10 at j = 3188: u = 163 + 3188*2048 = 6529187, B = 3760811794, arrivals 189/181. -/
theorem cell10_arrivals :
    iter 189 3760811794 = 1 ∧ iter 181 33847306145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3760811794 ↔ P 33847306145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 3760811794 = iter 188 33847306145 := by
  decide +kernel
/-- Cell 11 at j = 3188: u = 1187 + 3188*4096 = 13059235, B = 7522119442, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7522119442 = 1 ∧ iter 125 67699074977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7522119442 ↔ P 67699074977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 79424435. -/
theorem cell11_meet : iter 24 7522119442 = iter 24 67699074977 := by
  decide +kernel
/-- Cell 12 at j = 3188: u = 7331 + 3188*8192 = 26123427, B = 15047094034, arrivals 91/221. -/
theorem cell12_arrivals :
    iter 91 15047094034 = 1 ∧ iter 221 135423846305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15047094034 ↔ P 135423846305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 15047094034 = iter 220 135423846305 := by
  decide +kernel
/-- Cell 13 at j = 3188: u = 3235 + 3188*16384 = 52235427, B = 30087606034, arrivals 230/154. -/
theorem cell13_arrivals :
    iter 230 30087606034 = 1 ∧ iter 154 270788454305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30087606034 ↔ P 270788454305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 30087606034 = iter 229 270788454305 := by
  decide +kernel
/-- Cell 14 at j = 3188: u = 11427 + 3188*32768 = 104475811, B = 60178067218, arrivals 128/193. -/
theorem cell14_arrivals :
    iter 128 60178067218 = 1 ∧ iter 193 541602604961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60178067218 ↔ P 541602604961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60178067218 ≠ iter k 541602604961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3188: u = 27811 + 3188*131072 = 417885347, B = 240701959954, arrivals 195/141. -/
theorem cell16_arrivals :
    iter 195 240701959954 = 1 ∧ iter 141 2166317639585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240701959954 ↔ P 2166317639585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 240701959954 = iter 194 2166317639585 := by
  decide +kernel
/-- Cell 17 at j = 3188: u = 224419 + 3188*262144 = 835939491, B = 481501146898, arrivals 150/158. -/
theorem cell17_arrivals :
    iter 150 481501146898 = 1 ∧ iter 158 4333510322081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481501146898 ↔ P 4333510322081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 481501146898 = iter 157 4333510322081 := by
  decide +kernel
/-- Cell 18 at j = 3188: u = 93347 + 3188*524288 = 1671523491, B = 962797530898, arrivals 113/197. -/
theorem cell18_arrivals :
    iter 113 962797530898 = 1 ∧ iter 197 8665177778081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962797530898 ↔ P 8665177778081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 962797530898 = iter 196 8665177778081 := by
  decide +kernel
/-- Cell 28 at j = 3188: u = 409824419 + 3188*452984832 = 1444525468835, B = 832046670049042, arrivals 362/140. -/
theorem cell28_arrivals :
    iter 362 832046670049042 = 1 ∧ iter 140 7488420030441377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832046670049042 ↔ P 7488420030441377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 361, value 2. -/
theorem cell28_meet : iter 361 832046670049042 = iter 361 7488420030441377 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3188: [0, 1, 4, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3672658 ≠ iter k 33053921 ∧
    iter k 7345810 ≠ iter k 66112289 ∧
    iter k 58772242 ≠ iter k 528950177 ∧
    iter k 60178067218 ≠ iter k 541602604961 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3188
