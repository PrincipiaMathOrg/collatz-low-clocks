set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 709.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 709, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 709 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 709.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ709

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










/-- Cell 0 at j = 709: u = 0 + 709*2 = 1418, B = 816850, arrivals 61/61. -/
theorem cell0_arrivals :
    iter 61 816850 = 1 ∧ iter 61 7351649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816850 ↔ P 7351649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 1820. -/
theorem cell0_meet : iter 31 816850 = iter 31 7351649 := by
  decide +kernel
/-- Cell 1 at j = 709: u = 1 + 709*4 = 2837, B = 1634194, arrivals 116/143. -/
theorem cell1_arrivals :
    iter 116 1634194 = 1 ∧ iter 143 14707745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1634194 ↔ P 14707745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1634194 ≠ iter k 14707745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 709: u = 7 + 709*8 = 5679, B = 3271186, arrivals 71/258. -/
theorem cell2_arrivals :
    iter 71 3271186 = 1 ∧ iter 258 29440673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3271186 ↔ P 29440673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3271186 ≠ iter k 29440673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 709: u = 11 + 709*16 = 11355, B = 6540562, arrivals 99/72. -/
theorem cell3_arrivals :
    iter 99 6540562 = 1 ∧ iter 72 58865057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6540562 ↔ P 58865057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6540562 ≠ iter k 58865057 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 709: u = 19 + 709*32 = 22707, B = 13079314, arrivals 73/138. -/
theorem cell4_arrivals :
    iter 73 13079314 = 1 ∧ iter 138 117713825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13079314 ↔ P 117713825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13079314 ≠ iter k 117713825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 709: u = 3 + 709*64 = 45379, B = 26138386, arrivals 177/177. -/
theorem cell5_arrivals :
    iter 177 26138386 = 1 ∧ iter 177 235245473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26138386 ↔ P 235245473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 398324. -/
theorem cell5_meet : iter 52 26138386 = iter 52 235245473 := by
  decide +kernel
/-- Cell 6 at j = 709: u = 99 + 709*128 = 90851, B = 52330258, arrivals 224/178. -/
theorem cell6_arrivals :
    iter 224 52330258 = 1 ∧ iter 178 470972321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52330258 ↔ P 470972321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 223, value 2. -/
theorem cell6_meet : iter 223 52330258 = iter 223 470972321 := by
  decide +kernel
/-- Cell 7 at j = 709: u = 35 + 709*256 = 181539, B = 104566546, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 104566546 = 1 ∧ iter 122 941098913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104566546 ↔ P 941098913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 18864515. -/
theorem cell7_meet : iter 31 104566546 = iter 31 941098913 := by
  decide +kernel
/-- Cell 8 at j = 709: u = 419 + 709*512 = 363427, B = 209334034, arrivals 69/104. -/
theorem cell8_arrivals :
    iter 69 209334034 = 1 ∧ iter 104 1884006305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209334034 ↔ P 1884006305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 209334034 ≠ iter k 1884006305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 709: u = 675 + 709*1024 = 726691, B = 418574098, arrivals 227/227. -/
theorem cell9_arrivals :
    iter 227 418574098 = 1 ∧ iter 227 3767166881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418574098 ↔ P 3767166881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 932267. -/
theorem cell9_meet : iter 31 418574098 = iter 31 3767166881 := by
  decide +kernel
/-- Cell 10 at j = 709: u = 163 + 709*2048 = 1452195, B = 836464402, arrivals 152/182. -/
theorem cell10_arrivals :
    iter 152 836464402 = 1 ∧ iter 182 7528179617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836464402 ↔ P 7528179617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 181, value 2. -/
theorem cell10_meet : iter 181 836464402 = iter 181 7528179617 := by
  decide +kernel
/-- Cell 11 at j = 709: u = 1187 + 709*4096 = 2905251, B = 1673424658, arrivals 210/91. -/
theorem cell11_arrivals :
    iter 210 1673424658 = 1 ∧ iter 91 15060821921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1673424658 ↔ P 15060821921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1673424658 ≠ iter k 15060821921 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 709: u = 7331 + 709*8192 = 5815459, B = 3349704466, arrivals 127/192. -/
theorem cell12_arrivals :
    iter 127 3349704466 = 1 ∧ iter 192 30147340193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3349704466 ↔ P 30147340193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3349704466 ≠ iter k 30147340193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 709: u = 3235 + 709*16384 = 11619491, B = 6692826898, arrivals 93/155. -/
theorem cell13_arrivals :
    iter 93 6692826898 = 1 ∧ iter 155 60235442081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6692826898 ↔ P 60235442081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 154, value 2. -/
theorem cell13_meet : iter 154 6692826898 = iter 154 60235442081 := by
  decide +kernel
/-- Cell 14 at j = 709: u = 11427 + 709*32768 = 23243939, B = 13388508946, arrivals 129/129. -/
theorem cell14_arrivals :
    iter 129 13388508946 = 1 ∧ iter 129 120496580513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13388508946 ↔ P 120496580513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 82, value 908840. -/
theorem cell14_meet : iter 82 13388508946 = iter 82 120496580513 := by
  decide +kernel
/-- Cell 16 at j = 709: u = 27811 + 709*131072 = 92957859, B = 53543726866, arrivals 169/158. -/
theorem cell16_arrivals :
    iter 169 53543726866 = 1 ∧ iter 158 481893541793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53543726866 ↔ P 481893541793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 53543726866 ≠ iter k 481893541793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 709: u = 224419 + 709*262144 = 186084515, B = 107184680722, arrivals 113/197. -/
theorem cell17_arrivals :
    iter 113 107184680722 = 1 ∧ iter 197 964662126497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107184680722 ↔ P 964662126497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 107184680722 = iter 196 964662126497 := by
  decide +kernel
/-- Cell 18 at j = 709: u = 93347 + 709*524288 = 371813539, B = 214164598546, arrivals 87/217. -/
theorem cell18_arrivals :
    iter 87 214164598546 = 1 ∧ iter 217 1927481386913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214164598546 ↔ P 1927481386913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 216, value 2. -/
theorem cell18_meet : iter 216 214164598546 = iter 216 1927481386913 := by
  decide +kernel
/-- Cell 28 at j = 709: u = 409824419 + 709*452984832 = 321576070307, B = 185227816496914, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 185227816496914 = 1 ∧ iter 222 1667050348472225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185227816496914 ↔ P 1667050348472225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 64, value 2067398165. -/
theorem cell28_meet : iter 64 185227816496914 = iter 64 1667050348472225 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 709: [1, 2, 3, 4, 8, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1634194 ≠ iter k 14707745 ∧
    iter k 3271186 ≠ iter k 29440673 ∧
    iter k 6540562 ≠ iter k 58865057 ∧
    iter k 13079314 ≠ iter k 117713825 ∧
    iter k 209334034 ≠ iter k 1884006305 ∧
    iter k 1673424658 ≠ iter k 15060821921 ∧
    iter k 3349704466 ≠ iter k 30147340193 ∧
    iter k 53543726866 ≠ iter k 481893541793 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ709
