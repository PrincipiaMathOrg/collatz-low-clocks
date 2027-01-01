set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1907.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1907, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1907 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1907.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1907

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










/-- Cell 0 at j = 1907: u = 0 + 1907*2 = 3814, B = 2196946, arrivals 156/99. -/
theorem cell0_arrivals :
    iter 156 2196946 = 1 ∧ iter 99 19772513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196946 ↔ P 19772513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2196946 ≠ iter k 19772513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1907: u = 1 + 1907*4 = 7629, B = 4394386, arrivals 84/157. -/
theorem cell1_arrivals :
    iter 84 4394386 = 1 ∧ iter 157 39549473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4394386 ↔ P 39549473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4394386 ≠ iter k 39549473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1907: u = 7 + 1907*8 = 15263, B = 8791570, arrivals 82/166. -/
theorem cell2_arrivals :
    iter 82 8791570 = 1 ∧ iter 166 79124129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8791570 ↔ P 79124129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 8791570 = iter 165 79124129 := by
  decide +kernel
/-- Cell 3 at j = 1907: u = 11 + 1907*16 = 30523, B = 17581330, arrivals 159/83. -/
theorem cell3_arrivals :
    iter 159 17581330 = 1 ∧ iter 83 158231969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17581330 ↔ P 158231969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17581330 = iter 158 158231969 := by
  decide +kernel
/-- Cell 4 at j = 1907: u = 19 + 1907*32 = 61043, B = 35160850, arrivals 130/179. -/
theorem cell4_arrivals :
    iter 130 35160850 = 1 ∧ iter 179 316447649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35160850 ↔ P 316447649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35160850 ≠ iter k 316447649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1907: u = 3 + 1907*64 = 122051, B = 70301458, arrivals 104/142. -/
theorem cell5_arrivals :
    iter 104 70301458 = 1 ∧ iter 142 632713121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70301458 ↔ P 632713121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 70301458 = iter 141 632713121 := by
  decide +kernel
/-- Cell 6 at j = 1907: u = 99 + 1907*128 = 244195, B = 140656402, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 140656402 = 1 ∧ iter 162 1265907617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140656402 ↔ P 1265907617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 3341612. -/
theorem cell6_meet : iter 26 140656402 = iter 26 1265907617 := by
  decide +kernel
/-- Cell 7 at j = 1907: u = 35 + 1907*256 = 488227, B = 281218834, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 281218834 = 1 ∧ iter 125 2530969505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281218834 ↔ P 2530969505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 95018528. -/
theorem cell7_meet : iter 19 281218834 = iter 19 2530969505 := by
  decide +kernel
/-- Cell 8 at j = 1907: u = 419 + 1907*512 = 976803, B = 562638610, arrivals 164/191. -/
theorem cell8_arrivals :
    iter 164 562638610 = 1 ∧ iter 191 5063747489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562638610 ↔ P 5063747489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 562638610 ≠ iter k 5063747489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1907: u = 675 + 1907*1024 = 1953443, B = 1125183250, arrivals 89/192. -/
theorem cell9_arrivals :
    iter 89 1125183250 = 1 ∧ iter 192 10126649249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125183250 ↔ P 10126649249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1125183250 ≠ iter k 10126649249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1907: u = 163 + 1907*2048 = 3905699, B = 2249682706, arrivals 296/155. -/
theorem cell10_arrivals :
    iter 296 2249682706 = 1 ∧ iter 155 20247144353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249682706 ↔ P 20247144353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2249682706 ≠ iter k 20247144353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1907: u = 1187 + 1907*4096 = 7812259, B = 4499861266, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4499861266 = 1 ∧ iter 156 40498751393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4499861266 ↔ P 40498751393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 401798. -/
theorem cell11_meet : iter 61 4499861266 = iter 61 40498751393 := by
  decide +kernel
/-- Cell 12 at j = 1907: u = 7331 + 1907*8192 = 15629475, B = 9002577682, arrivals 176/233. -/
theorem cell12_arrivals :
    iter 176 9002577682 = 1 ∧ iter 233 81023199137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9002577682 ↔ P 81023199137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9002577682 ≠ iter k 81023199137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1907: u = 3235 + 1907*16384 = 31247523, B = 17998573330, arrivals 96/215. -/
theorem cell13_arrivals :
    iter 96 17998573330 = 1 ∧ iter 215 161987159969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17998573330 ↔ P 161987159969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17998573330 ≠ iter k 161987159969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1907: u = 11427 + 1907*32768 = 62500003, B = 36000001810, arrivals 113/197. -/
theorem cell14_arrivals :
    iter 113 36000001810 = 1 ∧ iter 197 324000016289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36000001810 ↔ P 324000016289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 36000001810 = iter 196 324000016289 := by
  decide +kernel
/-- Cell 16 at j = 1907: u = 27811 + 1907*131072 = 249982115, B = 143989698322, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 143989698322 = 1 ∧ iter 145 1295907284897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143989698322 ↔ P 1295907284897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 962100362. -/
theorem cell16_meet : iter 31 143989698322 = iter 31 1295907284897 := by
  decide +kernel
/-- Cell 17 at j = 1907: u = 224419 + 1907*262144 = 500133027, B = 288076623634, arrivals 146/162. -/
theorem cell17_arrivals :
    iter 146 288076623634 = 1 ∧ iter 162 2592689612705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288076623634 ↔ P 2592689612705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 288076623634 = iter 161 2592689612705 := by
  decide +kernel
/-- Cell 18 at j = 1907: u = 93347 + 1907*524288 = 999910563, B = 575948484370, arrivals 131/131. -/
theorem cell18_arrivals :
    iter 131 575948484370 = 1 ∧ iter 131 5183536359329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575948484370 ↔ P 5183536359329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 94, value 85907. -/
theorem cell18_meet : iter 94 575948484370 = iter 94 5183536359329 := by
  decide +kernel
/-- Cell 28 at j = 1907: u = 409824419 + 1907*452984832 = 864251899043, B = 497809093848850, arrivals 290/290. -/
theorem cell28_arrivals :
    iter 290 497809093848850 = 1 ∧ iter 290 4480281844639649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497809093848850 ↔ P 4480281844639649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 101. -/
theorem cell28_meet : iter 272 497809093848850 = iter 272 4480281844639649 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1907: [0, 1, 4, 8, 9, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2196946 ≠ iter k 19772513 ∧
    iter k 4394386 ≠ iter k 39549473 ∧
    iter k 35160850 ≠ iter k 316447649 ∧
    iter k 562638610 ≠ iter k 5063747489 ∧
    iter k 1125183250 ≠ iter k 10126649249 ∧
    iter k 2249682706 ≠ iter k 20247144353 ∧
    iter k 9002577682 ≠ iter k 81023199137 ∧
    iter k 17998573330 ≠ iter k 161987159969 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1907
