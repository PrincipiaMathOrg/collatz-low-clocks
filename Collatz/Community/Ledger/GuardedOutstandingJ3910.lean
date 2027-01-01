set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3910.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3910, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3910 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3910.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3910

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










/-- Cell 0 at j = 3910: u = 0 + 3910*2 = 7820, B = 4504402, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4504402 = 1 ∧ iter 92 40539617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4504402 ↔ P 40539617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 9524. -/
theorem cell0_meet : iter 39 4504402 = iter 39 40539617 := by
  decide +kernel
/-- Cell 1 at j = 3910: u = 1 + 3910*4 = 15641, B = 9009298, arrivals 63/63. -/
theorem cell1_arrivals :
    iter 63 9009298 = 1 ∧ iter 63 81083681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9009298 ↔ P 81083681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 1522037. -/
theorem cell1_meet : iter 20 9009298 = iter 20 81083681 := by
  decide +kernel
/-- Cell 2 at j = 3910: u = 7 + 3910*8 = 31287, B = 18021394, arrivals 205/167. -/
theorem cell2_arrivals :
    iter 205 18021394 = 1 ∧ iter 167 162192545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18021394 ↔ P 162192545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 18021394 = iter 204 162192545 := by
  decide +kernel
/-- Cell 3 at j = 3910: u = 11 + 3910*16 = 62571, B = 36040978, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 36040978 = 1 ∧ iter 130 324368801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36040978 ↔ P 324368801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 70, value 4583. -/
theorem cell3_meet : iter 70 36040978 = iter 70 324368801 := by
  decide +kernel
/-- Cell 4 at j = 3910: u = 19 + 3910*32 = 125139, B = 72080146, arrivals 169/80. -/
theorem cell4_arrivals :
    iter 169 72080146 = 1 ∧ iter 80 648721313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72080146 ↔ P 648721313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72080146 ≠ iter k 648721313 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3910: u = 3 + 3910*64 = 250243, B = 144140050, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 144140050 = 1 ∧ iter 113 1297260449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144140050 ↔ P 1297260449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 9131663. -/
theorem cell5_meet : iter 23 144140050 = iter 23 1297260449 := by
  decide +kernel
/-- Cell 6 at j = 3910: u = 99 + 3910*128 = 500579, B = 288333586, arrivals 171/152. -/
theorem cell6_arrivals :
    iter 171 288333586 = 1 ∧ iter 152 2595002273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288333586 ↔ P 2595002273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 288333586 ≠ iter k 2595002273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3910: u = 35 + 3910*256 = 1000995, B = 576573202, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 576573202 = 1 ∧ iter 72 5189158817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576573202 ↔ P 5189158817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 380495. -/
theorem cell7_meet : iter 28 576573202 = iter 28 5189158817 := by
  decide +kernel
/-- Cell 8 at j = 3910: u = 419 + 3910*512 = 2002339, B = 1153347346, arrivals 135/173. -/
theorem cell8_arrivals :
    iter 135 1153347346 = 1 ∧ iter 173 10380126113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153347346 ↔ P 10380126113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1153347346 = iter 172 10380126113 := by
  decide +kernel
/-- Cell 9 at j = 3910: u = 675 + 3910*1024 = 4004515, B = 2306600722, arrivals 136/193. -/
theorem cell9_arrivals :
    iter 136 2306600722 = 1 ∧ iter 193 20759406497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2306600722 ↔ P 20759406497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2306600722 ≠ iter k 20759406497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3910: u = 163 + 3910*2048 = 8007843, B = 4612517650, arrivals 175/289. -/
theorem cell10_arrivals :
    iter 175 4612517650 = 1 ∧ iter 289 41512658849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4612517650 ↔ P 41512658849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 288, value 2. -/
theorem cell10_meet : iter 288 4612517650 = iter 288 41512658849 := by
  decide +kernel
/-- Cell 11 at j = 3910: u = 1187 + 3910*4096 = 16016547, B = 9225531154, arrivals 168/176. -/
theorem cell11_arrivals :
    iter 168 9225531154 = 1 ∧ iter 176 83029780385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9225531154 ↔ P 83029780385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9225531154 = iter 175 83029780385 := by
  decide +kernel
/-- Cell 12 at j = 3910: u = 7331 + 3910*8192 = 32038051, B = 18453917458, arrivals 104/185. -/
theorem cell12_arrivals :
    iter 104 18453917458 = 1 ∧ iter 185 166085257121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18453917458 ↔ P 166085257121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18453917458 ≠ iter k 166085257121 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3910: u = 3235 + 3910*16384 = 64064675, B = 36901252882, arrivals 121/159. -/
theorem cell13_arrivals :
    iter 121 36901252882 = 1 ∧ iter 159 332111275937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36901252882 ↔ P 332111275937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 36901252882 = iter 158 332111275937 := by
  decide +kernel
/-- Cell 14 at j = 3910: u = 11427 + 3910*32768 = 128134307, B = 73805360914, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 73805360914 = 1 ∧ iter 160 664248248225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73805360914 ↔ P 664248248225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 49370438. -/
theorem cell14_meet : iter 47 73805360914 = iter 47 664248248225 := by
  decide +kernel
/-- Cell 16 at j = 3910: u = 27811 + 3910*131072 = 512519331, B = 295211134738, arrivals 146/276. -/
theorem cell16_arrivals :
    iter 146 295211134738 = 1 ∧ iter 276 2656900212641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295211134738 ↔ P 2656900212641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 275, value 2. -/
theorem cell16_meet : iter 275 295211134738 = iter 275 2656900212641 := by
  decide +kernel
/-- Cell 17 at j = 3910: u = 224419 + 3910*262144 = 1025207459, B = 590519496466, arrivals 125/163. -/
theorem cell17_arrivals :
    iter 125 590519496466 = 1 ∧ iter 163 5314675468193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590519496466 ↔ P 5314675468193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 590519496466 = iter 162 5314675468193 := by
  decide +kernel
/-- Cell 18 at j = 3910: u = 93347 + 3910*524288 = 2050059427, B = 1180834230034, arrivals 175/210. -/
theorem cell18_arrivals :
    iter 175 1180834230034 = 1 ∧ iter 210 10627508070305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180834230034 ↔ P 10627508070305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1180834230034 ≠ iter k 10627508070305 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3910: u = 409824419 + 3910*452984832 = 1771580517539, B = 1020430378102546, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 1020430378102546 = 1 ∧ iter 199 9183873402922913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020430378102546 ↔ P 9183873402922913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 153, value 6041. -/
theorem cell28_meet : iter 153 1020430378102546 = iter 153 9183873402922913 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3910: [4, 6, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 72080146 ≠ iter k 648721313 ∧
    iter k 288333586 ≠ iter k 2595002273 ∧
    iter k 2306600722 ≠ iter k 20759406497 ∧
    iter k 18453917458 ≠ iter k 166085257121 ∧
    iter k 1180834230034 ≠ iter k 10627508070305 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3910
