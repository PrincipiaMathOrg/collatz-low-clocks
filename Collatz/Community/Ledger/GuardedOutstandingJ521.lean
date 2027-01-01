set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 521.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 521, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 521 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 521.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ521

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










/-- Cell 0 at j = 521: u = 0 + 521*2 = 1042, B = 600274, arrivals 124/62. -/
theorem cell0_arrivals :
    iter 124 600274 = 1 ∧ iter 62 5402465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600274 ↔ P 5402465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 600274 = iter 123 5402465 := by
  decide +kernel
/-- Cell 1 at j = 521: u = 1 + 521*4 = 2085, B = 1201042, arrivals 79/147. -/
theorem cell1_arrivals :
    iter 79 1201042 = 1 ∧ iter 147 10809377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201042 ↔ P 10809377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 1201042 = iter 146 10809377 := by
  decide +kernel
/-- Cell 2 at j = 521: u = 7 + 521*8 = 4175, B = 2404882, arrivals 53/80. -/
theorem cell2_arrivals :
    iter 53 2404882 = 1 ∧ iter 80 21643937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2404882 ↔ P 21643937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2404882 ≠ iter k 21643937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 521: u = 11 + 521*16 = 8347, B = 4807954, arrivals 119/89. -/
theorem cell3_arrivals :
    iter 119 4807954 = 1 ∧ iter 89 43271585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4807954 ↔ P 43271585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 118, value 2. -/
theorem cell3_meet : iter 118 4807954 = iter 118 43271585 := by
  decide +kernel
/-- Cell 4 at j = 521: u = 19 + 521*32 = 16691, B = 9614098, arrivals 101/128. -/
theorem cell4_arrivals :
    iter 101 9614098 = 1 ∧ iter 128 86526881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9614098 ↔ P 86526881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 9614098 ≠ iter k 86526881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 521: u = 3 + 521*64 = 33347, B = 19207954, arrivals 129/129. -/
theorem cell5_arrivals :
    iter 129 19207954 = 1 ∧ iter 129 172871585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19207954 ↔ P 172871585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 3245003. -/
theorem cell5_meet : iter 20 19207954 = iter 20 172871585 := by
  decide +kernel
/-- Cell 6 at j = 521: u = 99 + 521*128 = 66787, B = 38469394, arrivals 100/68. -/
theorem cell6_arrivals :
    iter 100 38469394 = 1 ∧ iter 68 346224545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38469394 ↔ P 346224545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 99, value 2. -/
theorem cell6_meet : iter 99 38469394 = iter 99 346224545 := by
  decide +kernel
/-- Cell 7 at j = 521: u = 35 + 521*256 = 133411, B = 76844818, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 76844818 = 1 ∧ iter 101 691603361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76844818 ↔ P 691603361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 11539739. -/
theorem cell7_meet : iter 17 76844818 = iter 17 691603361 := by
  decide +kernel
/-- Cell 8 at j = 521: u = 419 + 521*512 = 267171, B = 153890578, arrivals 102/102. -/
theorem cell8_arrivals :
    iter 102 153890578 = 1 ∧ iter 102 1385015201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153890578 ↔ P 1385015201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 8666120. -/
theorem cell8_meet : iter 20 153890578 = iter 20 1385015201 := by
  decide +kernel
/-- Cell 9 at j = 521: u = 675 + 521*1024 = 534179, B = 307687186, arrivals 225/225. -/
theorem cell9_arrivals :
    iter 225 307687186 = 1 ∧ iter 225 2769184673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307687186 ↔ P 2769184673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 8663474. -/
theorem cell9_meet : iter 21 307687186 = iter 21 2769184673 := by
  decide +kernel
/-- Cell 10 at j = 521: u = 163 + 521*2048 = 1067171, B = 614690578, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 614690578 = 1 ∧ iter 156 5532215201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614690578 ↔ P 5532215201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 166907. -/
theorem cell10_meet : iter 80 614690578 = iter 80 5532215201 := by
  decide +kernel
/-- Cell 11 at j = 521: u = 1187 + 521*4096 = 2135203, B = 1229877010, arrivals 157/124. -/
theorem cell11_arrivals :
    iter 157 1229877010 = 1 ∧ iter 124 11068893089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229877010 ↔ P 11068893089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1229877010 ≠ iter k 11068893089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 521: u = 7331 + 521*8192 = 4275363, B = 2462609170, arrivals 125/247. -/
theorem cell12_arrivals :
    iter 125 2462609170 = 1 ∧ iter 247 22163482529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2462609170 ↔ P 22163482529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 246, value 2. -/
theorem cell12_meet : iter 246 2462609170 = iter 246 22163482529 := by
  decide +kernel
/-- Cell 13 at j = 521: u = 3235 + 521*16384 = 8539299, B = 4918636306, arrivals 145/191. -/
theorem cell13_arrivals :
    iter 145 4918636306 = 1 ∧ iter 191 44267726753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4918636306 ↔ P 44267726753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 4918636306 = iter 190 44267726753 := by
  decide +kernel
/-- Cell 14 at j = 521: u = 11427 + 521*32768 = 17083555, B = 9840127762, arrivals 108/192. -/
theorem cell14_arrivals :
    iter 108 9840127762 = 1 ∧ iter 192 88561149857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9840127762 ↔ P 88561149857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 9840127762 = iter 191 88561149857 := by
  decide +kernel
/-- Cell 16 at j = 521: u = 27811 + 521*131072 = 68316323, B = 39350202130, arrivals 148/148. -/
theorem cell16_arrivals :
    iter 148 39350202130 = 1 ∧ iter 148 354151819169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39350202130 ↔ P 354151819169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 76, value 8687. -/
theorem cell16_meet : iter 76 39350202130 = iter 76 354151819169 := by
  decide +kernel
/-- Cell 17 at j = 521: u = 224419 + 521*262144 = 136801443, B = 78797631250, arrivals 195/133. -/
theorem cell17_arrivals :
    iter 195 78797631250 = 1 ∧ iter 133 709178681249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78797631250 ↔ P 709178681249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 194, value 2. -/
theorem cell17_meet : iter 194 78797631250 = iter 194 709178681249 := by
  decide +kernel
/-- Cell 18 at j = 521: u = 93347 + 521*524288 = 273247395, B = 157390499602, arrivals 299/164. -/
theorem cell18_arrivals :
    iter 299 157390499602 = 1 ∧ iter 164 1416514496417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157390499602 ↔ P 1416514496417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 157390499602 ≠ iter k 1416514496417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 521: u = 409824419 + 521*452984832 = 236414921891, B = 136174995009298, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 136174995009298 = 1 ∧ iter 193 1225574955083681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136174995009298 ↔ P 1225574955083681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 92, value 9027173. -/
theorem cell28_meet : iter 92 136174995009298 = iter 92 1225574955083681 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 521: [2, 4, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2404882 ≠ iter k 21643937 ∧
    iter k 9614098 ≠ iter k 86526881 ∧
    iter k 1229877010 ≠ iter k 11068893089 ∧
    iter k 157390499602 ≠ iter k 1416514496417 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ521
