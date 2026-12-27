set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2832.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2832, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2832 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2832.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2832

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










/-- Cell 0 at j = 2832: u = 0 + 2832*2 = 5664, B = 3262546, arrivals 117/120. -/
theorem cell0_arrivals :
    iter 117 3262546 = 1 ∧ iter 120 29362913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3262546 ↔ P 29362913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3262546 ≠ iter k 29362913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2832: u = 1 + 2832*4 = 11329, B = 6525586, arrivals 129/80. -/
theorem cell1_arrivals :
    iter 129 6525586 = 1 ∧ iter 80 58730273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6525586 ↔ P 58730273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6525586 ≠ iter k 58730273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2832: u = 7 + 2832*8 = 22663, B = 13053970, arrivals 195/130. -/
theorem cell2_arrivals :
    iter 195 13053970 = 1 ∧ iter 130 117485729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13053970 ↔ P 117485729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13053970 ≠ iter k 117485729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2832: u = 11 + 2832*16 = 45323, B = 26106130, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 26106130 = 1 ∧ iter 131 234955169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26106130 ↔ P 234955169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 14735. -/
theorem cell3_meet : iter 52 26106130 = iter 52 234955169 := by
  decide +kernel
/-- Cell 4 at j = 2832: u = 19 + 2832*32 = 90643, B = 52210450, arrivals 132/140. -/
theorem cell4_arrivals :
    iter 132 52210450 = 1 ∧ iter 140 469894049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52210450 ↔ P 469894049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52210450 = iter 139 469894049 := by
  decide +kernel
/-- Cell 5 at j = 2832: u = 3 + 2832*64 = 181251, B = 104400658, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 104400658 = 1 ∧ iter 125 939605921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104400658 ↔ P 939605921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 861131. -/
theorem cell5_meet : iter 83 104400658 = iter 83 939605921 := by
  decide +kernel
/-- Cell 6 at j = 2832: u = 99 + 2832*128 = 362595, B = 208854802, arrivals 126/104. -/
theorem cell6_arrivals :
    iter 126 208854802 = 1 ∧ iter 104 1879693217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208854802 ↔ P 1879693217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 208854802 = iter 125 1879693217 := by
  decide +kernel
/-- Cell 7 at j = 2832: u = 35 + 2832*256 = 725027, B = 417615634, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 417615634 = 1 ∧ iter 105 3758540705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417615634 ↔ P 3758540705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41808719. -/
theorem cell7_meet : iter 16 417615634 = iter 16 3758540705 := by
  decide +kernel
/-- Cell 8 at j = 2832: u = 419 + 2832*512 = 1450403, B = 835432210, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 835432210 = 1 ∧ iter 182 7518889889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835432210 ↔ P 7518889889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 62728166. -/
theorem cell8_meet : iter 18 835432210 = iter 18 7518889889 := by
  decide +kernel
/-- Cell 9 at j = 2832: u = 675 + 2832*1024 = 2900643, B = 1670770450, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1670770450 = 1 ∧ iter 137 15036934049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1670770450 ↔ P 15036934049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 1257329. -/
theorem cell9_meet : iter 50 1670770450 = iter 50 15036934049 := by
  decide +kernel
/-- Cell 10 at j = 2832: u = 163 + 2832*2048 = 5800099, B = 3340857106, arrivals 89/295. -/
theorem cell10_arrivals :
    iter 89 3340857106 = 1 ∧ iter 295 30067713953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3340857106 ↔ P 30067713953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 294, value 2. -/
theorem cell10_meet : iter 294 3340857106 = iter 294 30067713953 := by
  decide +kernel
/-- Cell 11 at j = 2832: u = 1187 + 2832*4096 = 11601059, B = 6682210066, arrivals 139/128. -/
theorem cell11_arrivals :
    iter 139 6682210066 = 1 ∧ iter 128 60139890593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6682210066 ↔ P 60139890593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6682210066 ≠ iter k 60139890593 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2832: u = 7331 + 2832*8192 = 23207075, B = 13367275282, arrivals 159/186. -/
theorem cell12_arrivals :
    iter 159 13367275282 = 1 ∧ iter 186 120305477537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13367275282 ↔ P 120305477537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13367275282 ≠ iter k 120305477537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2832: u = 3235 + 2832*16384 = 46402723, B = 26727968530, arrivals 133/187. -/
theorem cell13_arrivals :
    iter 133 26727968530 = 1 ∧ iter 187 240551716769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26727968530 ↔ P 240551716769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 26727968530 = iter 186 240551716769 := by
  decide +kernel
/-- Cell 14 at j = 2832: u = 11427 + 2832*32768 = 92810403, B = 53458792210, arrivals 142/207. -/
theorem cell14_arrivals :
    iter 142 53458792210 = 1 ∧ iter 207 481129129889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53458792210 ↔ P 481129129889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53458792210 ≠ iter k 481129129889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2832: u = 27811 + 2832*131072 = 371223715, B = 213824859922, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 213824859922 = 1 ∧ iter 198 1924423739297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213824859922 ↔ P 1924423739297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 209. -/
theorem cell16_meet : iter 171 213824859922 = iter 171 1924423739297 := by
  decide +kernel
/-- Cell 17 at j = 2832: u = 224419 + 2832*262144 = 742616227, B = 427746946834, arrivals 134/161. -/
theorem cell17_arrivals :
    iter 134 427746946834 = 1 ∧ iter 161 3849722521505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427746946834 ↔ P 3849722521505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 427746946834 ≠ iter k 3849722521505 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2832: u = 93347 + 2832*524288 = 1484876963, B = 855289130770, arrivals 200/173. -/
theorem cell18_arrivals :
    iter 200 855289130770 = 1 ∧ iter 173 7697602176929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855289130770 ↔ P 7697602176929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 855289130770 ≠ iter k 7697602176929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2832: u = 409824419 + 2832*452984832 = 1283262868643, B = 739159412338450, arrivals 327/327. -/
theorem cell28_arrivals :
    iter 327 739159412338450 = 1 ∧ iter 327 6652434711046049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739159412338450 ↔ P 6652434711046049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 260447905910. -/
theorem cell28_meet : iter 40 739159412338450 = iter 40 6652434711046049 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2832: [0, 1, 2, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3262546 ≠ iter k 29362913 ∧
    iter k 6525586 ≠ iter k 58730273 ∧
    iter k 13053970 ≠ iter k 117485729 ∧
    iter k 6682210066 ≠ iter k 60139890593 ∧
    iter k 13367275282 ≠ iter k 120305477537 ∧
    iter k 53458792210 ≠ iter k 481129129889 ∧
    iter k 427746946834 ≠ iter k 3849722521505 ∧
    iter k 855289130770 ≠ iter k 7697602176929 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2832
