set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3275.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3275, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3275 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3275.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3275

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










/-- Cell 0 at j = 3275: u = 0 + 3275*2 = 6550, B = 3772882, arrivals 76/79. -/
theorem cell0_arrivals :
    iter 76 3772882 = 1 ∧ iter 79 33955937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3772882 ↔ P 33955937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3772882 ≠ iter k 33955937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3275: u = 1 + 3275*4 = 13101, B = 7546258, arrivals 115/180. -/
theorem cell1_arrivals :
    iter 115 7546258 = 1 ∧ iter 180 67916321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7546258 ↔ P 67916321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7546258 ≠ iter k 67916321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3275: u = 7 + 3275*8 = 26207, B = 15095314, arrivals 78/127. -/
theorem cell2_arrivals :
    iter 78 15095314 = 1 ∧ iter 127 135857825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15095314 ↔ P 135857825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15095314 ≠ iter k 135857825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3275: u = 11 + 3275*16 = 52411, B = 30188818, arrivals 155/182. -/
theorem cell3_arrivals :
    iter 155 30188818 = 1 ∧ iter 182 271699361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30188818 ↔ P 271699361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30188818 ≠ iter k 271699361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3275: u = 19 + 3275*32 = 104819, B = 60375826, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 60375826 = 1 ∧ iter 156 543382433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60375826 ↔ P 543382433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 2879. -/
theorem cell4_meet : iter 73 60375826 = iter 73 543382433 := by
  decide +kernel
/-- Cell 5 at j = 3275: u = 3 + 3275*64 = 209603, B = 120731410, arrivals 108/184. -/
theorem cell5_arrivals :
    iter 108 120731410 = 1 ∧ iter 184 1086582689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120731410 ↔ P 1086582689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 120731410 = iter 183 1086582689 := by
  decide +kernel
/-- Cell 6 at j = 3275: u = 99 + 3275*128 = 419299, B = 241516306, arrivals 204/147. -/
theorem cell6_arrivals :
    iter 204 241516306 = 1 ∧ iter 147 2173646753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241516306 ↔ P 2173646753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 241516306 ≠ iter k 2173646753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3275: u = 35 + 3275*256 = 838435, B = 482938642, arrivals 159/148. -/
theorem cell7_arrivals :
    iter 159 482938642 = 1 ∧ iter 148 4346447777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482938642 ↔ P 4346447777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 482938642 ≠ iter k 4346447777 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3275: u = 419 + 3275*512 = 1677219, B = 966078226, arrivals 149/160. -/
theorem cell8_arrivals :
    iter 149 966078226 = 1 ∧ iter 160 8694704033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966078226 ↔ P 8694704033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 966078226 ≠ iter k 8694704033 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3275: u = 675 + 3275*1024 = 3354275, B = 1932062482, arrivals 142/85. -/
theorem cell9_arrivals :
    iter 142 1932062482 = 1 ∧ iter 85 17388562337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1932062482 ↔ P 17388562337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1932062482 ≠ iter k 17388562337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3275: u = 163 + 3275*2048 = 6707363, B = 3863441170, arrivals 86/89. -/
theorem cell10_arrivals :
    iter 86 3863441170 = 1 ∧ iter 89 34770970529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3863441170 ↔ P 34770970529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3863441170 ≠ iter k 34770970529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3275: u = 1187 + 3275*4096 = 13415587, B = 7727378194, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 7727378194 = 1 ∧ iter 125 69546403745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7727378194 ↔ P 69546403745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 4084193. -/
theorem cell11_meet : iter 41 7727378194 = iter 41 69546403745 := by
  decide +kernel
/-- Cell 12 at j = 3275: u = 7331 + 3275*8192 = 26836131, B = 15457611538, arrivals 172/164. -/
theorem cell12_arrivals :
    iter 172 15457611538 = 1 ∧ iter 164 139118503841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15457611538 ↔ P 139118503841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15457611538 = iter 171 139118503841 := by
  decide +kernel
/-- Cell 13 at j = 3275: u = 3235 + 3275*16384 = 53660835, B = 30908641042, arrivals 119/165. -/
theorem cell13_arrivals :
    iter 119 30908641042 = 1 ∧ iter 165 278177769377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30908641042 ↔ P 278177769377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 30908641042 = iter 164 278177769377 := by
  decide +kernel
/-- Cell 14 at j = 3275: u = 11427 + 3275*32768 = 107326627, B = 61820137234, arrivals 155/277. -/
theorem cell14_arrivals :
    iter 155 61820137234 = 1 ∧ iter 277 556381235105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61820137234 ↔ P 556381235105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 276, value 2. -/
theorem cell14_meet : iter 276 61820137234 = iter 276 556381235105 := by
  decide +kernel
/-- Cell 16 at j = 3275: u = 27811 + 3275*131072 = 429288611, B = 247270240018, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 247270240018 = 1 ∧ iter 233 2225432160161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247270240018 ↔ P 2225432160161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 68841380. -/
theorem cell16_meet : iter 34 247270240018 = iter 34 2225432160161 := by
  decide +kernel
/-- Cell 17 at j = 3275: u = 224419 + 3275*262144 = 858746019, B = 494637707026, arrivals 169/177. -/
theorem cell17_arrivals :
    iter 169 494637707026 = 1 ∧ iter 177 4451739363233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494637707026 ↔ P 4451739363233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 2. -/
theorem cell17_meet : iter 176 494637707026 = iter 176 4451739363233 := by
  decide +kernel
/-- Cell 18 at j = 3275: u = 93347 + 3275*524288 = 1717136547, B = 989070651154, arrivals 124/178. -/
theorem cell18_arrivals :
    iter 124 989070651154 = 1 ∧ iter 178 8901635860385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989070651154 ↔ P 8901635860385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 989070651154 = iter 177 8901635860385 := by
  decide +kernel
/-- Cell 28 at j = 3275: u = 409824419 + 3275*452984832 = 1483935149219, B = 854746645950226, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 854746645950226 = 1 ∧ iter 175 7692719813552033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854746645950226 ↔ P 7692719813552033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 112940948684. -/
theorem cell28_meet : iter 43 854746645950226 = iter 43 7692719813552033 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3275: [0, 1, 2, 3, 6, 7, 8, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3772882 ≠ iter k 33955937 ∧
    iter k 7546258 ≠ iter k 67916321 ∧
    iter k 15095314 ≠ iter k 135857825 ∧
    iter k 30188818 ≠ iter k 271699361 ∧
    iter k 241516306 ≠ iter k 2173646753 ∧
    iter k 482938642 ≠ iter k 4346447777 ∧
    iter k 966078226 ≠ iter k 8694704033 ∧
    iter k 1932062482 ≠ iter k 17388562337 ∧
    iter k 3863441170 ≠ iter k 34770970529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3275
