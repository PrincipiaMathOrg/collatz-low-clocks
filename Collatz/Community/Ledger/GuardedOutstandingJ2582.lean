set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2582.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2582, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2582 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2582.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2582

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










/-- Cell 0 at j = 2582: u = 0 + 2582*2 = 5164, B = 2974546, arrivals 139/185. -/
theorem cell0_arrivals :
    iter 139 2974546 = 1 ∧ iter 185 26770913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2974546 ↔ P 26770913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 2974546 = iter 184 26770913 := by
  decide +kernel
/-- Cell 1 at j = 2582: u = 1 + 2582*4 = 10329, B = 5949586, arrivals 167/167. -/
theorem cell1_arrivals :
    iter 167 5949586 = 1 ∧ iter 167 53546273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5949586 ↔ P 53546273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 595631. -/
theorem cell1_meet : iter 16 5949586 = iter 16 53546273 := by
  decide +kernel
/-- Cell 2 at j = 2582: u = 7 + 2582*8 = 20663, B = 11901970, arrivals 141/84. -/
theorem cell2_arrivals :
    iter 141 11901970 = 1 ∧ iter 84 107117729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11901970 ↔ P 107117729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11901970 ≠ iter k 107117729 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2582: u = 11 + 2582*16 = 41323, B = 23802130, arrivals 142/188. -/
theorem cell3_arrivals :
    iter 142 23802130 = 1 ∧ iter 188 214219169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23802130 ↔ P 214219169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 23802130 = iter 187 214219169 := by
  decide +kernel
/-- Cell 4 at j = 2582: u = 19 + 2582*32 = 82643, B = 47602450, arrivals 143/86. -/
theorem cell4_arrivals :
    iter 143 47602450 = 1 ∧ iter 86 428422049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47602450 ↔ P 428422049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47602450 ≠ iter k 428422049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2582: u = 3 + 2582*64 = 165251, B = 95184658, arrivals 190/144. -/
theorem cell5_arrivals :
    iter 190 95184658 = 1 ∧ iter 144 856661921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95184658 ↔ P 856661921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 95184658 = iter 189 856661921 := by
  decide +kernel
/-- Cell 6 at j = 2582: u = 99 + 2582*128 = 330595, B = 190422802, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 190422802 = 1 ∧ iter 145 1713805217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190422802 ↔ P 1713805217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 182. -/
theorem cell6_meet : iter 85 190422802 = iter 85 1713805217 := by
  decide +kernel
/-- Cell 7 at j = 2582: u = 35 + 2582*256 = 661027, B = 380751634, arrivals 192/73. -/
theorem cell7_arrivals :
    iter 192 380751634 = 1 ∧ iter 73 3426764705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380751634 ↔ P 3426764705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 380751634 ≠ iter k 3426764705 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2582: u = 419 + 2582*512 = 1322403, B = 761704210, arrivals 109/120. -/
theorem cell8_arrivals :
    iter 109 761704210 = 1 ∧ iter 120 6855337889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761704210 ↔ P 6855337889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 761704210 ≠ iter k 6855337889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2582: u = 675 + 2582*1024 = 2644643, B = 1523314450, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1523314450 = 1 ∧ iter 194 13709830049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1523314450 ↔ P 13709830049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 20. -/
theorem cell9_meet : iter 188 1523314450 = iter 188 13709830049 := by
  decide +kernel
/-- Cell 10 at j = 2582: u = 163 + 2582*2048 = 5288099, B = 3045945106, arrivals 92/122. -/
theorem cell10_arrivals :
    iter 92 3045945106 = 1 ∧ iter 122 27413505953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3045945106 ↔ P 27413505953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 3045945106 = iter 121 27413505953 := by
  decide +kernel
/-- Cell 11 at j = 2582: u = 1187 + 2582*4096 = 10577059, B = 6092386066, arrivals 120/188. -/
theorem cell11_arrivals :
    iter 120 6092386066 = 1 ∧ iter 188 54831474593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6092386066 ↔ P 54831474593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 6092386066 = iter 187 54831474593 := by
  decide +kernel
/-- Cell 12 at j = 2582: u = 7331 + 2582*8192 = 21159075, B = 12187627282, arrivals 121/124. -/
theorem cell12_arrivals :
    iter 121 12187627282 = 1 ∧ iter 124 109688645537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12187627282 ↔ P 109688645537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12187627282 ≠ iter k 109688645537 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2582: u = 3235 + 2582*16384 = 42306723, B = 24368672530, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 24368672530 = 1 ∧ iter 144 219318052769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24368672530 ↔ P 219318052769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 66, value 611975. -/
theorem cell13_meet : iter 66 24368672530 = iter 66 219318052769 := by
  decide +kernel
/-- Cell 14 at j = 2582: u = 11427 + 2582*32768 = 84618403, B = 48740200210, arrivals 199/183. -/
theorem cell14_arrivals :
    iter 199 48740200210 = 1 ∧ iter 183 438661801889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48740200210 ↔ P 438661801889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 48740200210 = iter 198 438661801889 := by
  decide +kernel
/-- Cell 16 at j = 2582: u = 27811 + 2582*131072 = 338455715, B = 194950491922, arrivals 201/144. -/
theorem cell16_arrivals :
    iter 201 194950491922 = 1 ∧ iter 144 1754554427297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194950491922 ↔ P 1754554427297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 194950491922 ≠ iter k 1754554427297 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2582: u = 224419 + 2582*262144 = 677080227, B = 389998210834, arrivals 183/267. -/
theorem cell17_arrivals :
    iter 183 389998210834 = 1 ∧ iter 267 3509983897505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 389998210834 ↔ P 3509983897505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 266, value 2. -/
theorem cell17_meet : iter 266 389998210834 = iter 266 3509983897505 := by
  decide +kernel
/-- Cell 18 at j = 2582: u = 93347 + 2582*524288 = 1353804963, B = 779791658770, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 779791658770 = 1 ∧ iter 184 7018124928929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 779791658770 ↔ P 7018124928929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 38. -/
theorem cell18_meet : iter 169 779791658770 = iter 169 7018124928929 := by
  decide +kernel
/-- Cell 28 at j = 2582: u = 409824419 + 2582*452984832 = 1170016660643, B = 673929596530450, arrivals 265/189. -/
theorem cell28_arrivals :
    iter 265 673929596530450 = 1 ∧ iter 189 6065366368774049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673929596530450 ↔ P 6065366368774049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 673929596530450 = iter 264 6065366368774049 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2582: [2, 4, 7, 8, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11901970 ≠ iter k 107117729 ∧
    iter k 47602450 ≠ iter k 428422049 ∧
    iter k 380751634 ≠ iter k 3426764705 ∧
    iter k 761704210 ≠ iter k 6855337889 ∧
    iter k 12187627282 ≠ iter k 109688645537 ∧
    iter k 194950491922 ≠ iter k 1754554427297 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2582
