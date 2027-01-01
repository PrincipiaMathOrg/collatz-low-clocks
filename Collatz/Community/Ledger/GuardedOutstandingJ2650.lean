set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2650.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2650, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2650 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2650.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2650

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










/-- Cell 0 at j = 2650: u = 0 + 2650*2 = 5300, B = 3052882, arrivals 90/82. -/
theorem cell0_arrivals :
    iter 90 3052882 = 1 ∧ iter 82 27475937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3052882 ↔ P 27475937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 89, value 2. -/
theorem cell0_meet : iter 89 3052882 = iter 89 27475937 := by
  decide +kernel
/-- Cell 1 at j = 2650: u = 1 + 2650*4 = 10601, B = 6106258, arrivals 167/91. -/
theorem cell1_arrivals :
    iter 167 6106258 = 1 ∧ iter 91 54956321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6106258 ↔ P 54956321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 166, value 2. -/
theorem cell1_meet : iter 166 6106258 = iter 166 54956321 := by
  decide +kernel
/-- Cell 2 at j = 2650: u = 7 + 2650*8 = 21207, B = 12215314, arrivals 92/233. -/
theorem cell2_arrivals :
    iter 92 12215314 = 1 ∧ iter 233 109937825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12215314 ↔ P 109937825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12215314 ≠ iter k 109937825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2650: u = 11 + 2650*16 = 42411, B = 24428818, arrivals 161/131. -/
theorem cell3_arrivals :
    iter 161 24428818 = 1 ∧ iter 131 219859361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24428818 ↔ P 219859361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 24428818 = iter 160 219859361 := by
  decide +kernel
/-- Cell 4 at j = 2650: u = 19 + 2650*32 = 84819, B = 48855826, arrivals 94/162. -/
theorem cell4_arrivals :
    iter 94 48855826 = 1 ∧ iter 162 439702433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48855826 ↔ P 439702433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 48855826 = iter 161 439702433 := by
  decide +kernel
/-- Cell 5 at j = 2650: u = 3 + 2650*64 = 169603, B = 97691410, arrivals 87/152. -/
theorem cell5_arrivals :
    iter 87 97691410 = 1 ∧ iter 152 879222689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97691410 ↔ P 879222689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97691410 ≠ iter k 879222689 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2650: u = 99 + 2650*128 = 339299, B = 195436306, arrivals 153/134. -/
theorem cell6_arrivals :
    iter 153 195436306 = 1 ∧ iter 134 1758926753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195436306 ↔ P 1758926753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 195436306 ≠ iter k 1758926753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2650: u = 35 + 2650*256 = 678435, B = 390778642, arrivals 284/116. -/
theorem cell7_arrivals :
    iter 284 390778642 = 1 ∧ iter 116 3517007777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390778642 ↔ P 3517007777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 283, value 2. -/
theorem cell7_meet : iter 283 390778642 = iter 283 3517007777 := by
  decide +kernel
/-- Cell 8 at j = 2650: u = 419 + 2650*512 = 1357219, B = 781758226, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 781758226 = 1 ∧ iter 136 7035824033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 781758226 ↔ P 7035824033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 445738484. -/
theorem cell8_meet : iter 23 781758226 = iter 23 7035824033 := by
  decide +kernel
/-- Cell 9 at j = 2650: u = 675 + 2650*1024 = 2714275, B = 1563422482, arrivals 240/240. -/
theorem cell9_arrivals :
    iter 240 1563422482 = 1 ∧ iter 240 14070802337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1563422482 ↔ P 14070802337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 62678207. -/
theorem cell9_meet : iter 30 1563422482 = iter 30 14070802337 := by
  decide +kernel
/-- Cell 10 at j = 2650: u = 163 + 2650*2048 = 5427363, B = 3126161170, arrivals 165/176. -/
theorem cell10_arrivals :
    iter 165 3126161170 = 1 ∧ iter 176 28135450529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3126161170 ↔ P 28135450529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3126161170 ≠ iter k 28135450529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2650: u = 1187 + 2650*4096 = 10855587, B = 6252818194, arrivals 101/139. -/
theorem cell11_arrivals :
    iter 101 6252818194 = 1 ∧ iter 139 56275363745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6252818194 ↔ P 56275363745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6252818194 = iter 138 56275363745 := by
  decide +kernel
/-- Cell 12 at j = 2650: u = 7331 + 2650*8192 = 21716131, B = 12508491538, arrivals 102/243. -/
theorem cell12_arrivals :
    iter 102 12508491538 = 1 ∧ iter 243 112576423841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12508491538 ↔ P 112576423841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12508491538 ≠ iter k 112576423841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2650: u = 3235 + 2650*16384 = 43420835, B = 25010401042, arrivals 179/236. -/
theorem cell13_arrivals :
    iter 179 25010401042 = 1 ∧ iter 236 225093609377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25010401042 ↔ P 225093609377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25010401042 ≠ iter k 225093609377 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2650: u = 11427 + 2650*32768 = 86846627, B = 50023657234, arrivals 245/226. -/
theorem cell14_arrivals :
    iter 245 50023657234 = 1 ∧ iter 226 450212915105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50023657234 ↔ P 450212915105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50023657234 ≠ iter k 450212915105 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2650: u = 27811 + 2650*131072 = 347368611, B = 200084320018, arrivals 144/155. -/
theorem cell16_arrivals :
    iter 144 200084320018 = 1 ∧ iter 155 1800758880161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200084320018 ↔ P 1800758880161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 200084320018 ≠ iter k 1800758880161 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2650: u = 224419 + 2650*262144 = 694906019, B = 400265867026, arrivals 145/164. -/
theorem cell17_arrivals :
    iter 145 400265867026 = 1 ∧ iter 164 3602392803233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400265867026 ↔ P 3602392803233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 400265867026 ≠ iter k 3602392803233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2650: u = 93347 + 2650*524288 = 1389456547, B = 800326971154, arrivals 173/184. -/
theorem cell18_arrivals :
    iter 173 800326971154 = 1 ∧ iter 184 7202942740385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800326971154 ↔ P 7202942740385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 800326971154 ≠ iter k 7202942740385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2650: u = 409824419 + 2650*452984832 = 1200819629219, B = 691672106430226, arrivals 162/235. -/
theorem cell28_arrivals :
    iter 162 691672106430226 = 1 ∧ iter 235 6225048957872033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691672106430226 ↔ P 6225048957872033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 691672106430226 ≠ iter k 6225048957872033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 2650: [2, 5, 6, 10, 12, 13, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12215314 ≠ iter k 109937825 ∧
    iter k 97691410 ≠ iter k 879222689 ∧
    iter k 195436306 ≠ iter k 1758926753 ∧
    iter k 3126161170 ≠ iter k 28135450529 ∧
    iter k 12508491538 ≠ iter k 112576423841 ∧
    iter k 25010401042 ≠ iter k 225093609377 ∧
    iter k 50023657234 ≠ iter k 450212915105 ∧
    iter k 200084320018 ≠ iter k 1800758880161 ∧
    iter k 400265867026 ≠ iter k 3602392803233 ∧
    iter k 800326971154 ≠ iter k 7202942740385 ∧
    iter k 691672106430226 ≠ iter k 6225048957872033 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2650
