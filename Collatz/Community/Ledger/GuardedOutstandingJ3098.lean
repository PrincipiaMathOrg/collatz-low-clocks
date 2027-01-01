set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3098.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3098, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3098 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3098.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3098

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










/-- Cell 0 at j = 3098: u = 0 + 3098*2 = 6196, B = 3568978, arrivals 133/171. -/
theorem cell0_arrivals :
    iter 133 3568978 = 1 ∧ iter 171 32120801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3568978 ↔ P 32120801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3568978 = iter 170 32120801 := by
  decide +kernel
/-- Cell 1 at j = 3098: u = 1 + 3098*4 = 12393, B = 7138450, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7138450 = 1 ∧ iter 134 64246049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7138450 ↔ P 64246049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 1017542. -/
theorem cell1_meet : iter 25 7138450 = iter 25 64246049 := by
  decide +kernel
/-- Cell 2 at j = 3098: u = 7 + 3098*8 = 24791, B = 14279698, arrivals 116/257. -/
theorem cell2_arrivals :
    iter 116 14279698 = 1 ∧ iter 257 128517281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14279698 ↔ P 128517281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14279698 ≠ iter k 128517281 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3098: u = 11 + 3098*16 = 49579, B = 28557586, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 28557586 = 1 ∧ iter 117 257018273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28557586 ↔ P 257018273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 93, value 692. -/
theorem cell3_meet : iter 93 28557586 = iter 93 257018273 := by
  decide +kernel
/-- Cell 4 at j = 3098: u = 19 + 3098*32 = 99155, B = 57113362, arrivals 194/72. -/
theorem cell4_arrivals :
    iter 194 57113362 = 1 ∧ iter 72 514020257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57113362 ↔ P 514020257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 57113362 = iter 193 514020257 := by
  decide +kernel
/-- Cell 5 at j = 3098: u = 3 + 3098*64 = 198275, B = 114206482, arrivals 92/138. -/
theorem cell5_arrivals :
    iter 92 114206482 = 1 ∧ iter 138 1027858337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114206482 ↔ P 1027858337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 114206482 = iter 137 1027858337 := by
  decide +kernel
/-- Cell 6 at j = 3098: u = 99 + 3098*128 = 396643, B = 228466450, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 228466450 = 1 ∧ iter 120 2056198049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228466450 ↔ P 2056198049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 78, value 9191. -/
theorem cell6_meet : iter 78 228466450 = iter 78 2056198049 := by
  decide +kernel
/-- Cell 7 at j = 3098: u = 35 + 3098*256 = 793123, B = 456838930, arrivals 159/186. -/
theorem cell7_arrivals :
    iter 159 456838930 = 1 ∧ iter 186 4111550369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456838930 ↔ P 4111550369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 456838930 ≠ iter k 4111550369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3098: u = 419 + 3098*512 = 1586595, B = 913878802, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 913878802 = 1 ∧ iter 141 8224909217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 913878802 ↔ P 8224909217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 1758612080. -/
theorem cell8_meet : iter 26 913878802 = iter 26 8224909217 := by
  decide +kernel
/-- Cell 9 at j = 3098: u = 675 + 3098*1024 = 3173027, B = 1827663634, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1827663634 = 1 ∧ iter 161 16448972705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1827663634 ↔ P 16448972705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 27947. -/
theorem cell9_meet : iter 100 1827663634 = iter 100 16448972705 := by
  decide +kernel
/-- Cell 10 at j = 3098: u = 163 + 3098*2048 = 6344867, B = 3654643474, arrivals 97/143. -/
theorem cell10_arrivals :
    iter 97 3654643474 = 1 ∧ iter 143 32891791265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3654643474 ↔ P 32891791265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3654643474 = iter 142 32891791265 := by
  decide +kernel
/-- Cell 11 at j = 3098: u = 1187 + 3098*4096 = 12690595, B = 7309782802, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7309782802 = 1 ∧ iter 190 65788045217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7309782802 ↔ P 65788045217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 133, value 45380. -/
theorem cell11_meet : iter 133 7309782802 = iter 133 65788045217 := by
  decide +kernel
/-- Cell 12 at j = 3098: u = 7331 + 3098*8192 = 25386147, B = 14622420754, arrivals 99/202. -/
theorem cell12_arrivals :
    iter 99 14622420754 = 1 ∧ iter 202 131601786785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14622420754 ↔ P 131601786785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14622420754 ≠ iter k 131601786785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3098: u = 3235 + 3098*16384 = 50760867, B = 29238259474, arrivals 192/127. -/
theorem cell13_arrivals :
    iter 192 29238259474 = 1 ∧ iter 127 263144335265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29238259474 ↔ P 263144335265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29238259474 ≠ iter k 263144335265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3098: u = 11427 + 3098*32768 = 101526691, B = 58479374098, arrivals 204/269. -/
theorem cell14_arrivals :
    iter 204 58479374098 = 1 ∧ iter 269 526314366881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58479374098 ↔ P 526314366881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58479374098 ≠ iter k 526314366881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3098: u = 27811 + 3098*131072 = 406088867, B = 233907187474, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 233907187474 = 1 ∧ iter 187 2105164687265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233907187474 ↔ P 2105164687265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 2478152. -/
theorem cell16_meet : iter 72 233907187474 = iter 72 2105164687265 := by
  decide +kernel
/-- Cell 17 at j = 3098: u = 224419 + 3098*262144 = 812346531, B = 467911601938, arrivals 207/131. -/
theorem cell17_arrivals :
    iter 207 467911601938 = 1 ∧ iter 131 4211204417441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467911601938 ↔ P 4211204417441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 467911601938 = iter 206 4211204417441 := by
  decide +kernel
/-- Cell 18 at j = 3098: u = 93347 + 3098*524288 = 1624337571, B = 935618440978, arrivals 132/219. -/
theorem cell18_arrivals :
    iter 132 935618440978 = 1 ∧ iter 219 8420565968801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935618440978 ↔ P 8420565968801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 935618440978 ≠ iter k 8420565968801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3098: u = 409824419 + 3098*452984832 = 1403756833955, B = 808563936358162, arrivals 137/278. -/
theorem cell28_arrivals :
    iter 137 808563936358162 = 1 ∧ iter 278 7277075427223457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808563936358162 ↔ P 7277075427223457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 808563936358162 ≠ iter k 7277075427223457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3098: [2, 7, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14279698 ≠ iter k 128517281 ∧
    iter k 456838930 ≠ iter k 4111550369 ∧
    iter k 14622420754 ≠ iter k 131601786785 ∧
    iter k 29238259474 ≠ iter k 263144335265 ∧
    iter k 58479374098 ≠ iter k 526314366881 ∧
    iter k 935618440978 ≠ iter k 8420565968801 ∧
    iter k 808563936358162 ≠ iter k 7277075427223457 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3098
