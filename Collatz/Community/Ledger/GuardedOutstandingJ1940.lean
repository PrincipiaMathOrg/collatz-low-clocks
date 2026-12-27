set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1940.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1940, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1940 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1940.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1940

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










/-- Cell 0 at j = 1940: u = 0 + 1940*2 = 3880, B = 2234962, arrivals 80/80. -/
theorem cell0_arrivals :
    iter 80 2234962 = 1 ∧ iter 80 20114657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234962 ↔ P 20114657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 201602. -/
theorem cell0_meet : iter 32 2234962 = iter 32 20114657 := by
  decide +kernel
/-- Cell 1 at j = 1940: u = 1 + 1940*4 = 7761, B = 4470418, arrivals 81/62. -/
theorem cell1_arrivals :
    iter 81 4470418 = 1 ∧ iter 62 40233761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4470418 ↔ P 40233761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4470418 ≠ iter k 40233761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1940: u = 7 + 1940*8 = 15527, B = 8943634, arrivals 185/112. -/
theorem cell2_arrivals :
    iter 185 8943634 = 1 ∧ iter 112 80492705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8943634 ↔ P 80492705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8943634 ≠ iter k 80492705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1940: u = 11 + 1940*16 = 31051, B = 17885458, arrivals 132/86. -/
theorem cell3_arrivals :
    iter 132 17885458 = 1 ∧ iter 86 160969121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17885458 ↔ P 160969121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 17885458 = iter 131 160969121 := by
  decide +kernel
/-- Cell 4 at j = 1940: u = 19 + 1940*32 = 62099, B = 35769106, arrivals 122/160. -/
theorem cell4_arrivals :
    iter 122 35769106 = 1 ∧ iter 160 321921953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35769106 ↔ P 321921953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 159, value 2. -/
theorem cell4_meet : iter 159 35769106 = iter 159 321921953 := by
  decide +kernel
/-- Cell 5 at j = 1940: u = 3 + 1940*64 = 124163, B = 71517970, arrivals 123/150. -/
theorem cell5_arrivals :
    iter 123 71517970 = 1 ∧ iter 150 643661729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71517970 ↔ P 643661729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71517970 ≠ iter k 643661729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1940: u = 99 + 1940*128 = 248419, B = 143089426, arrivals 189/227. -/
theorem cell6_arrivals :
    iter 189 143089426 = 1 ∧ iter 227 1287804833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143089426 ↔ P 1287804833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 226, value 2. -/
theorem cell6_meet : iter 226 143089426 = iter 226 1287804833 := by
  decide +kernel
/-- Cell 7 at j = 1940: u = 35 + 1940*256 = 496675, B = 286084882, arrivals 163/163. -/
theorem cell7_arrivals :
    iter 163 286084882 = 1 ∧ iter 163 2574763937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286084882 ↔ P 2574763937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28640792. -/
theorem cell7_meet : iter 16 286084882 = iter 16 2574763937 := by
  decide +kernel
/-- Cell 8 at j = 1940: u = 419 + 1940*512 = 993699, B = 572370706, arrivals 153/145. -/
theorem cell8_arrivals :
    iter 153 572370706 = 1 ∧ iter 145 5151336353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572370706 ↔ P 5151336353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 572370706 = iter 152 5151336353 := by
  decide +kernel
/-- Cell 9 at j = 1940: u = 675 + 1940*1024 = 1987235, B = 1144647442, arrivals 146/127. -/
theorem cell9_arrivals :
    iter 146 1144647442 = 1 ∧ iter 127 10301826977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144647442 ↔ P 10301826977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1144647442 ≠ iter k 10301826977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1940: u = 163 + 1940*2048 = 3973283, B = 2288611090, arrivals 166/174. -/
theorem cell10_arrivals :
    iter 166 2288611090 = 1 ∧ iter 174 20597499809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2288611090 ↔ P 20597499809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 2288611090 = iter 173 20597499809 := by
  decide +kernel
/-- Cell 11 at j = 1940: u = 1187 + 1940*4096 = 7947427, B = 4577718034, arrivals 121/148. -/
theorem cell11_arrivals :
    iter 121 4577718034 = 1 ∧ iter 148 41199462305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4577718034 ↔ P 41199462305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4577718034 ≠ iter k 41199462305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1940: u = 7331 + 1940*8192 = 15899811, B = 9158291218, arrivals 195/95. -/
theorem cell12_arrivals :
    iter 195 9158291218 = 1 ∧ iter 95 82424620961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9158291218 ↔ P 82424620961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 194, value 2. -/
theorem cell12_meet : iter 194 9158291218 = iter 194 82424620961 := by
  decide +kernel
/-- Cell 13 at j = 1940: u = 3235 + 1940*16384 = 31788195, B = 18310000402, arrivals 131/93. -/
theorem cell13_arrivals :
    iter 131 18310000402 = 1 ∧ iter 93 164790003617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18310000402 ↔ P 164790003617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 130, value 2. -/
theorem cell13_meet : iter 130 18310000402 = iter 130 164790003617 := by
  decide +kernel
/-- Cell 14 at j = 1940: u = 11427 + 1940*32768 = 63581347, B = 36622855954, arrivals 132/132. -/
theorem cell14_arrivals :
    iter 132 36622855954 = 1 ∧ iter 132 329605703585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36622855954 ↔ P 329605703585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 5834. -/
theorem cell14_meet : iter 105 36622855954 = iter 105 329605703585 := by
  decide +kernel
/-- Cell 16 at j = 1940: u = 27811 + 1940*131072 = 254307491, B = 146481114898, arrivals 161/237. -/
theorem cell16_arrivals :
    iter 161 146481114898 = 1 ∧ iter 237 1318330034081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146481114898 ↔ P 1318330034081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 236, value 2. -/
theorem cell16_meet : iter 236 146481114898 = iter 236 1318330034081 := by
  decide +kernel
/-- Cell 17 at j = 1940: u = 224419 + 1940*262144 = 508783779, B = 293059456786, arrivals 100/200. -/
theorem cell17_arrivals :
    iter 100 293059456786 = 1 ∧ iter 200 2637535111073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293059456786 ↔ P 2637535111073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 293059456786 = iter 199 2637535111073 := by
  decide +kernel
/-- Cell 18 at j = 1940: u = 93347 + 1940*524288 = 1017212067, B = 585914150674, arrivals 163/174. -/
theorem cell18_arrivals :
    iter 163 585914150674 = 1 ∧ iter 174 5273227356065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585914150674 ↔ P 5273227356065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 585914150674 ≠ iter k 5273227356065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1940: u = 409824419 + 1940*452984832 = 879200398499, B = 506419429535506, arrivals 168/290. -/
theorem cell28_arrivals :
    iter 168 506419429535506 = 1 ∧ iter 290 4557774865819553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506419429535506 ↔ P 4557774865819553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 289, value 2. -/
theorem cell28_meet : iter 289 506419429535506 = iter 289 4557774865819553 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1940: [1, 2, 5, 9, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4470418 ≠ iter k 40233761 ∧
    iter k 8943634 ≠ iter k 80492705 ∧
    iter k 71517970 ≠ iter k 643661729 ∧
    iter k 1144647442 ≠ iter k 10301826977 ∧
    iter k 4577718034 ≠ iter k 41199462305 ∧
    iter k 585914150674 ≠ iter k 5273227356065 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1940
