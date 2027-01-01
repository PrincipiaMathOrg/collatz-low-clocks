set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4159.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4159, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4159 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4159.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4159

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










/-- Cell 0 at j = 4159: u = 0 + 4159*2 = 8318, B = 4791250, arrivals 89/192. -/
theorem cell0_arrivals :
    iter 89 4791250 = 1 ∧ iter 192 43121249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4791250 ↔ P 43121249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4791250 ≠ iter k 43121249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4159: u = 1 + 4159*4 = 16637, B = 9582994, arrivals 66/90. -/
theorem cell1_arrivals :
    iter 66 9582994 = 1 ∧ iter 90 86246945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9582994 ↔ P 86246945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 2. -/
theorem cell1_meet : iter 89 9582994 = iter 89 86246945 := by
  decide +kernel
/-- Cell 2 at j = 4159: u = 7 + 4159*8 = 33279, B = 19168786, arrivals 156/83. -/
theorem cell2_arrivals :
    iter 156 19168786 = 1 ∧ iter 83 172519073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19168786 ↔ P 172519073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19168786 ≠ iter k 172519073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4159: u = 11 + 4159*16 = 66555, B = 38335762, arrivals 68/149. -/
theorem cell3_arrivals :
    iter 68 38335762 = 1 ∧ iter 149 345021857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38335762 ↔ P 345021857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38335762 ≠ iter k 345021857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4159: u = 19 + 4159*32 = 133107, B = 76669714, arrivals 85/93. -/
theorem cell4_arrivals :
    iter 85 76669714 = 1 ∧ iter 93 690027425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76669714 ↔ P 690027425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 92, value 2. -/
theorem cell4_meet : iter 92 76669714 = iter 92 690027425 := by
  decide +kernel
/-- Cell 5 at j = 4159: u = 3 + 4159*64 = 266179, B = 153319186, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 153319186 = 1 ∧ iter 94 1379872673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153319186 ↔ P 1379872673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 902. -/
theorem cell5_meet : iter 57 153319186 = iter 57 1379872673 := by
  decide +kernel
/-- Cell 6 at j = 4159: u = 99 + 4159*128 = 532451, B = 306691858, arrivals 152/87. -/
theorem cell6_arrivals :
    iter 152 306691858 = 1 ∧ iter 87 2760226721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306691858 ↔ P 2760226721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 306691858 ≠ iter k 2760226721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4159: u = 35 + 4159*256 = 1064739, B = 613289746, arrivals 199/199. -/
theorem cell7_arrivals :
    iter 199 613289746 = 1 ∧ iter 199 5519607713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613289746 ↔ P 5519607713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 138146006. -/
theorem cell7_meet : iter 18 613289746 = iter 18 5519607713 := by
  decide +kernel
/-- Cell 8 at j = 4159: u = 419 + 4159*512 = 2129827, B = 1226780434, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1226780434 = 1 ∧ iter 135 11041023905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226780434 ↔ P 11041023905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 15561524. -/
theorem cell8_meet : iter 38 1226780434 = iter 38 11041023905 := by
  decide +kernel
/-- Cell 9 at j = 4159: u = 675 + 4159*1024 = 4259491, B = 2453466898, arrivals 163/163. -/
theorem cell9_arrivals :
    iter 163 2453466898 = 1 ∧ iter 163 22081202081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2453466898 ↔ P 22081202081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 24590108. -/
theorem cell9_meet : iter 32 2453466898 = iter 32 22081202081 := by
  decide +kernel
/-- Cell 10 at j = 4159: u = 163 + 4159*2048 = 8517795, B = 4906250002, arrivals 137/240. -/
theorem cell10_arrivals :
    iter 137 4906250002 = 1 ∧ iter 240 44156250017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4906250002 ↔ P 44156250017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4906250002 ≠ iter k 44156250017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4159: u = 1187 + 4159*4096 = 17036451, B = 9812995858, arrivals 108/203. -/
theorem cell11_arrivals :
    iter 108 9812995858 = 1 ∧ iter 203 88316962721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9812995858 ↔ P 88316962721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9812995858 ≠ iter k 88316962721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4159: u = 7331 + 4159*8192 = 34077859, B = 19628846866, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 19628846866 = 1 ∧ iter 204 176659621793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19628846866 ↔ P 176659621793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 19628846866 = iter 203 176659621793 := by
  decide +kernel
/-- Cell 13 at j = 4159: u = 3235 + 4159*16384 = 68144291, B = 39251111698, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 39251111698 = 1 ∧ iter 197 353260005281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39251111698 ↔ P 353260005281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 53228738. -/
theorem cell13_meet : iter 65 39251111698 = iter 65 353260005281 := by
  decide +kernel
/-- Cell 14 at j = 4159: u = 11427 + 4159*32768 = 136293539, B = 78505078546, arrivals 206/247. -/
theorem cell14_arrivals :
    iter 206 78505078546 = 1 ∧ iter 247 706545706913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78505078546 ↔ P 706545706913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 78505078546 ≠ iter k 706545706913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4159: u = 27811 + 4159*131072 = 545156259, B = 314010005266, arrivals 189/165. -/
theorem cell16_arrivals :
    iter 189 314010005266 = 1 ∧ iter 165 2826090047393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314010005266 ↔ P 2826090047393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 188, value 2. -/
theorem cell16_meet : iter 188 314010005266 = iter 188 2826090047393 := by
  decide +kernel
/-- Cell 17 at j = 4159: u = 224419 + 4159*262144 = 1090481315, B = 628117237522, arrivals 171/182. -/
theorem cell17_arrivals :
    iter 171 628117237522 = 1 ∧ iter 182 5653055137697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628117237522 ↔ P 5653055137697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 628117237522 ≠ iter k 5653055137697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4159: u = 93347 + 4159*524288 = 2180607139, B = 1256029712146, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1256029712146 = 1 ∧ iter 210 11304267409313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256029712146 ↔ P 11304267409313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 128, value 470. -/
theorem cell18_meet : iter 128 1256029712146 = iter 128 11304267409313 := by
  decide +kernel
/-- Cell 28 at j = 4159: u = 409824419 + 4159*452984832 = 1884373740707, B = 1085399274647314, arrivals 345/345. -/
theorem cell28_arrivals :
    iter 345 1085399274647314 = 1 ∧ iter 345 9768593471825825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085399274647314 ↔ P 9768593471825825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 3675645556382. -/
theorem cell28_meet : iter 51 1085399274647314 = iter 51 9768593471825825 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4159: [0, 2, 3, 6, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4791250 ≠ iter k 43121249 ∧
    iter k 19168786 ≠ iter k 172519073 ∧
    iter k 38335762 ≠ iter k 345021857 ∧
    iter k 306691858 ≠ iter k 2760226721 ∧
    iter k 4906250002 ≠ iter k 44156250017 ∧
    iter k 9812995858 ≠ iter k 88316962721 ∧
    iter k 78505078546 ≠ iter k 706545706913 ∧
    iter k 628117237522 ≠ iter k 5653055137697 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4159
