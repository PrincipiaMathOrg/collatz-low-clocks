set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2240.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2240, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2240 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2240.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2240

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










/-- Cell 0 at j = 2240: u = 0 + 2240*2 = 4480, B = 2580562, arrivals 161/142. -/
theorem cell0_arrivals :
    iter 161 2580562 = 1 ∧ iter 142 23225057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2580562 ↔ P 23225057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2580562 ≠ iter k 23225057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2240: u = 1 + 2240*4 = 8961, B = 5161618, arrivals 86/143. -/
theorem cell1_arrivals :
    iter 86 5161618 = 1 ∧ iter 143 46454561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5161618 ↔ P 46454561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5161618 ≠ iter k 46454561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2240: u = 7 + 2240*8 = 17927, B = 10326034, arrivals 125/163. -/
theorem cell2_arrivals :
    iter 125 10326034 = 1 ∧ iter 163 92934305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10326034 ↔ P 92934305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10326034 = iter 162 92934305 := by
  decide +kernel
/-- Cell 3 at j = 2240: u = 11 + 2240*16 = 35851, B = 20650258, arrivals 88/126. -/
theorem cell3_arrivals :
    iter 88 20650258 = 1 ∧ iter 126 185852321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20650258 ↔ P 185852321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 20650258 = iter 125 185852321 := by
  decide +kernel
/-- Cell 4 at j = 2240: u = 19 + 2240*32 = 71699, B = 41298706, arrivals 127/192. -/
theorem cell4_arrivals :
    iter 127 41298706 = 1 ∧ iter 192 371688353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41298706 ↔ P 371688353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41298706 ≠ iter k 371688353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2240: u = 3 + 2240*64 = 143363, B = 82577170, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 82577170 = 1 ∧ iter 166 743194529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82577170 ↔ P 743194529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 9300422. -/
theorem cell5_meet : iter 19 82577170 = iter 19 743194529 := by
  decide +kernel
/-- Cell 6 at j = 2240: u = 99 + 2240*128 = 286819, B = 165207826, arrivals 83/129. -/
theorem cell6_arrivals :
    iter 83 165207826 = 1 ∧ iter 129 1486870433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165207826 ↔ P 1486870433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 165207826 = iter 128 1486870433 := by
  decide +kernel
/-- Cell 7 at j = 2240: u = 35 + 2240*256 = 573475, B = 330321682, arrivals 92/92. -/
theorem cell7_arrivals :
    iter 92 330321682 = 1 ∧ iter 92 2972895137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330321682 ↔ P 2972895137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33069467. -/
theorem cell7_meet : iter 16 330321682 = iter 16 2972895137 := by
  decide +kernel
/-- Cell 8 at j = 2240: u = 419 + 2240*512 = 1147299, B = 660844306, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 660844306 = 1 ∧ iter 85 5947598753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 660844306 ↔ P 5947598753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 49619288. -/
theorem cell8_meet : iter 18 660844306 = iter 18 5947598753 := by
  decide +kernel
/-- Cell 9 at j = 2240: u = 675 + 2240*1024 = 2294435, B = 1321594642, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1321594642 = 1 ∧ iter 132 11894351777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1321594642 ↔ P 11894351777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 114, value 101. -/
theorem cell9_meet : iter 114 1321594642 = iter 114 11894351777 := by
  decide +kernel
/-- Cell 10 at j = 2240: u = 163 + 2240*2048 = 4587683, B = 2642505490, arrivals 133/160. -/
theorem cell10_arrivals :
    iter 133 2642505490 = 1 ∧ iter 160 23782549409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2642505490 ↔ P 23782549409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2642505490 ≠ iter k 23782549409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2240: u = 1187 + 2240*4096 = 9176227, B = 5285506834, arrivals 153/172. -/
theorem cell11_arrivals :
    iter 153 5285506834 = 1 ∧ iter 172 47569561505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5285506834 ↔ P 47569561505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5285506834 ≠ iter k 47569561505 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2240: u = 7331 + 2240*8192 = 18357411, B = 10573868818, arrivals 173/135. -/
theorem cell12_arrivals :
    iter 173 10573868818 = 1 ∧ iter 135 95164819361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10573868818 ↔ P 95164819361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 10573868818 = iter 172 95164819361 := by
  decide +kernel
/-- Cell 13 at j = 2240: u = 3235 + 2240*16384 = 36703395, B = 21141155602, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21141155602 = 1 ∧ iter 163 190270400417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21141155602 ↔ P 190270400417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 86009060. -/
theorem cell13_meet : iter 65 21141155602 = iter 65 190270400417 := by
  decide +kernel
/-- Cell 14 at j = 2240: u = 11427 + 2240*32768 = 73411747, B = 42285166354, arrivals 102/164. -/
theorem cell14_arrivals :
    iter 102 42285166354 = 1 ∧ iter 164 380566497185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42285166354 ↔ P 380566497185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 2. -/
theorem cell14_meet : iter 163 42285166354 = iter 163 380566497185 := by
  decide +kernel
/-- Cell 16 at j = 2240: u = 27811 + 2240*131072 = 293629091, B = 169130356498, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 169130356498 = 1 ∧ iter 139 1522173208481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169130356498 ↔ P 1522173208481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 16760882. -/
theorem cell16_meet : iter 45 169130356498 = iter 45 1522173208481 := by
  decide +kernel
/-- Cell 17 at j = 2240: u = 224419 + 2240*262144 = 587426979, B = 338357939986, arrivals 197/281. -/
theorem cell17_arrivals :
    iter 197 338357939986 = 1 ∧ iter 281 3045221459873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338357939986 ↔ P 3045221459873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 280, value 2. -/
theorem cell17_meet : iter 280 338357939986 = iter 280 3045221459873 := by
  decide +kernel
/-- Cell 18 at j = 2240: u = 93347 + 2240*524288 = 1174498467, B = 676511117074, arrivals 168/171. -/
theorem cell18_arrivals :
    iter 168 676511117074 = 1 ∧ iter 171 6088600053665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676511117074 ↔ P 6088600053665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 676511117074 ≠ iter k 6088600053665 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2240: u = 409824419 + 2240*452984832 = 1015095848099, B = 584695208505106, arrivals 241/249. -/
theorem cell28_arrivals :
    iter 241 584695208505106 = 1 ∧ iter 249 5262256876545953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584695208505106 ↔ P 5262256876545953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 584695208505106 = iter 248 5262256876545953 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2240: [0, 1, 4, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2580562 ≠ iter k 23225057 ∧
    iter k 5161618 ≠ iter k 46454561 ∧
    iter k 41298706 ≠ iter k 371688353 ∧
    iter k 2642505490 ≠ iter k 23782549409 ∧
    iter k 5285506834 ≠ iter k 47569561505 ∧
    iter k 676511117074 ≠ iter k 6088600053665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2240
