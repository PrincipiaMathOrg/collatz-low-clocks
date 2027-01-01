set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3719.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3719, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3719 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3719.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3719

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










/-- Cell 0 at j = 3719: u = 0 + 3719*2 = 7438, B = 4284370, arrivals 68/92. -/
theorem cell0_arrivals :
    iter 68 4284370 = 1 ∧ iter 92 38559329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4284370 ↔ P 38559329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 2. -/
theorem cell0_meet : iter 91 4284370 = iter 91 38559329 := by
  decide +kernel
/-- Cell 1 at j = 3719: u = 1 + 3719*4 = 14877, B = 8569234, arrivals 112/93. -/
theorem cell1_arrivals :
    iter 112 8569234 = 1 ∧ iter 93 77123105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8569234 ↔ P 77123105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8569234 ≠ iter k 77123105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3719: u = 7 + 3719*8 = 29759, B = 17141266, arrivals 300/94. -/
theorem cell2_arrivals :
    iter 300 17141266 = 1 ∧ iter 94 154271393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17141266 ↔ P 154271393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 299, value 2. -/
theorem cell2_meet : iter 299 17141266 = iter 299 154271393 := by
  decide +kernel
/-- Cell 3 at j = 3719: u = 11 + 3719*16 = 59515, B = 34280722, arrivals 171/141. -/
theorem cell3_arrivals :
    iter 171 34280722 = 1 ∧ iter 141 308526497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34280722 ↔ P 308526497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 34280722 = iter 170 308526497 := by
  decide +kernel
/-- Cell 4 at j = 3719: u = 19 + 3719*32 = 119027, B = 68559634, arrivals 172/172. -/
theorem cell4_arrivals :
    iter 172 68559634 = 1 ∧ iter 172 617036705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68559634 ↔ P 617036705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 69, value 17435. -/
theorem cell4_meet : iter 69 68559634 = iter 69 617036705 := by
  decide +kernel
/-- Cell 5 at j = 3719: u = 3 + 3719*64 = 238019, B = 137099026, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 137099026 = 1 ∧ iter 181 1233891233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137099026 ↔ P 1233891233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 29313881. -/
theorem cell5_meet : iter 26 137099026 = iter 26 1233891233 := by
  decide +kernel
/-- Cell 6 at j = 3719: u = 99 + 3719*128 = 476131, B = 274251538, arrivals 74/74. -/
theorem cell6_arrivals :
    iter 74 274251538 = 1 ∧ iter 74 2468263841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274251538 ↔ P 2468263841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 19546400. -/
theorem cell6_meet : iter 26 274251538 = iter 26 2468263841 := by
  decide +kernel
/-- Cell 7 at j = 3719: u = 35 + 3719*256 = 952099, B = 548409106, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 548409106 = 1 ∧ iter 145 4935681953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548409106 ↔ P 4935681953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 2748242. -/
theorem cell7_meet : iter 33 548409106 = iter 33 4935681953 := by
  decide +kernel
/-- Cell 8 at j = 3719: u = 419 + 3719*512 = 1904547, B = 1097019154, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1097019154 = 1 ∧ iter 100 9873172385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097019154 ↔ P 9873172385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 49477412. -/
theorem cell8_meet : iter 33 1097019154 = iter 33 9873172385 := by
  decide +kernel
/-- Cell 9 at j = 3719: u = 675 + 3719*1024 = 3808931, B = 2193944338, arrivals 77/177. -/
theorem cell9_arrivals :
    iter 77 2193944338 = 1 ∧ iter 177 19745499041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2193944338 ↔ P 19745499041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 176, value 2. -/
theorem cell9_meet : iter 176 2193944338 = iter 176 19745499041 := by
  decide +kernel
/-- Cell 10 at j = 3719: u = 163 + 3719*2048 = 7616675, B = 4387204882, arrivals 78/186. -/
theorem cell10_arrivals :
    iter 78 4387204882 = 1 ∧ iter 186 39484843937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4387204882 ↔ P 39484843937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4387204882 = iter 185 39484843937 := by
  decide +kernel
/-- Cell 11 at j = 3719: u = 1187 + 3719*4096 = 15234211, B = 8774905618, arrivals 149/111. -/
theorem cell11_arrivals :
    iter 149 8774905618 = 1 ∧ iter 111 78974150561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8774905618 ↔ P 78974150561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 8774905618 = iter 148 78974150561 := by
  decide +kernel
/-- Cell 12 at j = 3719: u = 7331 + 3719*8192 = 30473379, B = 17552666386, arrivals 80/80. -/
theorem cell12_arrivals :
    iter 80 17552666386 = 1 ∧ iter 80 157973997473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17552666386 ↔ P 157973997473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 37, value 16492808. -/
theorem cell12_meet : iter 37 17552666386 = iter 37 157973997473 := by
  decide +kernel
/-- Cell 13 at j = 3719: u = 3235 + 3719*16384 = 60935331, B = 35098750738, arrivals 189/151. -/
theorem cell13_arrivals :
    iter 189 35098750738 = 1 ∧ iter 151 315888756641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35098750738 ↔ P 315888756641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 35098750738 = iter 188 315888756641 := by
  decide +kernel
/-- Cell 14 at j = 3719: u = 11427 + 3719*32768 = 121875619, B = 70200356626, arrivals 182/152. -/
theorem cell14_arrivals :
    iter 182 70200356626 = 1 ∧ iter 152 631803209633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70200356626 ↔ P 631803209633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 70200356626 = iter 181 631803209633 := by
  decide +kernel
/-- Cell 16 at j = 3719: u = 27811 + 3719*131072 = 487484579, B = 280791117586, arrivals 108/108. -/
theorem cell16_arrivals :
    iter 108 280791117586 = 1 ∧ iter 108 2527120058273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280791117586 ↔ P 2527120058273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 625390193. -/
theorem cell16_meet : iter 31 280791117586 = iter 31 2527120058273 := by
  decide +kernel
/-- Cell 17 at j = 3719: u = 224419 + 3719*262144 = 975137955, B = 561679462162, arrivals 239/231. -/
theorem cell17_arrivals :
    iter 239 561679462162 = 1 ∧ iter 231 5055115159457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561679462162 ↔ P 5055115159457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 561679462162 = iter 238 5055115159457 := by
  decide +kernel
/-- Cell 18 at j = 3719: u = 93347 + 3719*524288 = 1949920419, B = 1123154161426, arrivals 167/259. -/
theorem cell18_arrivals :
    iter 167 1123154161426 = 1 ∧ iter 259 10108387452833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1123154161426 ↔ P 10108387452833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 258, value 2. -/
theorem cell18_meet : iter 258 1123154161426 = iter 258 10108387452833 := by
  decide +kernel
/-- Cell 28 at j = 3719: u = 409824419 + 3719*452984832 = 1685060414627, B = 970594798825234, arrivals 191/272. -/
theorem cell28_arrivals :
    iter 191 970594798825234 = 1 ∧ iter 272 8735353189427105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970594798825234 ↔ P 8735353189427105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 970594798825234 ≠ iter k 8735353189427105 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 3719: [1, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8569234 ≠ iter k 77123105 ∧
    iter k 970594798825234 ≠ iter k 8735353189427105 :=
  ⟨cell1_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3719
