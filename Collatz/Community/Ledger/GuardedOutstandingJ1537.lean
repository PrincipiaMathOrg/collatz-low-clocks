set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1537.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1537, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1537 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1537.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1537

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










/-- Cell 0 at j = 1537: u = 0 + 1537*2 = 3074, B = 1770706, arrivals 67/105. -/
theorem cell0_arrivals :
    iter 67 1770706 = 1 ∧ iter 105 15936353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1770706 ↔ P 15936353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 2. -/
theorem cell0_meet : iter 104 1770706 = iter 104 15936353 := by
  decide +kernel
/-- Cell 1 at j = 1537: u = 1 + 1537*4 = 6149, B = 3541906, arrivals 68/171. -/
theorem cell1_arrivals :
    iter 68 3541906 = 1 ∧ iter 171 31877153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3541906 ↔ P 31877153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3541906 ≠ iter k 31877153 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1537: u = 7 + 1537*8 = 12303, B = 7086610, arrivals 145/167. -/
theorem cell2_arrivals :
    iter 145 7086610 = 1 ∧ iter 167 63779489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7086610 ↔ P 63779489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 7086610 = iter 166 63779489 := by
  decide +kernel
/-- Cell 3 at j = 1537: u = 11 + 1537*16 = 24603, B = 14171410, arrivals 100/192. -/
theorem cell3_arrivals :
    iter 100 14171410 = 1 ∧ iter 192 127542689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14171410 ↔ P 127542689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 191, value 2. -/
theorem cell3_meet : iter 191 14171410 = iter 191 127542689 := by
  decide +kernel
/-- Cell 4 at j = 1537: u = 19 + 1537*32 = 49203, B = 28341010, arrivals 101/117. -/
theorem cell4_arrivals :
    iter 101 28341010 = 1 ∧ iter 117 255069089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28341010 ↔ P 255069089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 28341010 = iter 116 255069089 := by
  decide +kernel
/-- Cell 5 at j = 1537: u = 3 + 1537*64 = 98371, B = 56661778, arrivals 91/194. -/
theorem cell5_arrivals :
    iter 91 56661778 = 1 ∧ iter 194 509956001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56661778 ↔ P 509956001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56661778 ≠ iter k 509956001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1537: u = 99 + 1537*128 = 196835, B = 113377042, arrivals 103/176. -/
theorem cell6_arrivals :
    iter 103 113377042 = 1 ∧ iter 176 1020393377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113377042 ↔ P 1020393377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 113377042 ≠ iter k 1020393377 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1537: u = 35 + 1537*256 = 393507, B = 226660114, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 226660114 = 1 ∧ iter 74 2039941025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226660114 ↔ P 2039941025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 34037408. -/
theorem cell7_meet : iter 17 226660114 = iter 17 2039941025 := by
  decide +kernel
/-- Cell 8 at j = 1537: u = 419 + 1537*512 = 787363, B = 453521170, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 453521170 = 1 ∧ iter 132 4081690529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453521170 ↔ P 4081690529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 179777. -/
theorem cell8_meet : iter 43 453521170 = iter 43 4081690529 := by
  decide +kernel
/-- Cell 9 at j = 1537: u = 675 + 1537*1024 = 1574563, B = 906948370, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 906948370 = 1 ∧ iter 114 8162535329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906948370 ↔ P 8162535329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 86186450. -/
theorem cell9_meet : iter 24 906948370 = iter 24 8162535329 := by
  decide +kernel
/-- Cell 10 at j = 1537: u = 163 + 1537*2048 = 3147939, B = 1813212946, arrivals 115/123. -/
theorem cell10_arrivals :
    iter 115 1813212946 = 1 ∧ iter 123 16318916513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1813212946 ↔ P 16318916513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 122, value 2. -/
theorem cell10_meet : iter 122 1813212946 = iter 122 16318916513 := by
  decide +kernel
/-- Cell 11 at j = 1537: u = 1187 + 1537*4096 = 6296739, B = 3626921746, arrivals 238/162. -/
theorem cell11_arrivals :
    iter 238 3626921746 = 1 ∧ iter 162 32642295713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3626921746 ↔ P 32642295713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 237, value 2. -/
theorem cell11_meet : iter 237 3626921746 = iter 237 32642295713 := by
  decide +kernel
/-- Cell 12 at j = 1537: u = 7331 + 1537*8192 = 12598435, B = 7256698642, arrivals 155/209. -/
theorem cell12_arrivals :
    iter 155 7256698642 = 1 ∧ iter 209 65310287777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7256698642 ↔ P 65310287777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 208, value 2. -/
theorem cell12_meet : iter 208 7256698642 = iter 208 65310287777 := by
  decide +kernel
/-- Cell 13 at j = 1537: u = 3235 + 1537*16384 = 25185443, B = 14506815250, arrivals 202/129. -/
theorem cell13_arrivals :
    iter 202 14506815250 = 1 ∧ iter 129 130561337249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14506815250 ↔ P 130561337249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14506815250 ≠ iter k 130561337249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1537: u = 11427 + 1537*32768 = 50375843, B = 29016485650, arrivals 138/184. -/
theorem cell14_arrivals :
    iter 138 29016485650 = 1 ∧ iter 184 261148370849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29016485650 ↔ P 261148370849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 29016485650 = iter 183 261148370849 := by
  decide +kernel
/-- Cell 16 at j = 1537: u = 27811 + 1537*131072 = 201485475, B = 116055633682, arrivals 243/102. -/
theorem cell16_arrivals :
    iter 243 116055633682 = 1 ∧ iter 102 1044500703137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116055633682 ↔ P 1044500703137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 116055633682 ≠ iter k 1044500703137 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1537: u = 224419 + 1537*262144 = 403139747, B = 232208494354, arrivals 225/225. -/
theorem cell17_arrivals :
    iter 225 232208494354 = 1 ∧ iter 225 2089876449185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232208494354 ↔ P 2089876449185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 485957. -/
theorem cell17_meet : iter 68 232208494354 = iter 68 2089876449185 := by
  decide +kernel
/-- Cell 18 at j = 1537: u = 93347 + 1537*524288 = 805924003, B = 464212225810, arrivals 207/134. -/
theorem cell18_arrivals :
    iter 207 464212225810 = 1 ∧ iter 134 4177910032289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464212225810 ↔ P 4177910032289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 464212225810 ≠ iter k 4177910032289 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1537: u = 409824419 + 1537*452984832 = 696647511203, B = 401268966453010, arrivals 212/272. -/
theorem cell28_arrivals :
    iter 212 401268966453010 = 1 ∧ iter 272 3611420698077089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401268966453010 ↔ P 3611420698077089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 271, value 2. -/
theorem cell28_meet : iter 271 401268966453010 = iter 271 3611420698077089 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1537: [1, 5, 6, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3541906 ≠ iter k 31877153 ∧
    iter k 56661778 ≠ iter k 509956001 ∧
    iter k 113377042 ≠ iter k 1020393377 ∧
    iter k 14506815250 ≠ iter k 130561337249 ∧
    iter k 116055633682 ≠ iter k 1044500703137 ∧
    iter k 464212225810 ≠ iter k 4177910032289 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1537
