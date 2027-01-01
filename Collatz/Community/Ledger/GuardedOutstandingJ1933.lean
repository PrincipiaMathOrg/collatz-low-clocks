set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1933.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1933, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1933 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1933.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1933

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










/-- Cell 0 at j = 1933: u = 0 + 1933*2 = 3866, B = 2226898, arrivals 80/126. -/
theorem cell0_arrivals :
    iter 80 2226898 = 1 ∧ iter 126 20042081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226898 ↔ P 20042081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2226898 = iter 125 20042081 := by
  decide +kernel
/-- Cell 1 at j = 1933: u = 1 + 1933*4 = 7733, B = 4454290, arrivals 108/119. -/
theorem cell1_arrivals :
    iter 108 4454290 = 1 ∧ iter 119 40088609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4454290 ↔ P 40088609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4454290 ≠ iter k 40088609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1933: u = 7 + 1933*8 = 15471, B = 8911378, arrivals 109/204. -/
theorem cell2_arrivals :
    iter 109 8911378 = 1 ∧ iter 204 80202401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8911378 ↔ P 80202401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8911378 ≠ iter k 80202401 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1933: u = 11 + 1933*16 = 30939, B = 17820946, arrivals 110/110. -/
theorem cell3_arrivals :
    iter 110 17820946 = 1 ∧ iter 110 160388513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17820946 ↔ P 160388513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 476300. -/
theorem cell3_meet : iter 29 17820946 = iter 29 160388513 := by
  decide +kernel
/-- Cell 4 at j = 1933: u = 19 + 1933*32 = 61875, B = 35640082, arrivals 130/114. -/
theorem cell4_arrivals :
    iter 130 35640082 = 1 ∧ iter 114 320760737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35640082 ↔ P 320760737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 35640082 = iter 129 320760737 := by
  decide +kernel
/-- Cell 5 at j = 1933: u = 3 + 1933*64 = 123715, B = 71259922, arrivals 207/123. -/
theorem cell5_arrivals :
    iter 207 71259922 = 1 ∧ iter 123 641339297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71259922 ↔ P 641339297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 206, value 2. -/
theorem cell5_meet : iter 206 71259922 = iter 206 641339297 := by
  decide +kernel
/-- Cell 6 at j = 1933: u = 99 + 1933*128 = 247523, B = 142573330, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 142573330 = 1 ∧ iter 86 1283159969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142573330 ↔ P 1283159969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 2143433. -/
theorem cell6_meet : iter 33 142573330 = iter 33 1283159969 := by
  decide +kernel
/-- Cell 7 at j = 1933: u = 35 + 1933*256 = 494883, B = 285052690, arrivals 125/117. -/
theorem cell7_arrivals :
    iter 125 285052690 = 1 ∧ iter 117 2565474209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285052690 ↔ P 2565474209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 2. -/
theorem cell7_meet : iter 124 285052690 = iter 124 2565474209 := by
  decide +kernel
/-- Cell 8 at j = 1933: u = 419 + 1933*512 = 990115, B = 570306322, arrivals 191/210. -/
theorem cell8_arrivals :
    iter 191 570306322 = 1 ∧ iter 210 5132756897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570306322 ↔ P 5132756897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 570306322 ≠ iter k 5132756897 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1933: u = 675 + 1933*1024 = 1980067, B = 1140518674, arrivals 89/192. -/
theorem cell9_arrivals :
    iter 89 1140518674 = 1 ∧ iter 192 10264668065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140518674 ↔ P 10264668065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1140518674 ≠ iter k 10264668065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1933: u = 163 + 1933*2048 = 3958947, B = 2280353554, arrivals 74/128. -/
theorem cell10_arrivals :
    iter 74 2280353554 = 1 ∧ iter 128 20523181985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2280353554 ↔ P 20523181985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2280353554 = iter 127 20523181985 := by
  decide +kernel
/-- Cell 11 at j = 1933: u = 1187 + 1933*4096 = 7918755, B = 4561202962, arrivals 175/129. -/
theorem cell11_arrivals :
    iter 175 4561202962 = 1 ∧ iter 129 41050826657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4561202962 ↔ P 41050826657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4561202962 = iter 174 41050826657 := by
  decide +kernel
/-- Cell 12 at j = 1933: u = 7331 + 1933*8192 = 15842467, B = 9125261074, arrivals 138/138. -/
theorem cell12_arrivals :
    iter 138 9125261074 = 1 ∧ iter 138 82127349665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9125261074 ↔ P 82127349665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 103241. -/
theorem cell12_meet : iter 83 9125261074 = iter 83 82127349665 := by
  decide +kernel
/-- Cell 13 at j = 1933: u = 3235 + 1933*16384 = 31673507, B = 18243940114, arrivals 107/107. -/
theorem cell13_arrivals :
    iter 107 18243940114 = 1 ∧ iter 107 164195461025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18243940114 ↔ P 164195461025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 1355987. -/
theorem cell13_meet : iter 47 18243940114 = iter 47 164195461025 := by
  decide +kernel
/-- Cell 14 at j = 1933: u = 11427 + 1933*32768 = 63351971, B = 36490735378, arrivals 124/197. -/
theorem cell14_arrivals :
    iter 124 36490735378 = 1 ∧ iter 197 328416618401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36490735378 ↔ P 328416618401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36490735378 ≠ iter k 328416618401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1933: u = 27811 + 1933*131072 = 253389987, B = 145952632594, arrivals 180/110. -/
theorem cell16_arrivals :
    iter 180 145952632594 = 1 ∧ iter 110 1313573693345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145952632594 ↔ P 1313573693345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 145952632594 = iter 179 1313573693345 := by
  decide +kernel
/-- Cell 17 at j = 1933: u = 224419 + 1933*262144 = 506948771, B = 292002492178, arrivals 211/211. -/
theorem cell17_arrivals :
    iter 211 292002492178 = 1 ∧ iter 211 2628022429601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292002492178 ↔ P 2628022429601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 625757015. -/
theorem cell17_meet : iter 58 292002492178 = iter 58 2628022429601 := by
  decide +kernel
/-- Cell 18 at j = 1933: u = 93347 + 1933*524288 = 1013542051, B = 583800221458, arrivals 128/239. -/
theorem cell18_arrivals :
    iter 128 583800221458 = 1 ∧ iter 239 5254201993121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583800221458 ↔ P 5254201993121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 583800221458 ≠ iter k 5254201993121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1933: u = 409824419 + 1933*452984832 = 876029504675, B = 504592994692882, arrivals 187/309. -/
theorem cell28_arrivals :
    iter 187 504592994692882 = 1 ∧ iter 309 4541336952235937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504592994692882 ↔ P 4541336952235937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 308, value 2. -/
theorem cell28_meet : iter 308 504592994692882 = iter 308 4541336952235937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1933: [1, 2, 8, 9, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4454290 ≠ iter k 40088609 ∧
    iter k 8911378 ≠ iter k 80202401 ∧
    iter k 570306322 ≠ iter k 5132756897 ∧
    iter k 1140518674 ≠ iter k 10264668065 ∧
    iter k 36490735378 ≠ iter k 328416618401 ∧
    iter k 583800221458 ≠ iter k 5254201993121 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1933
