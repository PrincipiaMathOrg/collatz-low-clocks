set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3514.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3514, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3514 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3514.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3514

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










/-- Cell 0 at j = 3514: u = 0 + 3514*2 = 7028, B = 4048210, arrivals 103/160. -/
theorem cell0_arrivals :
    iter 103 4048210 = 1 ∧ iter 160 36433889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4048210 ↔ P 36433889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4048210 ≠ iter k 36433889 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3514: u = 1 + 3514*4 = 14057, B = 8096914, arrivals 112/112. -/
theorem cell1_arrivals :
    iter 112 8096914 = 1 ∧ iter 112 72872225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8096914 ↔ P 72872225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 182594. -/
theorem cell1_meet : iter 34 8096914 = iter 34 72872225 := by
  decide +kernel
/-- Cell 2 at j = 3514: u = 7 + 3514*8 = 28119, B = 16196626, arrivals 132/97. -/
theorem cell2_arrivals :
    iter 132 16196626 = 1 ∧ iter 97 145769633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16196626 ↔ P 145769633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16196626 ≠ iter k 145769633 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3514: u = 11 + 3514*16 = 56235, B = 32391442, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 32391442 = 1 ∧ iter 95 291522977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32391442 ↔ P 291522977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 1040042. -/
theorem cell3_meet : iter 43 32391442 = iter 43 291522977 := by
  decide +kernel
/-- Cell 4 at j = 3514: u = 19 + 3514*32 = 112467, B = 64781074, arrivals 145/99. -/
theorem cell4_arrivals :
    iter 145 64781074 = 1 ∧ iter 99 583029665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64781074 ↔ P 583029665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 64781074 = iter 144 583029665 := by
  decide +kernel
/-- Cell 5 at j = 3514: u = 3 + 3514*64 = 224899, B = 129541906, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 129541906 = 1 ∧ iter 116 1165877153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129541906 ↔ P 1165877153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 3462257. -/
theorem cell5_meet : iter 29 129541906 = iter 29 1165877153 := by
  decide +kernel
/-- Cell 6 at j = 3514: u = 99 + 3514*128 = 449891, B = 259137298, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 259137298 = 1 ∧ iter 117 2332235681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259137298 ↔ P 2332235681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 6925943. -/
theorem cell6_meet : iter 29 259137298 = iter 29 2332235681 := by
  decide +kernel
/-- Cell 7 at j = 3514: u = 35 + 3514*256 = 899619, B = 518180626, arrivals 83/167. -/
theorem cell7_arrivals :
    iter 83 518180626 = 1 ∧ iter 167 4663625633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518180626 ↔ P 4663625633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 518180626 = iter 166 4663625633 := by
  decide +kernel
/-- Cell 8 at j = 3514: u = 419 + 3514*512 = 1799587, B = 1036562194, arrivals 184/149. -/
theorem cell8_arrivals :
    iter 184 1036562194 = 1 ∧ iter 149 9329059745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036562194 ↔ P 9329059745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1036562194 ≠ iter k 9329059745 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3514: u = 675 + 3514*1024 = 3599011, B = 2073030418, arrivals 153/120. -/
theorem cell9_arrivals :
    iter 153 2073030418 = 1 ∧ iter 120 18657273761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2073030418 ↔ P 18657273761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2073030418 ≠ iter k 18657273761 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3514: u = 163 + 3514*2048 = 7196835, B = 4145377042, arrivals 94/113. -/
theorem cell10_arrivals :
    iter 94 4145377042 = 1 ∧ iter 113 37308393377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4145377042 ↔ P 37308393377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4145377042 ≠ iter k 37308393377 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3514: u = 1187 + 3514*4096 = 14394531, B = 8291249938, arrivals 171/152. -/
theorem cell11_arrivals :
    iter 171 8291249938 = 1 ∧ iter 152 74621249441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8291249938 ↔ P 74621249441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8291249938 ≠ iter k 74621249441 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3514: u = 7331 + 3514*8192 = 28794019, B = 16585355026, arrivals 145/245. -/
theorem cell12_arrivals :
    iter 145 16585355026 = 1 ∧ iter 245 149268195233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16585355026 ↔ P 149268195233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 16585355026 = iter 244 149268195233 := by
  decide +kernel
/-- Cell 13 at j = 3514: u = 3235 + 3514*16384 = 57576611, B = 33164128018, arrivals 173/273. -/
theorem cell13_arrivals :
    iter 173 33164128018 = 1 ∧ iter 273 298477152161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33164128018 ↔ P 298477152161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 33164128018 = iter 272 298477152161 := by
  decide +kernel
/-- Cell 14 at j = 3514: u = 11427 + 3514*32768 = 115158179, B = 66331111186, arrivals 90/174. -/
theorem cell14_arrivals :
    iter 90 66331111186 = 1 ∧ iter 174 596980000673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66331111186 ↔ P 596980000673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 173, value 2. -/
theorem cell14_meet : iter 173 66331111186 = iter 173 596980000673 := by
  decide +kernel
/-- Cell 16 at j = 3514: u = 27811 + 3514*131072 = 460614819, B = 265314135826, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 265314135826 = 1 ∧ iter 146 2387827222433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265314135826 ↔ P 2387827222433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 26651450. -/
theorem cell16_meet : iter 64 265314135826 = iter 64 2387827222433 := by
  decide +kernel
/-- Cell 17 at j = 3514: u = 224419 + 3514*262144 = 921398435, B = 530725498642, arrivals 77/193. -/
theorem cell17_arrivals :
    iter 77 530725498642 = 1 ∧ iter 193 4776529487777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530725498642 ↔ P 4776529487777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 530725498642 = iter 192 4776529487777 := by
  decide +kernel
/-- Cell 18 at j = 3514: u = 93347 + 3514*524288 = 1842441379, B = 1061246234386, arrivals 151/316. -/
theorem cell18_arrivals :
    iter 151 1061246234386 = 1 ∧ iter 316 9551216109473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1061246234386 ↔ P 9551216109473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1061246234386 ≠ iter k 9551216109473 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3514: u = 409824419 + 3514*452984832 = 1592198524067, B = 917106349862674, arrivals 251/256. -/
theorem cell28_arrivals :
    iter 251 917106349862674 = 1 ∧ iter 256 8253957148764065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917106349862674 ↔ P 8253957148764065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 917106349862674 ≠ iter k 8253957148764065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3514: [0, 2, 8, 9, 10, 11, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4048210 ≠ iter k 36433889 ∧
    iter k 16196626 ≠ iter k 145769633 ∧
    iter k 1036562194 ≠ iter k 9329059745 ∧
    iter k 2073030418 ≠ iter k 18657273761 ∧
    iter k 4145377042 ≠ iter k 37308393377 ∧
    iter k 8291249938 ≠ iter k 74621249441 ∧
    iter k 1061246234386 ≠ iter k 9551216109473 ∧
    iter k 917106349862674 ≠ iter k 8253957148764065 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3514
