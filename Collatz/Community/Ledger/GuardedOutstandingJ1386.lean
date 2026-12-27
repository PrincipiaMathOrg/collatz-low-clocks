set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1386.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1386, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1386 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1386.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1386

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










/-- Cell 0 at j = 1386: u = 0 + 1386*2 = 2772, B = 1596754, arrivals 173/149. -/
theorem cell0_arrivals :
    iter 173 1596754 = 1 ∧ iter 149 14370785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1596754 ↔ P 14370785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 1596754 = iter 172 14370785 := by
  decide +kernel
/-- Cell 1 at j = 1386: u = 1 + 1386*4 = 5545, B = 3194002, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3194002 = 1 ∧ iter 90 28746017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3194002 ↔ P 28746017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 3206. -/
theorem cell1_meet : iter 48 3194002 = iter 48 28746017 := by
  decide +kernel
/-- Cell 2 at j = 1386: u = 7 + 1386*8 = 11095, B = 6390802, arrivals 137/151. -/
theorem cell2_arrivals :
    iter 137 6390802 = 1 ∧ iter 151 57517217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6390802 ↔ P 57517217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 6390802 = iter 150 57517217 := by
  decide +kernel
/-- Cell 3 at j = 1386: u = 11 + 1386*16 = 22187, B = 12779794, arrivals 84/103. -/
theorem cell3_arrivals :
    iter 84 12779794 = 1 ∧ iter 103 115018145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12779794 ↔ P 115018145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12779794 ≠ iter k 115018145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1386: u = 19 + 1386*32 = 44371, B = 25557778, arrivals 69/131. -/
theorem cell4_arrivals :
    iter 69 25557778 = 1 ∧ iter 131 230020001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25557778 ↔ P 230020001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 25557778 = iter 130 230020001 := by
  decide +kernel
/-- Cell 5 at j = 1386: u = 3 + 1386*64 = 88707, B = 51095314, arrivals 105/197. -/
theorem cell5_arrivals :
    iter 105 51095314 = 1 ∧ iter 197 459857825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51095314 ↔ P 459857825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 51095314 = iter 196 459857825 := by
  decide +kernel
/-- Cell 6 at j = 1386: u = 99 + 1386*128 = 177507, B = 102244114, arrivals 179/179. -/
theorem cell6_arrivals :
    iter 179 102244114 = 1 ∧ iter 179 920197025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102244114 ↔ P 920197025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 19432325. -/
theorem cell6_meet : iter 23 102244114 = iter 23 920197025 := by
  decide +kernel
/-- Cell 7 at j = 1386: u = 35 + 1386*256 = 354851, B = 204394258, arrivals 172/72. -/
theorem cell7_arrivals :
    iter 172 204394258 = 1 ∧ iter 72 1839548321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204394258 ↔ P 1839548321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 204394258 = iter 171 1839548321 := by
  decide +kernel
/-- Cell 8 at j = 1386: u = 419 + 1386*512 = 710051, B = 408989458, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 408989458 = 1 ∧ iter 181 3680905121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408989458 ↔ P 3680905121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 103642355. -/
theorem cell8_meet : iter 21 408989458 = iter 21 3680905121 := by
  decide +kernel
/-- Cell 9 at j = 1386: u = 675 + 1386*1024 = 1419939, B = 817884946, arrivals 182/182. -/
theorem cell9_arrivals :
    iter 182 817884946 = 1 ∧ iter 182 7360964513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817884946 ↔ P 7360964513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 2917898. -/
theorem cell9_meet : iter 43 817884946 = iter 43 7360964513 := by
  decide +kernel
/-- Cell 10 at j = 1386: u = 163 + 1386*2048 = 2838691, B = 1635086098, arrivals 159/110. -/
theorem cell10_arrivals :
    iter 159 1635086098 = 1 ∧ iter 110 14715774881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1635086098 ↔ P 14715774881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1635086098 ≠ iter k 14715774881 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1386: u = 1187 + 1386*4096 = 5678243, B = 3270668050, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 3270668050 = 1 ∧ iter 165 29436012449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3270668050 ↔ P 29436012449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 41069. -/
theorem cell11_meet : iter 67 3270668050 = iter 67 29436012449 := by
  decide +kernel
/-- Cell 12 at j = 1386: u = 7331 + 1386*8192 = 11361443, B = 6544191250, arrivals 93/231. -/
theorem cell12_arrivals :
    iter 93 6544191250 = 1 ∧ iter 231 58897721249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6544191250 ↔ P 58897721249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 6544191250 = iter 230 58897721249 := by
  decide +kernel
/-- Cell 13 at j = 1386: u = 3235 + 1386*16384 = 22711459, B = 13081800466, arrivals 167/113. -/
theorem cell13_arrivals :
    iter 167 13081800466 = 1 ∧ iter 113 117736204193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13081800466 ↔ P 117736204193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 166, value 2. -/
theorem cell13_meet : iter 166 13081800466 = iter 166 117736204193 := by
  decide +kernel
/-- Cell 14 at j = 1386: u = 11427 + 1386*32768 = 45427875, B = 26166456082, arrivals 179/206. -/
theorem cell14_arrivals :
    iter 179 26166456082 = 1 ∧ iter 206 235498104737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26166456082 ↔ P 235498104737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26166456082 ≠ iter k 235498104737 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1386: u = 27811 + 1386*131072 = 181693603, B = 104655515410, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 104655515410 = 1 ∧ iter 170 941899638689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104655515410 ↔ P 941899638689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 12292031. -/
theorem cell16_meet : iter 40 104655515410 = iter 40 941899638689 := by
  decide +kernel
/-- Cell 17 at j = 1386: u = 224419 + 1386*262144 = 363556003, B = 209408257810, arrivals 106/209. -/
theorem cell17_arrivals :
    iter 106 209408257810 = 1 ∧ iter 209 1884674320289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209408257810 ↔ P 1884674320289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 209408257810 ≠ iter k 1884674320289 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1386: u = 93347 + 1386*524288 = 726756515, B = 418611752722, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 418611752722 = 1 ∧ iter 172 3767505774497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418611752722 ↔ P 3767505774497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 71, value 2956682. -/
theorem cell18_meet : iter 71 418611752722 = iter 71 3767505774497 := by
  decide +kernel
/-- Cell 28 at j = 1386: u = 409824419 + 1386*452984832 = 628246801571, B = 361870157704978, arrivals 242/172. -/
theorem cell28_arrivals :
    iter 242 361870157704978 = 1 ∧ iter 172 3256831419344801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361870157704978 ↔ P 3256831419344801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 361870157704978 = iter 241 3256831419344801 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1386: [3, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12779794 ≠ iter k 115018145 ∧
    iter k 1635086098 ≠ iter k 14715774881 ∧
    iter k 26166456082 ≠ iter k 235498104737 ∧
    iter k 209408257810 ≠ iter k 1884674320289 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1386
