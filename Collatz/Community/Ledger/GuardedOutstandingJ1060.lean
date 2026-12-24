set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1060.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1060, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1060 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1060.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1060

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










/-- Cell 0 at j = 1060: u = 0 + 1060*2 = 2120, B = 1221202, arrivals 76/114. -/
theorem cell0_arrivals :
    iter 76 1221202 = 1 ∧ iter 114 10990817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221202 ↔ P 10990817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 113, value 2. -/
theorem cell0_meet : iter 113 1221202 = iter 113 10990817 := by
  decide +kernel
/-- Cell 1 at j = 1060: u = 1 + 1060*4 = 4241, B = 2442898, arrivals 61/77. -/
theorem cell1_arrivals :
    iter 61 2442898 = 1 ∧ iter 77 21986081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2442898 ↔ P 21986081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 2442898 = iter 76 21986081 := by
  decide +kernel
/-- Cell 2 at j = 1060: u = 7 + 1060*8 = 8487, B = 4888594, arrivals 135/238. -/
theorem cell2_arrivals :
    iter 135 4888594 = 1 ∧ iter 238 43997345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4888594 ↔ P 43997345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4888594 ≠ iter k 43997345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1060: u = 11 + 1060*16 = 16971, B = 9775378, arrivals 117/163. -/
theorem cell3_arrivals :
    iter 117 9775378 = 1 ∧ iter 163 87978401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9775378 ↔ P 87978401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 9775378 = iter 162 87978401 := by
  decide +kernel
/-- Cell 4 at j = 1060: u = 19 + 1060*32 = 33939, B = 19548946, arrivals 118/80. -/
theorem cell4_arrivals :
    iter 118 19548946 = 1 ∧ iter 80 175940513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19548946 ↔ P 175940513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 19548946 = iter 117 175940513 := by
  decide +kernel
/-- Cell 5 at j = 1060: u = 3 + 1060*64 = 67843, B = 39077650, arrivals 146/49. -/
theorem cell5_arrivals :
    iter 146 39077650 = 1 ∧ iter 49 351698849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39077650 ↔ P 351698849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39077650 ≠ iter k 351698849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1060: u = 99 + 1060*128 = 135779, B = 78208786, arrivals 120/147. -/
theorem cell6_arrivals :
    iter 120 78208786 = 1 ∧ iter 147 703879073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78208786 ↔ P 703879073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 78208786 ≠ iter k 703879073 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1060: u = 35 + 1060*256 = 271395, B = 156323602, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 156323602 = 1 ∧ iter 216 1406912417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156323602 ↔ P 1406912417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15650012. -/
theorem cell7_meet : iter 16 156323602 = iter 16 1406912417 := by
  decide +kernel
/-- Cell 8 at j = 1060: u = 419 + 1060*512 = 543139, B = 312848146, arrivals 206/114. -/
theorem cell8_arrivals :
    iter 206 312848146 = 1 ∧ iter 114 2815633313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312848146 ↔ P 2815633313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 312848146 = iter 205 2815633313 := by
  decide +kernel
/-- Cell 9 at j = 1060: u = 675 + 1060*1024 = 1086115, B = 625602322, arrivals 161/137. -/
theorem cell9_arrivals :
    iter 161 625602322 = 1 ∧ iter 137 5630420897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625602322 ↔ P 5630420897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 625602322 = iter 160 5630420897 := by
  decide +kernel
/-- Cell 10 at j = 1060: u = 163 + 1060*2048 = 2171043, B = 1250520850, arrivals 124/181. -/
theorem cell10_arrivals :
    iter 124 1250520850 = 1 ∧ iter 181 11254687649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1250520850 ↔ P 11254687649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1250520850 ≠ iter k 11254687649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1060: u = 1187 + 1060*4096 = 4342947, B = 2501537554, arrivals 228/228. -/
theorem cell11_arrivals :
    iter 228 2501537554 = 1 ∧ iter 228 22513837985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2501537554 ↔ P 22513837985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 39619793. -/
theorem cell11_meet : iter 25 2501537554 = iter 25 22513837985 := by
  decide +kernel
/-- Cell 12 at j = 1060: u = 7331 + 1060*8192 = 8690851, B = 5005930258, arrivals 118/248. -/
theorem cell12_arrivals :
    iter 118 5005930258 = 1 ∧ iter 248 45053372321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5005930258 ↔ P 45053372321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 5005930258 = iter 247 45053372321 := by
  decide +kernel
/-- Cell 13 at j = 1060: u = 3235 + 1060*16384 = 17370275, B = 10005278482, arrivals 211/173. -/
theorem cell13_arrivals :
    iter 211 10005278482 = 1 ∧ iter 173 90047506337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10005278482 ↔ P 90047506337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 10005278482 = iter 210 90047506337 := by
  decide +kernel
/-- Cell 14 at j = 1060: u = 11427 + 1060*32768 = 34745507, B = 20013412114, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 20013412114 = 1 ∧ iter 158 180120709025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20013412114 ↔ P 180120709025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 21155591. -/
theorem cell14_meet : iter 40 20013412114 = iter 40 180120709025 := by
  decide +kernel
/-- Cell 16 at j = 1060: u = 27811 + 1060*131072 = 138964131, B = 80043339538, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 80043339538 = 1 ∧ iter 160 720390055841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80043339538 ↔ P 720390055841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 131, value 911. -/
theorem cell16_meet : iter 131 80043339538 = iter 131 720390055841 := by
  decide +kernel
/-- Cell 17 at j = 1060: u = 224419 + 1060*262144 = 278097059, B = 160183906066, arrivals 253/145. -/
theorem cell17_arrivals :
    iter 253 160183906066 = 1 ∧ iter 145 1441655154593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160183906066 ↔ P 1441655154593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 160183906066 = iter 252 1441655154593 := by
  decide +kernel
/-- Cell 18 at j = 1060: u = 93347 + 1060*524288 = 555838627, B = 320163049234, arrivals 273/189. -/
theorem cell18_arrivals :
    iter 273 320163049234 = 1 ∧ iter 189 2881467443105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320163049234 ↔ P 2881467443105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 320163049234 = iter 272 2881467443105 := by
  decide +kernel
/-- Cell 28 at j = 1060: u = 409824419 + 1060*452984832 = 480573746339, B = 276810477891346, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 276810477891346 = 1 ∧ iter 221 2491294301022113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276810477891346 ↔ P 2491294301022113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 185166146036. -/
theorem cell28_meet : iter 47 276810477891346 = iter 47 2491294301022113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1060: [2, 5, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4888594 ≠ iter k 43997345 ∧
    iter k 39077650 ≠ iter k 351698849 ∧
    iter k 78208786 ≠ iter k 703879073 ∧
    iter k 1250520850 ≠ iter k 11254687649 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ1060
