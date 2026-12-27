set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2350.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2350, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2350 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2350.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2350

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










/-- Cell 0 at j = 2350: u = 0 + 2350*2 = 4700, B = 2707282, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2707282 = 1 ∧ iter 93 24365537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2707282 ↔ P 24365537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 103025. -/
theorem cell0_meet : iter 38 2707282 = iter 38 24365537 := by
  decide +kernel
/-- Cell 1 at j = 2350: u = 1 + 2350*4 = 9401, B = 5415058, arrivals 94/62. -/
theorem cell1_arrivals :
    iter 94 5415058 = 1 ∧ iter 62 48735521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5415058 ↔ P 48735521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 5415058 = iter 93 48735521 := by
  decide +kernel
/-- Cell 2 at j = 2350: u = 7 + 2350*8 = 18807, B = 10832914, arrivals 171/179. -/
theorem cell2_arrivals :
    iter 171 10832914 = 1 ∧ iter 179 97496225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10832914 ↔ P 97496225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 10832914 = iter 178 97496225 := by
  decide +kernel
/-- Cell 3 at j = 2350: u = 11 + 2350*16 = 37611, B = 21664018, arrivals 96/115. -/
theorem cell3_arrivals :
    iter 96 21664018 = 1 ∧ iter 115 194976161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21664018 ↔ P 194976161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21664018 ≠ iter k 194976161 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2350: u = 19 + 2350*32 = 75219, B = 43326226, arrivals 173/173. -/
theorem cell4_arrivals :
    iter 173 43326226 = 1 ∧ iter 173 389936033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43326226 ↔ P 389936033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 68699. -/
theorem cell4_meet : iter 41 43326226 = iter 41 389936033 := by
  decide +kernel
/-- Cell 5 at j = 2350: u = 3 + 2350*64 = 150403, B = 86632210, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 86632210 = 1 ∧ iter 98 779689889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86632210 ↔ P 779689889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 6174434. -/
theorem cell5_meet : iter 26 86632210 = iter 26 779689889 := by
  decide +kernel
/-- Cell 6 at j = 2350: u = 99 + 2350*128 = 300899, B = 173317906, arrivals 129/156. -/
theorem cell6_arrivals :
    iter 129 173317906 = 1 ∧ iter 156 1559861153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173317906 ↔ P 1559861153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 173317906 ≠ iter k 1559861153 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2350: u = 35 + 2350*256 = 601635, B = 346541842, arrivals 157/122. -/
theorem cell7_arrivals :
    iter 157 346541842 = 1 ∧ iter 122 3118876577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346541842 ↔ P 3118876577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 346541842 ≠ iter k 3118876577 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2350: u = 419 + 2350*512 = 1203619, B = 693284626, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 693284626 = 1 ∧ iter 166 6239561633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693284626 ↔ P 6239561633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 78082589. -/
theorem cell8_meet : iter 19 693284626 = iter 19 6239561633 := by
  decide +kernel
/-- Cell 9 at j = 2350: u = 675 + 2350*1024 = 2407075, B = 1386475282, arrivals 132/178. -/
theorem cell9_arrivals :
    iter 132 1386475282 = 1 ∧ iter 178 12478277537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1386475282 ↔ P 12478277537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 1386475282 = iter 177 12478277537 := by
  decide +kernel
/-- Cell 10 at j = 2350: u = 163 + 2350*2048 = 4812963, B = 2772266770, arrivals 125/244. -/
theorem cell10_arrivals :
    iter 125 2772266770 = 1 ∧ iter 244 24950400929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2772266770 ↔ P 24950400929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2772266770 ≠ iter k 24950400929 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2350: u = 1187 + 2350*4096 = 9626787, B = 5545029394, arrivals 161/207. -/
theorem cell11_arrivals :
    iter 161 5545029394 = 1 ∧ iter 207 49905264545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5545029394 ↔ P 49905264545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5545029394 = iter 206 49905264545 := by
  decide +kernel
/-- Cell 12 at j = 2350: u = 7331 + 2350*8192 = 19258531, B = 11092913938, arrivals 181/189. -/
theorem cell12_arrivals :
    iter 181 11092913938 = 1 ∧ iter 189 99836225441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11092913938 ↔ P 99836225441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11092913938 = iter 188 99836225441 := by
  decide +kernel
/-- Cell 13 at j = 2350: u = 3235 + 2350*16384 = 38505635, B = 22179245842, arrivals 163/266. -/
theorem cell13_arrivals :
    iter 163 22179245842 = 1 ∧ iter 266 199613212577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22179245842 ↔ P 199613212577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22179245842 ≠ iter k 199613212577 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2350: u = 11427 + 2350*32768 = 77016227, B = 44361346834, arrivals 145/210. -/
theorem cell14_arrivals :
    iter 145 44361346834 = 1 ∧ iter 210 399252121505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44361346834 ↔ P 399252121505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44361346834 ≠ iter k 399252121505 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2350: u = 27811 + 2350*131072 = 308047011, B = 177435078418, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 177435078418 = 1 ∧ iter 128 1596915705761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177435078418 ↔ P 1596915705761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 2792. -/
theorem cell16_meet : iter 102 177435078418 = iter 102 1596915705761 := by
  decide +kernel
/-- Cell 17 at j = 2350: u = 224419 + 2350*262144 = 616262819, B = 354967383826, arrivals 140/270. -/
theorem cell17_arrivals :
    iter 140 354967383826 = 1 ∧ iter 270 3194706454433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354967383826 ↔ P 3194706454433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 354967383826 = iter 269 3194706454433 := by
  decide +kernel
/-- Cell 18 at j = 2350: u = 93347 + 2350*524288 = 1232170147, B = 709730004754, arrivals 130/233. -/
theorem cell18_arrivals :
    iter 130 709730004754 = 1 ∧ iter 233 6387570042785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 709730004754 ↔ P 6387570042785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 709730004754 ≠ iter k 6387570042785 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2350: u = 409824419 + 2350*452984832 = 1064924179619, B = 613396327460626, arrivals 238/192. -/
theorem cell28_arrivals :
    iter 238 613396327460626 = 1 ∧ iter 192 5520566947145633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613396327460626 ↔ P 5520566947145633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 613396327460626 = iter 237 5520566947145633 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2350: [3, 6, 7, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21664018 ≠ iter k 194976161 ∧
    iter k 173317906 ≠ iter k 1559861153 ∧
    iter k 346541842 ≠ iter k 3118876577 ∧
    iter k 2772266770 ≠ iter k 24950400929 ∧
    iter k 22179245842 ≠ iter k 199613212577 ∧
    iter k 44361346834 ≠ iter k 399252121505 ∧
    iter k 709730004754 ≠ iter k 6387570042785 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2350
