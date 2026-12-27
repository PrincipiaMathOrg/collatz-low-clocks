set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3491.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3491, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3491 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3491.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3491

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










/-- Cell 0 at j = 3491: u = 0 + 3491*2 = 6982, B = 4021714, arrivals 95/149. -/
theorem cell0_arrivals :
    iter 95 4021714 = 1 ∧ iter 149 36195425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4021714 ↔ P 36195425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4021714 = iter 148 36195425 := by
  decide +kernel
/-- Cell 1 at j = 3491: u = 1 + 3491*4 = 13965, B = 8043922, arrivals 96/150. -/
theorem cell1_arrivals :
    iter 96 8043922 = 1 ∧ iter 150 72395297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8043922 ↔ P 72395297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 8043922 = iter 149 72395297 := by
  decide +kernel
/-- Cell 2 at j = 3491: u = 7 + 3491*8 = 27935, B = 16090642, arrivals 67/81. -/
theorem cell2_arrivals :
    iter 67 16090642 = 1 ∧ iter 81 144815777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16090642 ↔ P 144815777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 2. -/
theorem cell2_meet : iter 80 16090642 = iter 80 144815777 := by
  decide +kernel
/-- Cell 3 at j = 3491: u = 11 + 3491*16 = 55867, B = 32179474, arrivals 98/171. -/
theorem cell3_arrivals :
    iter 98 32179474 = 1 ∧ iter 171 289615265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32179474 ↔ P 289615265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32179474 ≠ iter k 289615265 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3491: u = 19 + 3491*32 = 111731, B = 64357138, arrivals 118/107. -/
theorem cell4_arrivals :
    iter 118 64357138 = 1 ∧ iter 107 579214241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64357138 ↔ P 579214241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64357138 ≠ iter k 579214241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3491: u = 3 + 3491*64 = 223427, B = 128694034, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 128694034 = 1 ∧ iter 119 1158246305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128694034 ↔ P 1158246305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 104834. -/
theorem cell5_meet : iter 80 128694034 = iter 80 1158246305 := by
  decide +kernel
/-- Cell 6 at j = 3491: u = 99 + 3491*128 = 446947, B = 257441554, arrivals 182/182. -/
theorem cell6_arrivals :
    iter 182 257441554 = 1 ∧ iter 182 2316973985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257441554 ↔ P 2316973985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 344. -/
theorem cell6_meet : iter 159 257441554 = iter 159 2316973985 := by
  decide +kernel
/-- Cell 7 at j = 3491: u = 35 + 3491*256 = 893731, B = 514789138, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 514789138 = 1 ∧ iter 121 4633102241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514789138 ↔ P 4633102241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 97, value 2333. -/
theorem cell7_meet : iter 97 514789138 = iter 97 4633102241 := by
  decide +kernel
/-- Cell 8 at j = 3491: u = 419 + 3491*512 = 1787811, B = 1029779218, arrivals 176/176. -/
theorem cell8_arrivals :
    iter 176 1029779218 = 1 ∧ iter 176 9268012961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029779218 ↔ P 9268012961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 5690. -/
theorem cell8_meet : iter 130 1029779218 = iter 130 9268012961 := by
  decide +kernel
/-- Cell 9 at j = 3491: u = 675 + 3491*1024 = 3575459, B = 2059464466, arrivals 88/88. -/
theorem cell9_arrivals :
    iter 88 2059464466 = 1 ∧ iter 88 18535180193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2059464466 ↔ P 18535180193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 581195. -/
theorem cell9_meet : iter 53 2059464466 = iter 53 18535180193 := by
  decide +kernel
/-- Cell 10 at j = 3491: u = 163 + 3491*2048 = 7149731, B = 4118245138, arrivals 124/159. -/
theorem cell10_arrivals :
    iter 124 4118245138 = 1 ∧ iter 159 37064206241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4118245138 ↔ P 37064206241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4118245138 ≠ iter k 37064206241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3491: u = 1187 + 3491*4096 = 14300323, B = 8236986130, arrivals 179/160. -/
theorem cell11_arrivals :
    iter 179 8236986130 = 1 ∧ iter 160 74132875169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8236986130 ↔ P 74132875169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8236986130 ≠ iter k 74132875169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3491: u = 7331 + 3491*8192 = 28605603, B = 16476827410, arrivals 161/161. -/
theorem cell12_arrivals :
    iter 161 16476827410 = 1 ∧ iter 161 148291446689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16476827410 ↔ P 148291446689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 9797159. -/
theorem cell12_meet : iter 44 16476827410 = iter 44 148291446689 := by
  decide +kernel
/-- Cell 13 at j = 3491: u = 3235 + 3491*16384 = 57199779, B = 32947072786, arrivals 127/227. -/
theorem cell13_arrivals :
    iter 127 32947072786 = 1 ∧ iter 227 296523655073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32947072786 ↔ P 296523655073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 32947072786 = iter 226 296523655073 := by
  decide +kernel
/-- Cell 14 at j = 3491: u = 11427 + 3491*32768 = 114404515, B = 65897000722, arrivals 125/182. -/
theorem cell14_arrivals :
    iter 125 65897000722 = 1 ∧ iter 182 593073006497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65897000722 ↔ P 593073006497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65897000722 ≠ iter k 593073006497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3491: u = 27811 + 3491*131072 = 457600163, B = 263577693970, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 263577693970 = 1 ∧ iter 165 2372199245729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263577693970 ↔ P 2372199245729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 782735609. -/
theorem cell16_meet : iter 29 263577693970 = iter 29 2372199245729 := by
  decide +kernel
/-- Cell 17 at j = 3491: u = 224419 + 3491*262144 = 915369123, B = 527252614930, arrivals 269/269. -/
theorem cell17_arrivals :
    iter 269 527252614930 = 1 ∧ iter 269 4745273534369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527252614930 ↔ P 4745273534369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 75, value 2094761. -/
theorem cell17_meet : iter 75 527252614930 = iter 75 4745273534369 := by
  decide +kernel
/-- Cell 18 at j = 3491: u = 93347 + 3491*524288 = 1830382755, B = 1054300466962, arrivals 110/270. -/
theorem cell18_arrivals :
    iter 110 1054300466962 = 1 ∧ iter 270 9488704202657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054300466962 ↔ P 9488704202657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1054300466962 = iter 269 9488704202657 := by
  decide +kernel
/-- Cell 28 at j = 3491: u = 409824419 + 3491*452984832 = 1581779872931, B = 911105206808338, arrivals 199/172. -/
theorem cell28_arrivals :
    iter 199 911105206808338 = 1 ∧ iter 172 8199946861275041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911105206808338 ↔ P 8199946861275041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 911105206808338 ≠ iter k 8199946861275041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3491: [3, 4, 10, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32179474 ≠ iter k 289615265 ∧
    iter k 64357138 ≠ iter k 579214241 ∧
    iter k 4118245138 ≠ iter k 37064206241 ∧
    iter k 8236986130 ≠ iter k 74132875169 ∧
    iter k 65897000722 ≠ iter k 593073006497 ∧
    iter k 911105206808338 ≠ iter k 8199946861275041 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3491
