set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1124.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1124, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1124 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1124.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1124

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










/-- Cell 0 at j = 1124: u = 0 + 1124*2 = 2248, B = 1294930, arrivals 103/122. -/
theorem cell0_arrivals :
    iter 103 1294930 = 1 ∧ iter 122 11654369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1294930 ↔ P 11654369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1294930 ≠ iter k 11654369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1124: u = 1 + 1124*4 = 4497, B = 2590354, arrivals 66/150. -/
theorem cell1_arrivals :
    iter 66 2590354 = 1 ∧ iter 150 23313185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2590354 ↔ P 23313185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 149, value 2. -/
theorem cell1_meet : iter 149 2590354 = iter 149 23313185 := by
  decide +kernel
/-- Cell 2 at j = 1124: u = 7 + 1124*8 = 8999, B = 5183506, arrivals 143/162. -/
theorem cell2_arrivals :
    iter 143 5183506 = 1 ∧ iter 162 46651553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5183506 ↔ P 46651553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5183506 ≠ iter k 46651553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1124: u = 11 + 1124*16 = 17995, B = 10365202, arrivals 144/144. -/
theorem cell3_arrivals :
    iter 144 10365202 = 1 ∧ iter 144 93286817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10365202 ↔ P 93286817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 58, value 22214. -/
theorem cell3_meet : iter 58 10365202 = iter 58 93286817 := by
  decide +kernel
/-- Cell 4 at j = 1124: u = 19 + 1124*32 = 35987, B = 20728594, arrivals 72/145. -/
theorem cell4_arrivals :
    iter 72 20728594 = 1 ∧ iter 145 186557345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20728594 ↔ P 186557345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20728594 ≠ iter k 186557345 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1124: u = 3 + 1124*64 = 71939, B = 41436946, arrivals 154/73. -/
theorem cell5_arrivals :
    iter 154 41436946 = 1 ∧ iter 73 372932513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41436946 ↔ P 372932513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 41436946 ≠ iter k 372932513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1124: u = 99 + 1124*128 = 143971, B = 82927378, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 82927378 = 1 ∧ iter 147 746346401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82927378 ↔ P 746346401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 51, value 31205. -/
theorem cell6_meet : iter 51 82927378 = iter 51 746346401 := by
  decide +kernel
/-- Cell 7 at j = 1124: u = 35 + 1124*256 = 287779, B = 165760786, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 165760786 = 1 ∧ iter 110 1491847073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165760786 ↔ P 1491847073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16594796. -/
theorem cell7_meet : iter 16 165760786 = iter 16 1491847073 := by
  decide +kernel
/-- Cell 8 at j = 1124: u = 419 + 1124*512 = 575907, B = 331722514, arrivals 168/195. -/
theorem cell8_arrivals :
    iter 168 331722514 = 1 ∧ iter 195 2985502625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331722514 ↔ P 2985502625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 331722514 ≠ iter k 2985502625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1124: u = 675 + 1124*1024 = 1151651, B = 663351058, arrivals 196/196. -/
theorem cell9_arrivals :
    iter 196 663351058 = 1 ∧ iter 196 5970159521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663351058 ↔ P 5970159521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 1263602. -/
theorem cell9_meet : iter 55 663351058 = iter 55 5970159521 := by
  decide +kernel
/-- Cell 10 at j = 1124: u = 163 + 1124*2048 = 2302115, B = 1326018322, arrivals 132/197. -/
theorem cell10_arrivals :
    iter 132 1326018322 = 1 ∧ iter 197 11934164897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326018322 ↔ P 11934164897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1326018322 ≠ iter k 11934164897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1124: u = 1187 + 1124*4096 = 4605091, B = 2652532498, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 2652532498 = 1 ∧ iter 190 23872792481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2652532498 ↔ P 23872792481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 62, value 3197441. -/
theorem cell11_meet : iter 62 2652532498 = iter 62 23872792481 := by
  decide +kernel
/-- Cell 12 at j = 1124: u = 7331 + 1124*8192 = 9215139, B = 5307920146, arrivals 153/191. -/
theorem cell12_arrivals :
    iter 153 5307920146 = 1 ∧ iter 191 47771281313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5307920146 ↔ P 47771281313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5307920146 = iter 190 47771281313 := by
  decide +kernel
/-- Cell 13 at j = 1124: u = 3235 + 1124*16384 = 18418851, B = 10609258258, arrivals 146/130. -/
theorem cell13_arrivals :
    iter 146 10609258258 = 1 ∧ iter 130 95483324321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10609258258 ↔ P 95483324321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 10609258258 = iter 145 95483324321 := by
  decide +kernel
/-- Cell 14 at j = 1124: u = 11427 + 1124*32768 = 36842659, B = 21221371666, arrivals 82/131. -/
theorem cell14_arrivals :
    iter 82 21221371666 = 1 ∧ iter 131 190992344993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21221371666 ↔ P 190992344993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 21221371666 ≠ iter k 190992344993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1124: u = 27811 + 1124*131072 = 147352739, B = 84875177746, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 84875177746 = 1 ∧ iter 149 763876599713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84875177746 ↔ P 763876599713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 857. -/
theorem cell16_meet : iter 128 84875177746 = iter 128 763876599713 := by
  decide +kernel
/-- Cell 17 at j = 1124: u = 224419 + 1124*262144 = 294874275, B = 169847582482, arrivals 185/215. -/
theorem cell17_arrivals :
    iter 185 169847582482 = 1 ∧ iter 215 1528628242337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169847582482 ↔ P 1528628242337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 169847582482 = iter 214 1528628242337 := by
  decide +kernel
/-- Cell 18 at j = 1124: u = 93347 + 1124*524288 = 589393059, B = 339490402066, arrivals 121/121. -/
theorem cell18_arrivals :
    iter 121 339490402066 = 1 ∧ iter 121 3055413618593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339490402066 ↔ P 3055413618593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 36, value 70886981. -/
theorem cell18_meet : iter 36 339490402066 = iter 36 3055413618593 := by
  decide +kernel
/-- Cell 28 at j = 1124: u = 409824419 + 1124*452984832 = 509564775587, B = 293509310738194, arrivals 140/140. -/
theorem cell28_arrivals :
    iter 140 293509310738194 = 1 ∧ iter 140 2641583796643745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293509310738194 ↔ P 2641583796643745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 55219627928. -/
theorem cell28_meet : iter 52 293509310738194 = iter 52 2641583796643745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1124: [0, 2, 4, 5, 8, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1294930 ≠ iter k 11654369 ∧
    iter k 5183506 ≠ iter k 46651553 ∧
    iter k 20728594 ≠ iter k 186557345 ∧
    iter k 41436946 ≠ iter k 372932513 ∧
    iter k 331722514 ≠ iter k 2985502625 ∧
    iter k 1326018322 ≠ iter k 11934164897 ∧
    iter k 21221371666 ≠ iter k 190992344993 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1124
