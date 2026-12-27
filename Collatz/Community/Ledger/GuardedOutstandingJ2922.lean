set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2922.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2922, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2922 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2922.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2922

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










/-- Cell 0 at j = 2922: u = 0 + 2922*2 = 5844, B = 3366226, arrivals 74/174. -/
theorem cell0_arrivals :
    iter 74 3366226 = 1 ∧ iter 174 30296033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3366226 ↔ P 30296033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3366226 = iter 173 30296033 := by
  decide +kernel
/-- Cell 1 at j = 2922: u = 1 + 2922*4 = 11689, B = 6732946, arrivals 99/175. -/
theorem cell1_arrivals :
    iter 99 6732946 = 1 ∧ iter 175 60596513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6732946 ↔ P 60596513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6732946 = iter 174 60596513 := by
  decide +kernel
/-- Cell 2 at j = 2922: u = 7 + 2922*8 = 23383, B = 13468690, arrivals 54/157. -/
theorem cell2_arrivals :
    iter 54 13468690 = 1 ∧ iter 157 121218209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13468690 ↔ P 121218209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13468690 ≠ iter k 121218209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2922: u = 11 + 2922*16 = 46763, B = 26935570, arrivals 109/158. -/
theorem cell3_arrivals :
    iter 109 26935570 = 1 ∧ iter 158 242420129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26935570 ↔ P 242420129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26935570 ≠ iter k 242420129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2922: u = 19 + 2922*32 = 93523, B = 53869330, arrivals 56/94. -/
theorem cell4_arrivals :
    iter 56 53869330 = 1 ∧ iter 94 484823969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53869330 ↔ P 484823969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 2. -/
theorem cell4_meet : iter 93 53869330 = iter 93 484823969 := by
  decide +kernel
/-- Cell 5 at j = 2922: u = 3 + 2922*64 = 187011, B = 107718418, arrivals 79/187. -/
theorem cell5_arrivals :
    iter 79 107718418 = 1 ∧ iter 187 969465761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107718418 ↔ P 969465761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 107718418 = iter 186 969465761 := by
  decide +kernel
/-- Cell 6 at j = 2922: u = 99 + 2922*128 = 374115, B = 215490322, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 215490322 = 1 ∧ iter 161 1939412897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215490322 ↔ P 1939412897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 6479318. -/
theorem cell6_meet : iter 32 215490322 = iter 32 1939412897 := by
  decide +kernel
/-- Cell 7 at j = 2922: u = 35 + 2922*256 = 748067, B = 430886674, arrivals 189/143. -/
theorem cell7_arrivals :
    iter 189 430886674 = 1 ∧ iter 143 3877980065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430886674 ↔ P 3877980065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 430886674 = iter 188 3877980065 := by
  decide +kernel
/-- Cell 8 at j = 2922: u = 419 + 2922*512 = 1496483, B = 861974290, arrivals 255/255. -/
theorem cell8_arrivals :
    iter 255 861974290 = 1 ∧ iter 255 7757768609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 861974290 ↔ P 7757768609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 218433611. -/
theorem cell8_meet : iter 21 861974290 = iter 21 7757768609 := by
  decide +kernel
/-- Cell 9 at j = 2922: u = 675 + 2922*1024 = 2992803, B = 1723854610, arrivals 83/83. -/
theorem cell9_arrivals :
    iter 83 1723854610 = 1 ∧ iter 83 15514691489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1723854610 ↔ P 15514691489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 452. -/
theorem cell9_meet : iter 71 1723854610 = iter 71 15514691489 := by
  decide +kernel
/-- Cell 10 at j = 2922: u = 163 + 2922*2048 = 5984419, B = 3447025426, arrivals 84/119. -/
theorem cell10_arrivals :
    iter 84 3447025426 = 1 ∧ iter 119 31023228833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3447025426 ↔ P 31023228833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3447025426 ≠ iter k 31023228833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2922: u = 1187 + 2922*4096 = 11969699, B = 6894546706, arrivals 388/174. -/
theorem cell11_arrivals :
    iter 388 6894546706 = 1 ∧ iter 174 62050920353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6894546706 ↔ P 62050920353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 387, value 2. -/
theorem cell11_meet : iter 387 6894546706 = iter 387 62050920353 := by
  decide +kernel
/-- Cell 12 at j = 2922: u = 7331 + 2922*8192 = 23944355, B = 13791948562, arrivals 175/167. -/
theorem cell12_arrivals :
    iter 175 13791948562 = 1 ∧ iter 167 124127537057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13791948562 ↔ P 124127537057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13791948562 = iter 174 124127537057 := by
  decide +kernel
/-- Cell 13 at j = 2922: u = 3235 + 2922*16384 = 47877283, B = 27577315090, arrivals 279/195. -/
theorem cell13_arrivals :
    iter 279 27577315090 = 1 ∧ iter 195 248195835809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27577315090 ↔ P 248195835809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 278, value 2. -/
theorem cell13_meet : iter 278 27577315090 = iter 278 248195835809 := by
  decide +kernel
/-- Cell 14 at j = 2922: u = 11427 + 2922*32768 = 95759523, B = 55157485330, arrivals 204/172. -/
theorem cell14_arrivals :
    iter 204 55157485330 = 1 ∧ iter 172 496417367969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55157485330 ↔ P 496417367969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 55157485330 = iter 203 496417367969 := by
  decide +kernel
/-- Cell 16 at j = 2922: u = 27811 + 2922*131072 = 383020195, B = 220619632402, arrivals 282/171. -/
theorem cell16_arrivals :
    iter 282 220619632402 = 1 ∧ iter 171 1985576691617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220619632402 ↔ P 1985576691617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 220619632402 ≠ iter k 1985576691617 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2922: u = 224419 + 2922*262144 = 766209187, B = 441336491794, arrivals 172/264. -/
theorem cell17_arrivals :
    iter 172 441336491794 = 1 ∧ iter 264 3972028426145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441336491794 ↔ P 3972028426145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 263, value 2. -/
theorem cell17_meet : iter 263 441336491794 = iter 263 3972028426145 := by
  decide +kernel
/-- Cell 18 at j = 2922: u = 93347 + 2922*524288 = 1532062883, B = 882468220690, arrivals 246/246. -/
theorem cell18_arrivals :
    iter 246 882468220690 = 1 ∧ iter 246 7942213986209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882468220690 ↔ P 7942213986209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 82, value 179710994. -/
theorem cell18_meet : iter 82 882468220690 = iter 82 7942213986209 := by
  decide +kernel
/-- Cell 28 at j = 2922: u = 409824419 + 2922*452984832 = 1324031503523, B = 762642146029330, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 762642146029330 = 1 ∧ iter 197 6863779314263969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 762642146029330 ↔ P 6863779314263969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 12596353535. -/
theorem cell28_meet : iter 46 762642146029330 = iter 46 6863779314263969 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2922: [2, 3, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13468690 ≠ iter k 121218209 ∧
    iter k 26935570 ≠ iter k 242420129 ∧
    iter k 3447025426 ≠ iter k 31023228833 ∧
    iter k 220619632402 ≠ iter k 1985576691617 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2922
