set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3378.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3378, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3378 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3378.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3378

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










/-- Cell 0 at j = 3378: u = 0 + 3378*2 = 6756, B = 3891538, arrivals 133/160. -/
theorem cell0_arrivals :
    iter 133 3891538 = 1 ∧ iter 160 35023841 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3891538 ↔ P 35023841 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3891538 ≠ iter k 35023841 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3378: u = 1 + 3378*4 = 13513, B = 7783570, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7783570 = 1 ∧ iter 115 70052129 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7783570 ↔ P 70052129 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 292214. -/
theorem cell1_meet : iter 19 7783570 = iter 19 70052129 := by
  decide +kernel
/-- Cell 2 at j = 3378: u = 7 + 3378*8 = 27031, B = 15569938, arrivals 67/119. -/
theorem cell2_arrivals :
    iter 67 15569938 = 1 ∧ iter 119 140129441 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15569938 ↔ P 140129441 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 15569938 = iter 118 140129441 := by
  decide +kernel
/-- Cell 3 at j = 3378: u = 11 + 3378*16 = 54059, B = 31138066, arrivals 120/155. -/
theorem cell3_arrivals :
    iter 120 31138066 = 1 ∧ iter 155 280242593 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31138066 ↔ P 280242593 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31138066 ≠ iter k 280242593 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3378: u = 19 + 3378*32 = 108115, B = 62274322, arrivals 118/210. -/
theorem cell4_arrivals :
    iter 118 62274322 = 1 ∧ iter 210 560468897 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62274322 ↔ P 560468897 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 62274322 = iter 209 560468897 := by
  decide +kernel
/-- Cell 5 at j = 3378: u = 3 + 3378*64 = 216195, B = 124528402, arrivals 73/73. -/
theorem cell5_arrivals :
    iter 73 124528402 = 1 ∧ iter 73 1120755617 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124528402 ↔ P 1120755617 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 4992392. -/
theorem cell5_meet : iter 30 124528402 = iter 30 1120755617 := by
  decide +kernel
/-- Cell 6 at j = 3378: u = 99 + 3378*128 = 432483, B = 249110290, arrivals 166/166. -/
theorem cell6_arrivals :
    iter 166 249110290 = 1 ∧ iter 166 2241992609 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249110290 ↔ P 2241992609 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 8877269. -/
theorem cell6_meet : iter 27 249110290 = iter 27 2241992609 := by
  decide +kernel
/-- Cell 7 at j = 3378: u = 35 + 3378*256 = 864803, B = 498126610, arrivals 213/148. -/
theorem cell7_arrivals :
    iter 213 498126610 = 1 ∧ iter 148 4483139489 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498126610 ↔ P 4483139489 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 498126610 ≠ iter k 4483139489 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3378: u = 419 + 3378*512 = 1729955, B = 996454162, arrivals 168/168. -/
theorem cell8_arrivals :
    iter 168 996454162 = 1 ∧ iter 168 8968087457 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996454162 ↔ P 8968087457 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 168341510. -/
theorem cell8_meet : iter 20 996454162 = iter 20 8968087457 := by
  decide +kernel
/-- Cell 9 at j = 3378: u = 675 + 3378*1024 = 3459747, B = 1992814354, arrivals 142/215. -/
theorem cell9_arrivals :
    iter 142 1992814354 = 1 ∧ iter 215 17935329185 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1992814354 ↔ P 17935329185 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1992814354 ≠ iter k 17935329185 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3378: u = 163 + 3378*2048 = 6918307, B = 3984944914, arrivals 143/151. -/
theorem cell10_arrivals :
    iter 143 3984944914 = 1 ∧ iter 151 35864504225 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3984944914 ↔ P 35864504225 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3984944914 = iter 150 35864504225 := by
  decide +kernel
/-- Cell 11 at j = 3378: u = 1187 + 3378*4096 = 13837475, B = 7970385682, arrivals 217/160. -/
theorem cell11_arrivals :
    iter 217 7970385682 = 1 ∧ iter 160 71733471137 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7970385682 ↔ P 71733471137 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7970385682 ≠ iter k 71733471137 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3378: u = 7331 + 3378*8192 = 27679907, B = 15943626514, arrivals 145/218. -/
theorem cell12_arrivals :
    iter 145 15943626514 = 1 ∧ iter 218 143492638625 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15943626514 ↔ P 143492638625 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15943626514 ≠ iter k 143492638625 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3378: u = 3235 + 3378*16384 = 55348387, B = 31880670994, arrivals 238/238. -/
theorem cell13_arrivals :
    iter 238 31880670994 = 1 ∧ iter 238 286926038945 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31880670994 ↔ P 286926038945 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 65, value 1601246. -/
theorem cell13_meet : iter 65 31880670994 = iter 65 286926038945 := by
  decide +kernel
/-- Cell 14 at j = 3378: u = 11427 + 3378*32768 = 110701731, B = 63764197138, arrivals 147/239. -/
theorem cell14_arrivals :
    iter 147 63764197138 = 1 ∧ iter 239 573877774241 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63764197138 ↔ P 573877774241 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 63764197138 = iter 238 573877774241 := by
  decide +kernel
/-- Cell 16 at j = 3378: u = 27811 + 3378*131072 = 442789027, B = 255046479634, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 255046479634 = 1 ∧ iter 222 2295418316705 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255046479634 ↔ P 2295418316705 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 811550. -/
theorem cell16_meet : iter 88 255046479634 = iter 88 2295418316705 := by
  decide +kernel
/-- Cell 17 at j = 3378: u = 224419 + 3378*262144 = 885746851, B = 510190186258, arrivals 223/204. -/
theorem cell17_arrivals :
    iter 223 510190186258 = 1 ∧ iter 204 4591711676321 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510190186258 ↔ P 4591711676321 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 510190186258 ≠ iter k 4591711676321 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3378: u = 93347 + 3378*524288 = 1771138211, B = 1020175609618, arrivals 178/243. -/
theorem cell18_arrivals :
    iter 178 1020175609618 = 1 ∧ iter 243 9181580486561 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020175609618 ↔ P 9181580486561 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1020175609618 ≠ iter k 9181580486561 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3378: u = 409824419 + 3378*452984832 = 1530592586915, B = 881621330063122, arrivals 224/224. -/
theorem cell28_arrivals :
    iter 224 881621330063122 = 1 ∧ iter 224 7934591970568097 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 881621330063122 ↔ P 7934591970568097 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 331729182263. -/
theorem cell28_meet : iter 51 881621330063122 = iter 51 7934591970568097 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3378: [0, 3, 7, 9, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3891538 ≠ iter k 35023841 ∧
    iter k 31138066 ≠ iter k 280242593 ∧
    iter k 498126610 ≠ iter k 4483139489 ∧
    iter k 1992814354 ≠ iter k 17935329185 ∧
    iter k 7970385682 ≠ iter k 71733471137 ∧
    iter k 15943626514 ≠ iter k 143492638625 ∧
    iter k 510190186258 ≠ iter k 4591711676321 ∧
    iter k 1020175609618 ≠ iter k 9181580486561 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3378
