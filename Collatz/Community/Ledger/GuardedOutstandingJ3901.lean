set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3901.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3901, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3901 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3901.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3901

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










/-- Cell 0 at j = 3901: u = 0 + 3901*2 = 7802, B = 4494034, arrivals 54/149. -/
theorem cell0_arrivals :
    iter 54 4494034 = 1 ∧ iter 149 40446305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4494034 ↔ P 40446305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4494034 ≠ iter k 40446305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3901: u = 1 + 3901*4 = 15605, B = 8988562, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 8988562 = 1 ∧ iter 77 80897057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8988562 ↔ P 80897057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 30440. -/
theorem cell1_meet : iter 51 8988562 = iter 51 80897057 := by
  decide +kernel
/-- Cell 2 at j = 3901: u = 7 + 3901*8 = 31215, B = 17979922, arrivals 140/251. -/
theorem cell2_arrivals :
    iter 140 17979922 = 1 ∧ iter 251 161819297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17979922 ↔ P 161819297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17979922 ≠ iter k 161819297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3901: u = 11 + 3901*16 = 62427, B = 35958034, arrivals 111/252. -/
theorem cell3_arrivals :
    iter 111 35958034 = 1 ∧ iter 252 323622305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35958034 ↔ P 323622305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35958034 ≠ iter k 323622305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3901: u = 19 + 3901*32 = 124851, B = 71914258, arrivals 112/164. -/
theorem cell4_arrivals :
    iter 112 71914258 = 1 ∧ iter 164 647228321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71914258 ↔ P 647228321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 71914258 = iter 163 647228321 := by
  decide +kernel
/-- Cell 5 at j = 3901: u = 3 + 3901*64 = 249667, B = 143808274, arrivals 154/165. -/
theorem cell5_arrivals :
    iter 154 143808274 = 1 ∧ iter 165 1294274465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143808274 ↔ P 1294274465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 143808274 ≠ iter k 1294274465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3901: u = 99 + 3901*128 = 499427, B = 287670034, arrivals 155/166. -/
theorem cell6_arrivals :
    iter 155 287670034 = 1 ∧ iter 166 2589030305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287670034 ↔ P 2589030305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 287670034 ≠ iter k 2589030305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3901: u = 35 + 3901*256 = 998691, B = 575246098, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 575246098 = 1 ∧ iter 164 5177214881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575246098 ↔ P 5177214881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 18221699. -/
theorem cell7_meet : iter 24 575246098 = iter 24 5177214881 := by
  decide +kernel
/-- Cell 8 at j = 3901: u = 419 + 3901*512 = 1997731, B = 1150693138, arrivals 146/108. -/
theorem cell8_arrivals :
    iter 146 1150693138 = 1 ∧ iter 108 10356238241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150693138 ↔ P 10356238241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1150693138 = iter 145 10356238241 := by
  decide +kernel
/-- Cell 9 at j = 3901: u = 675 + 3901*1024 = 3995299, B = 2301292306, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 2301292306 = 1 ∧ iter 117 20711630753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2301292306 ↔ P 20711630753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 49, value 384851. -/
theorem cell9_meet : iter 49 2301292306 = iter 49 20711630753 := by
  decide +kernel
/-- Cell 10 at j = 3901: u = 163 + 3901*2048 = 7989411, B = 4601900818, arrivals 129/167. -/
theorem cell10_arrivals :
    iter 129 4601900818 = 1 ∧ iter 167 41417107361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4601900818 ↔ P 41417107361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4601900818 = iter 166 41417107361 := by
  decide +kernel
/-- Cell 11 at j = 3901: u = 1187 + 3901*4096 = 15979683, B = 9204297490, arrivals 149/160. -/
theorem cell11_arrivals :
    iter 149 9204297490 = 1 ∧ iter 160 82838677409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9204297490 ↔ P 82838677409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9204297490 ≠ iter k 82838677409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3901: u = 7331 + 3901*8192 = 31964323, B = 18411450130, arrivals 150/188. -/
theorem cell12_arrivals :
    iter 150 18411450130 = 1 ∧ iter 188 165703051169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18411450130 ↔ P 165703051169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 18411450130 = iter 187 165703051169 := by
  decide +kernel
/-- Cell 13 at j = 3901: u = 3235 + 3901*16384 = 63917219, B = 36816318226, arrivals 159/132. -/
theorem cell13_arrivals :
    iter 159 36816318226 = 1 ∧ iter 132 331346864033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36816318226 ↔ P 331346864033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36816318226 ≠ iter k 331346864033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3901: u = 11427 + 3901*32768 = 127839395, B = 73635491602, arrivals 290/290. -/
theorem cell14_arrivals :
    iter 290 73635491602 = 1 ∧ iter 290 662719424417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73635491602 ↔ P 662719424417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 934055003. -/
theorem cell14_meet : iter 38 73635491602 = iter 38 662719424417 := by
  decide +kernel
/-- Cell 16 at j = 3901: u = 27811 + 3901*131072 = 511339683, B = 294531657490, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 294531657490 = 1 ∧ iter 176 2650784917409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294531657490 ↔ P 2650784917409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 140261546. -/
theorem cell16_meet : iter 57 294531657490 = iter 57 2650784917409 := by
  decide +kernel
/-- Cell 17 at j = 3901: u = 224419 + 3901*262144 = 1022848163, B = 589160541970, arrivals 155/201. -/
theorem cell17_arrivals :
    iter 155 589160541970 = 1 ∧ iter 201 5302444877729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589160541970 ↔ P 5302444877729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 589160541970 = iter 200 5302444877729 := by
  decide +kernel
/-- Cell 18 at j = 3901: u = 93347 + 3901*524288 = 2045340835, B = 1178116321042, arrivals 178/194. -/
theorem cell18_arrivals :
    iter 178 1178116321042 = 1 ∧ iter 194 10603046889377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178116321042 ↔ P 10603046889377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 193, value 2. -/
theorem cell18_meet : iter 193 1178116321042 = iter 193 10603046889377 := by
  decide +kernel
/-- Cell 28 at j = 3901: u = 409824419 + 3901*452984832 = 1767503654051, B = 1018082104733458, arrivals 272/272. -/
theorem cell28_arrivals :
    iter 272 1018082104733458 = 1 ∧ iter 272 9162738942601121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1018082104733458 ↔ P 9162738942601121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 224711759. -/
theorem cell28_meet : iter 76 1018082104733458 = iter 76 9162738942601121 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3901: [0, 2, 3, 5, 6, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4494034 ≠ iter k 40446305 ∧
    iter k 17979922 ≠ iter k 161819297 ∧
    iter k 35958034 ≠ iter k 323622305 ∧
    iter k 143808274 ≠ iter k 1294274465 ∧
    iter k 287670034 ≠ iter k 2589030305 ∧
    iter k 9204297490 ≠ iter k 82838677409 ∧
    iter k 36816318226 ≠ iter k 331346864033 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3901
