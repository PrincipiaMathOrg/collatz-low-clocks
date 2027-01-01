set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2507.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2507, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2507 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2507.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2507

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










/-- Cell 0 at j = 2507: u = 0 + 2507*2 = 5014, B = 2888146, arrivals 50/85. -/
theorem cell0_arrivals :
    iter 50 2888146 = 1 ∧ iter 85 25993313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2888146 ↔ P 25993313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2888146 ≠ iter k 25993313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2507: u = 1 + 2507*4 = 10029, B = 5776786, arrivals 75/140. -/
theorem cell1_arrivals :
    iter 75 5776786 = 1 ∧ iter 140 51991073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5776786 ↔ P 51991073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5776786 ≠ iter k 51991073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2507: u = 7 + 2507*8 = 20063, B = 11556370, arrivals 179/225. -/
theorem cell2_arrivals :
    iter 179 11556370 = 1 ∧ iter 225 104007329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11556370 ↔ P 104007329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 224, value 2. -/
theorem cell2_meet : iter 224 11556370 = iter 224 104007329 := by
  decide +kernel
/-- Cell 3 at j = 2507: u = 11 + 2507*16 = 40123, B = 23110930, arrivals 107/169. -/
theorem cell3_arrivals :
    iter 107 23110930 = 1 ∧ iter 169 207998369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23110930 ↔ P 207998369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 23110930 = iter 168 207998369 := by
  decide +kernel
/-- Cell 4 at j = 2507: u = 19 + 2507*32 = 80243, B = 46220050, arrivals 143/138. -/
theorem cell4_arrivals :
    iter 143 46220050 = 1 ∧ iter 138 415980449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46220050 ↔ P 415980449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46220050 ≠ iter k 415980449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2507: u = 3 + 2507*64 = 160451, B = 92419858, arrivals 90/109. -/
theorem cell5_arrivals :
    iter 90 92419858 = 1 ∧ iter 109 831778721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92419858 ↔ P 831778721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 92419858 ≠ iter k 831778721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2507: u = 99 + 2507*128 = 320995, B = 184893202, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 184893202 = 1 ∧ iter 110 1664038817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184893202 ↔ P 1664038817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 26355341. -/
theorem cell6_meet : iter 25 184893202 = iter 25 1664038817 := by
  decide +kernel
/-- Cell 7 at j = 2507: u = 35 + 2507*256 = 641827, B = 369692434, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 369692434 = 1 ∧ iter 173 3327231905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369692434 ↔ P 3327231905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 110, value 1343. -/
theorem cell7_meet : iter 110 369692434 = iter 110 3327231905 := by
  decide +kernel
/-- Cell 8 at j = 2507: u = 419 + 2507*512 = 1284003, B = 739585810, arrivals 174/212. -/
theorem cell8_arrivals :
    iter 174 739585810 = 1 ∧ iter 212 6656272289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739585810 ↔ P 6656272289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 211, value 2. -/
theorem cell8_meet : iter 211 739585810 = iter 211 6656272289 := by
  decide +kernel
/-- Cell 9 at j = 2507: u = 675 + 2507*1024 = 2567843, B = 1479077650, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1479077650 = 1 ∧ iter 175 13311698849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479077650 ↔ P 13311698849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 46379. -/
theorem cell9_meet : iter 53 1479077650 = iter 53 13311698849 := by
  decide +kernel
/-- Cell 10 at j = 2507: u = 163 + 2507*2048 = 5134499, B = 2957471506, arrivals 168/95. -/
theorem cell10_arrivals :
    iter 168 2957471506 = 1 ∧ iter 95 26617243553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2957471506 ↔ P 26617243553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2957471506 ≠ iter k 26617243553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2507: u = 1187 + 2507*4096 = 10269859, B = 5915438866, arrivals 115/161. -/
theorem cell11_arrivals :
    iter 115 5915438866 = 1 ∧ iter 161 53238949793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5915438866 ↔ P 53238949793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5915438866 = iter 160 53238949793 := by
  decide +kernel
/-- Cell 12 at j = 2507: u = 7331 + 2507*8192 = 20544675, B = 11833732882, arrivals 116/189. -/
theorem cell12_arrivals :
    iter 116 11833732882 = 1 ∧ iter 189 106503595937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11833732882 ↔ P 106503595937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11833732882 ≠ iter k 106503595937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2507: u = 3235 + 2507*16384 = 41077923, B = 23660883730, arrivals 147/179. -/
theorem cell13_arrivals :
    iter 147 23660883730 = 1 ∧ iter 179 212947953569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23660883730 ↔ P 212947953569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 23660883730 = iter 178 212947953569 := by
  decide +kernel
/-- Cell 14 at j = 2507: u = 11427 + 2507*32768 = 82160803, B = 47324622610, arrivals 153/218. -/
theorem cell14_arrivals :
    iter 153 47324622610 = 1 ∧ iter 218 425921603489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47324622610 ↔ P 425921603489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47324622610 ≠ iter k 425921603489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2507: u = 27811 + 2507*131072 = 328625315, B = 189288181522, arrivals 150/182. -/
theorem cell16_arrivals :
    iter 150 189288181522 = 1 ∧ iter 182 1703593633697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189288181522 ↔ P 1703593633697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 189288181522 = iter 181 1703593633697 := by
  decide +kernel
/-- Cell 17 at j = 2507: u = 224419 + 2507*262144 = 657419427, B = 378673590034, arrivals 121/183. -/
theorem cell17_arrivals :
    iter 121 378673590034 = 1 ∧ iter 183 3408062310305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378673590034 ↔ P 3408062310305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 378673590034 = iter 182 3408062310305 := by
  decide +kernel
/-- Cell 18 at j = 2507: u = 93347 + 2507*524288 = 1314483363, B = 757142417170, arrivals 168/168. -/
theorem cell18_arrivals :
    iter 168 757142417170 = 1 ∧ iter 168 6814281754529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757142417170 ↔ P 6814281754529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 475895. -/
theorem cell18_meet : iter 84 757142417170 = iter 84 6814281754529 := by
  decide +kernel
/-- Cell 28 at j = 2507: u = 409824419 + 2507*452984832 = 1136042798243, B = 654360651788050, arrivals 257/227. -/
theorem cell28_arrivals :
    iter 257 654360651788050 = 1 ∧ iter 227 5889245866092449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654360651788050 ↔ P 5889245866092449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 256, value 2. -/
theorem cell28_meet : iter 256 654360651788050 = iter 256 5889245866092449 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2507: [0, 1, 4, 5, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2888146 ≠ iter k 25993313 ∧
    iter k 5776786 ≠ iter k 51991073 ∧
    iter k 46220050 ≠ iter k 415980449 ∧
    iter k 92419858 ≠ iter k 831778721 ∧
    iter k 2957471506 ≠ iter k 26617243553 ∧
    iter k 11833732882 ≠ iter k 106503595937 ∧
    iter k 47324622610 ≠ iter k 425921603489 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2507
