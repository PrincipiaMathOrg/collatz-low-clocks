set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2254.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2254, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2254 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2254.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2254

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










/-- Cell 0 at j = 2254: u = 0 + 2254*2 = 4508, B = 2596690, arrivals 134/77. -/
theorem cell0_arrivals :
    iter 134 2596690 = 1 ∧ iter 77 23370209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2596690 ↔ P 23370209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2596690 ≠ iter k 23370209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2254: u = 1 + 2254*4 = 9017, B = 5193874, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 5193874 = 1 ∧ iter 70 46744865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5193874 ↔ P 46744865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 3089. -/
theorem cell1_meet : iter 44 5193874 = iter 44 46744865 := by
  decide +kernel
/-- Cell 2 at j = 2254: u = 7 + 2254*8 = 18039, B = 10390546, arrivals 106/106. -/
theorem cell2_arrivals :
    iter 106 10390546 = 1 ∧ iter 106 93514913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10390546 ↔ P 93514913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 11. -/
theorem cell2_meet : iter 96 10390546 = iter 96 93514913 := by
  decide +kernel
/-- Cell 3 at j = 2254: u = 11 + 2254*16 = 36075, B = 20779282, arrivals 88/210. -/
theorem cell3_arrivals :
    iter 88 20779282 = 1 ∧ iter 210 187013537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20779282 ↔ P 187013537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 209, value 2. -/
theorem cell3_meet : iter 209 20779282 = iter 209 187013537 := by
  decide +kernel
/-- Cell 4 at j = 2254: u = 19 + 2254*32 = 72147, B = 41556754, arrivals 73/146. -/
theorem cell4_arrivals :
    iter 73 41556754 = 1 ∧ iter 146 374010785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41556754 ↔ P 374010785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 41556754 ≠ iter k 374010785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2254: u = 3 + 2254*64 = 144259, B = 83093266, arrivals 139/177. -/
theorem cell5_arrivals :
    iter 139 83093266 = 1 ∧ iter 177 747839393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83093266 ↔ P 747839393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 83093266 = iter 176 747839393 := by
  decide +kernel
/-- Cell 6 at j = 2254: u = 99 + 2254*128 = 288611, B = 166240018, arrivals 72/213. -/
theorem cell6_arrivals :
    iter 72 166240018 = 1 ∧ iter 213 1496160161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166240018 ↔ P 1496160161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 166240018 ≠ iter k 1496160161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2254: u = 35 + 2254*256 = 577059, B = 332386066, arrivals 279/84. -/
theorem cell7_arrivals :
    iter 279 332386066 = 1 ∧ iter 84 2991474593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332386066 ↔ P 2991474593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 332386066 ≠ iter k 2991474593 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2254: u = 419 + 2254*512 = 1154467, B = 664973074, arrivals 85/85. -/
theorem cell8_arrivals :
    iter 85 664973074 = 1 ∧ iter 85 5984757665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 664973074 ↔ P 5984757665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 74893943. -/
theorem cell8_meet : iter 19 664973074 = iter 19 5984757665 := by
  decide +kernel
/-- Cell 9 at j = 2254: u = 675 + 2254*1024 = 2308771, B = 1329852178, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 1329852178 = 1 ∧ iter 143 11968669601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1329852178 ↔ P 11968669601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 949952. -/
theorem cell9_meet : iter 58 1329852178 = iter 58 11968669601 := by
  decide +kernel
/-- Cell 10 at j = 2254: u = 163 + 2254*2048 = 4616355, B = 2659020562, arrivals 60/198. -/
theorem cell10_arrivals :
    iter 60 2659020562 = 1 ∧ iter 198 23931185057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2659020562 ↔ P 23931185057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2659020562 = iter 197 23931185057 := by
  decide +kernel
/-- Cell 11 at j = 2254: u = 1187 + 2254*4096 = 9233571, B = 5318536978, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5318536978 = 1 ∧ iter 126 47866832801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5318536978 ↔ P 47866832801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 5922839. -/
theorem cell11_meet : iter 32 5318536978 = iter 32 47866832801 := by
  decide +kernel
/-- Cell 12 at j = 2254: u = 7331 + 2254*8192 = 18472099, B = 10639929106, arrivals 116/116. -/
theorem cell12_arrivals :
    iter 116 10639929106 = 1 ∧ iter 116 95759361953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10639929106 ↔ P 95759361953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 11. -/
theorem cell12_meet : iter 106 10639929106 = iter 106 95759361953 := by
  decide +kernel
/-- Cell 13 at j = 2254: u = 3235 + 2254*16384 = 36932771, B = 21273276178, arrivals 147/258. -/
theorem cell13_arrivals :
    iter 147 21273276178 = 1 ∧ iter 258 191459485601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21273276178 ↔ P 191459485601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21273276178 ≠ iter k 191459485601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2254: u = 11427 + 2254*32768 = 73870499, B = 42549407506, arrivals 91/118. -/
theorem cell14_arrivals :
    iter 91 42549407506 = 1 ∧ iter 118 382944667553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42549407506 ↔ P 382944667553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42549407506 ≠ iter k 382944667553 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2254: u = 27811 + 2254*131072 = 295464099, B = 170187321106, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 170187321106 = 1 ∧ iter 188 1531685889953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170187321106 ↔ P 1531685889953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 86, value 19495100. -/
theorem cell16_meet : iter 86 170187321106 = iter 86 1531685889953 := by
  decide +kernel
/-- Cell 17 at j = 2254: u = 224419 + 2254*262144 = 591096995, B = 340471869202, arrivals 132/224. -/
theorem cell17_arrivals :
    iter 132 340471869202 = 1 ∧ iter 224 3064246822817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340471869202 ↔ P 3064246822817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 223, value 2. -/
theorem cell17_meet : iter 223 340471869202 = iter 223 3064246822817 := by
  decide +kernel
/-- Cell 18 at j = 2254: u = 93347 + 2254*524288 = 1181838499, B = 680738975506, arrivals 125/252. -/
theorem cell18_arrivals :
    iter 125 680738975506 = 1 ∧ iter 252 6126650779553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680738975506 ↔ P 6126650779553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 680738975506 ≠ iter k 6126650779553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2254: u = 409824419 + 2254*452984832 = 1021437635747, B = 588348078190354, arrivals 249/195. -/
theorem cell28_arrivals :
    iter 249 588348078190354 = 1 ∧ iter 195 5295132703713185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588348078190354 ↔ P 5295132703713185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 588348078190354 = iter 248 5295132703713185 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2254: [0, 4, 6, 7, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2596690 ≠ iter k 23370209 ∧
    iter k 41556754 ≠ iter k 374010785 ∧
    iter k 166240018 ≠ iter k 1496160161 ∧
    iter k 332386066 ≠ iter k 2991474593 ∧
    iter k 21273276178 ≠ iter k 191459485601 ∧
    iter k 42549407506 ≠ iter k 382944667553 ∧
    iter k 680738975506 ≠ iter k 6126650779553 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2254
