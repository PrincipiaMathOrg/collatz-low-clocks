set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3193.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3193, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3193 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3193.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3193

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










/-- Cell 0 at j = 3193: u = 0 + 3193*2 = 6386, B = 3678418, arrivals 106/141. -/
theorem cell0_arrivals :
    iter 106 3678418 = 1 ∧ iter 141 33105761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3678418 ↔ P 33105761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3678418 ≠ iter k 33105761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3193: u = 1 + 3193*4 = 12773, B = 7357330, arrivals 69/134. -/
theorem cell1_arrivals :
    iter 69 7357330 = 1 ∧ iter 134 66215969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7357330 ↔ P 66215969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7357330 ≠ iter k 66215969 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3193: u = 7 + 3193*8 = 25551, B = 14717458, arrivals 108/81. -/
theorem cell2_arrivals :
    iter 108 14717458 = 1 ∧ iter 81 132457121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14717458 ↔ P 132457121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14717458 ≠ iter k 132457121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3193: u = 11 + 3193*16 = 51099, B = 29433106, arrivals 201/220. -/
theorem cell3_arrivals :
    iter 201 29433106 = 1 ∧ iter 220 264897953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29433106 ↔ P 264897953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29433106 ≠ iter k 264897953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3193: u = 19 + 3193*32 = 102195, B = 58864402, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58864402 = 1 ∧ iter 156 529779617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58864402 ↔ P 529779617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 106436. -/
theorem cell4_meet : iter 63 58864402 = iter 63 529779617 := by
  decide +kernel
/-- Cell 5 at j = 3193: u = 3 + 3193*64 = 204355, B = 117708562, arrivals 100/157. -/
theorem cell5_arrivals :
    iter 100 117708562 = 1 ∧ iter 157 1059377057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117708562 ↔ P 1059377057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117708562 ≠ iter k 1059377057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3193: u = 99 + 3193*128 = 408803, B = 235470610, arrivals 74/74. -/
theorem cell6_arrivals :
    iter 74 235470610 = 1 ∧ iter 74 2119235489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235470610 ↔ P 2119235489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 26520356. -/
theorem cell6_meet : iter 19 235470610 = iter 19 2119235489 := by
  decide +kernel
/-- Cell 7 at j = 3193: u = 35 + 3193*256 = 817443, B = 470847250, arrivals 205/205. -/
theorem cell7_arrivals :
    iter 205 470847250 = 1 ∧ iter 205 4237625249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470847250 ↔ P 4237625249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 70706837. -/
theorem cell7_meet : iter 17 470847250 = iter 17 4237625249 := by
  decide +kernel
/-- Cell 8 at j = 3193: u = 419 + 3193*512 = 1635235, B = 941895442, arrivals 122/149. -/
theorem cell8_arrivals :
    iter 122 941895442 = 1 ∧ iter 149 8477058977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941895442 ↔ P 8477058977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 941895442 ≠ iter k 8477058977 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3193: u = 675 + 3193*1024 = 3270307, B = 1883696914, arrivals 218/218. -/
theorem cell9_arrivals :
    iter 218 1883696914 = 1 ∧ iter 218 16953272225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1883696914 ↔ P 16953272225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 45, value 45362045. -/
theorem cell9_meet : iter 45 1883696914 = iter 45 16953272225 := by
  decide +kernel
/-- Cell 10 at j = 3193: u = 163 + 3193*2048 = 6539427, B = 3766710034, arrivals 154/151. -/
theorem cell10_arrivals :
    iter 154 3766710034 = 1 ∧ iter 151 33900390305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3766710034 ↔ P 33900390305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3766710034 ≠ iter k 33900390305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3193: u = 1187 + 3193*4096 = 13079715, B = 7533915922, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 7533915922 = 1 ∧ iter 106 67805243297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7533915922 ↔ P 67805243297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 119323487. -/
theorem cell11_meet : iter 25 7533915922 = iter 25 67805243297 := by
  decide +kernel
/-- Cell 12 at j = 3193: u = 7331 + 3193*8192 = 26164387, B = 15070686994, arrivals 91/205. -/
theorem cell12_arrivals :
    iter 91 15070686994 = 1 ∧ iter 205 135636182945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15070686994 ↔ P 135636182945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 15070686994 = iter 204 135636182945 := by
  decide +kernel
/-- Cell 13 at j = 3193: u = 3235 + 3193*16384 = 52317347, B = 30134791954, arrivals 127/206. -/
theorem cell13_arrivals :
    iter 127 30134791954 = 1 ∧ iter 206 271213127585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30134791954 ↔ P 271213127585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30134791954 ≠ iter k 271213127585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3193: u = 11427 + 3193*32768 = 104639651, B = 60272439058, arrivals 128/207. -/
theorem cell14_arrivals :
    iter 128 60272439058 = 1 ∧ iter 207 542451951521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60272439058 ↔ P 542451951521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60272439058 ≠ iter k 542451951521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3193: u = 27811 + 3193*131072 = 418540707, B = 241079447314, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 241079447314 = 1 ∧ iter 149 2169715025825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241079447314 ↔ P 2169715025825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 178980878. -/
theorem cell16_meet : iter 31 241079447314 = iter 31 2169715025825 := by
  decide +kernel
/-- Cell 17 at j = 3193: u = 224419 + 3193*262144 = 837250211, B = 482256121618, arrivals 158/188. -/
theorem cell17_arrivals :
    iter 158 482256121618 = 1 ∧ iter 188 4340305094561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482256121618 ↔ P 4340305094561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 482256121618 = iter 187 4340305094561 := by
  decide +kernel
/-- Cell 18 at j = 3193: u = 93347 + 3193*524288 = 1674144931, B = 964307480338, arrivals 162/216. -/
theorem cell18_arrivals :
    iter 162 964307480338 = 1 ∧ iter 216 8678767323041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964307480338 ↔ P 8678767323041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 964307480338 = iter 215 8678767323041 := by
  decide +kernel
/-- Cell 28 at j = 3193: u = 409824419 + 3193*452984832 = 1446790392995, B = 833351266365202, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 833351266365202 = 1 ∧ iter 164 7500161397286817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833351266365202 ↔ P 7500161397286817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 2943005492. -/
theorem cell28_meet : iter 72 833351266365202 = iter 72 7500161397286817 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3193: [0, 1, 2, 3, 5, 8, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3678418 ≠ iter k 33105761 ∧
    iter k 7357330 ≠ iter k 66215969 ∧
    iter k 14717458 ≠ iter k 132457121 ∧
    iter k 29433106 ≠ iter k 264897953 ∧
    iter k 117708562 ≠ iter k 1059377057 ∧
    iter k 941895442 ≠ iter k 8477058977 ∧
    iter k 3766710034 ≠ iter k 33900390305 ∧
    iter k 30134791954 ≠ iter k 271213127585 ∧
    iter k 60272439058 ≠ iter k 542451951521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3193
