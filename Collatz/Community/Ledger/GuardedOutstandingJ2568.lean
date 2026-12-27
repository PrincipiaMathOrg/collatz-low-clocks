set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2568.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2568, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2568 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2568.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2568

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










/-- Cell 0 at j = 2568: u = 0 + 2568*2 = 5136, B = 2958418, arrivals 96/223. -/
theorem cell0_arrivals :
    iter 96 2958418 = 1 ∧ iter 223 26625761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2958418 ↔ P 26625761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2958418 ≠ iter k 26625761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2568: u = 1 + 2568*4 = 10273, B = 5917330, arrivals 186/94. -/
theorem cell1_arrivals :
    iter 186 5917330 = 1 ∧ iter 94 53255969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5917330 ↔ P 53255969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 5917330 = iter 185 53255969 := by
  decide +kernel
/-- Cell 2 at j = 2568: u = 7 + 2568*8 = 20551, B = 11837458, arrivals 187/187. -/
theorem cell2_arrivals :
    iter 187 11837458 = 1 ∧ iter 187 106537121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11837458 ↔ P 106537121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 47. -/
theorem cell2_meet : iter 121 11837458 = iter 121 106537121 := by
  decide +kernel
/-- Cell 3 at j = 2568: u = 11 + 2568*16 = 41099, B = 23673106, arrivals 188/99. -/
theorem cell3_arrivals :
    iter 188 23673106 = 1 ∧ iter 99 213057953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23673106 ↔ P 213057953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23673106 ≠ iter k 213057953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2568: u = 19 + 2568*32 = 82195, B = 47344402, arrivals 100/116. -/
theorem cell4_arrivals :
    iter 100 47344402 = 1 ∧ iter 116 426099617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47344402 ↔ P 426099617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 47344402 = iter 115 426099617 := by
  decide +kernel
/-- Cell 5 at j = 2568: u = 3 + 2568*64 = 164355, B = 94668562, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 94668562 = 1 ∧ iter 101 852017057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94668562 ↔ P 852017057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 94, value 128. -/
theorem cell5_meet : iter 94 94668562 = iter 94 852017057 := by
  decide +kernel
/-- Cell 6 at j = 2568: u = 99 + 2568*128 = 328803, B = 189390610, arrivals 137/102. -/
theorem cell6_arrivals :
    iter 137 189390610 = 1 ∧ iter 102 1704515489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189390610 ↔ P 1704515489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 189390610 ≠ iter k 1704515489 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2568: u = 35 + 2568*256 = 657443, B = 378687250, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 378687250 = 1 ∧ iter 119 3408185249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378687250 ↔ P 3408185249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37911485. -/
theorem cell7_meet : iter 16 378687250 = iter 16 3408185249 := by
  decide +kernel
/-- Cell 8 at j = 2568: u = 419 + 2568*512 = 1315235, B = 757575442, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 757575442 = 1 ∧ iter 193 6818178977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757575442 ↔ P 6818178977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 56882315. -/
theorem cell8_meet : iter 18 757575442 = iter 18 6818178977 := by
  decide +kernel
/-- Cell 9 at j = 2568: u = 675 + 2568*1024 = 2630307, B = 1515056914, arrivals 194/194. -/
theorem cell9_arrivals :
    iter 194 1515056914 = 1 ∧ iter 194 13635512225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1515056914 ↔ P 13635512225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 31994318. -/
theorem cell9_meet : iter 23 1515056914 = iter 23 13635512225 := by
  decide +kernel
/-- Cell 10 at j = 2568: u = 163 + 2568*2048 = 5259427, B = 3029430034, arrivals 195/176. -/
theorem cell10_arrivals :
    iter 195 3029430034 = 1 ∧ iter 176 27264870305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3029430034 ↔ P 27264870305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3029430034 ≠ iter k 27264870305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2568: u = 1187 + 2568*4096 = 10519715, B = 6059355922, arrivals 107/139. -/
theorem cell11_arrivals :
    iter 107 6059355922 = 1 ∧ iter 139 54534203297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6059355922 ↔ P 54534203297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 2. -/
theorem cell11_meet : iter 138 6059355922 = iter 138 54534203297 := by
  decide +kernel
/-- Cell 12 at j = 2568: u = 7331 + 2568*8192 = 21044387, B = 12121566994, arrivals 108/197. -/
theorem cell12_arrivals :
    iter 108 12121566994 = 1 ∧ iter 197 109094102945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12121566994 ↔ P 109094102945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12121566994 ≠ iter k 109094102945 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2568: u = 3235 + 2568*16384 = 42077347, B = 24236551954, arrivals 109/109. -/
theorem cell13_arrivals :
    iter 109 24236551954 = 1 ∧ iter 109 218128967585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24236551954 ↔ P 218128967585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 102, value 128. -/
theorem cell13_meet : iter 102 24236551954 = iter 102 218128967585 := by
  decide +kernel
/-- Cell 14 at j = 2568: u = 11427 + 2568*32768 = 84159651, B = 48475959058, arrivals 153/110. -/
theorem cell14_arrivals :
    iter 153 48475959058 = 1 ∧ iter 110 436283631521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48475959058 ↔ P 436283631521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48475959058 ≠ iter k 436283631521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2568: u = 27811 + 2568*131072 = 336620707, B = 193893527314, arrivals 144/144. -/
theorem cell16_arrivals :
    iter 144 193893527314 = 1 ∧ iter 144 1745041745825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193893527314 ↔ P 1745041745825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 41038118. -/
theorem cell16_meet : iter 55 193893527314 = iter 55 1745041745825 := by
  decide +kernel
/-- Cell 17 at j = 2568: u = 224419 + 2568*262144 = 673410211, B = 387884281618, arrivals 202/221. -/
theorem cell17_arrivals :
    iter 202 387884281618 = 1 ∧ iter 221 3490958534561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387884281618 ↔ P 3490958534561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 387884281618 ≠ iter k 3490958534561 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2568: u = 93347 + 2568*524288 = 1346464931, B = 775563800338, arrivals 165/203. -/
theorem cell18_arrivals :
    iter 165 775563800338 = 1 ∧ iter 203 6980074203041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775563800338 ↔ P 6980074203041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 775563800338 = iter 202 6980074203041 := by
  decide +kernel
/-- Cell 28 at j = 2568: u = 409824419 + 2568*452984832 = 1163674872995, B = 670276726845202, arrivals 189/208. -/
theorem cell28_arrivals :
    iter 189 670276726845202 = 1 ∧ iter 208 6032490541606817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670276726845202 ↔ P 6032490541606817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 670276726845202 ≠ iter k 6032490541606817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2568: [0, 3, 6, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2958418 ≠ iter k 26625761 ∧
    iter k 23673106 ≠ iter k 213057953 ∧
    iter k 189390610 ≠ iter k 1704515489 ∧
    iter k 3029430034 ≠ iter k 27264870305 ∧
    iter k 12121566994 ≠ iter k 109094102945 ∧
    iter k 48475959058 ≠ iter k 436283631521 ∧
    iter k 387884281618 ≠ iter k 3490958534561 ∧
    iter k 670276726845202 ≠ iter k 6032490541606817 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2568
