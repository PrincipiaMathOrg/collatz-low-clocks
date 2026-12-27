set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 818.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 818, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 818 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 818.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ818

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










/-- Cell 0 at j = 818: u = 0 + 818*2 = 1636, B = 942418, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 942418 = 1 ∧ iter 74 8481761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 942418 ↔ P 8481761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 38. -/
theorem cell0_meet : iter 59 942418 = iter 59 8481761 := by
  decide +kernel
/-- Cell 1 at j = 818: u = 1 + 818*4 = 3273, B = 1885330, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 1885330 = 1 ∧ iter 75 16967969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1885330 ↔ P 16967969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 10631. -/
theorem cell1_meet : iter 36 1885330 = iter 36 16967969 := by
  decide +kernel
/-- Cell 2 at j = 818: u = 7 + 818*8 = 6551, B = 3773458, arrivals 141/133. -/
theorem cell2_arrivals :
    iter 141 3773458 = 1 ∧ iter 133 33961121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3773458 ↔ P 33961121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 3773458 = iter 140 33961121 := by
  decide +kernel
/-- Cell 3 at j = 818: u = 11 + 818*16 = 13099, B = 7545106, arrivals 134/153. -/
theorem cell3_arrivals :
    iter 134 7545106 = 1 ∧ iter 153 67905953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7545106 ↔ P 67905953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7545106 ≠ iter k 67905953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 818: u = 19 + 818*32 = 26195, B = 15088402, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 15088402 = 1 ∧ iter 108 135795617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15088402 ↔ P 135795617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 229934. -/
theorem cell4_meet : iter 52 15088402 = iter 52 135795617 := by
  decide +kernel
/-- Cell 5 at j = 818: u = 3 + 818*64 = 52355, B = 30156562, arrivals 136/163. -/
theorem cell5_arrivals :
    iter 136 30156562 = 1 ∧ iter 163 271409057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30156562 ↔ P 271409057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30156562 ≠ iter k 271409057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 818: u = 99 + 818*128 = 104803, B = 60366610, arrivals 145/145. -/
theorem cell6_arrivals :
    iter 145 60366610 = 1 ∧ iter 145 543299489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60366610 ↔ P 543299489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 1020989. -/
theorem cell6_meet : iter 36 60366610 = iter 36 543299489 := by
  decide +kernel
/-- Cell 7 at j = 818: u = 35 + 818*256 = 209443, B = 120639250, arrivals 184/81. -/
theorem cell7_arrivals :
    iter 184 120639250 = 1 ∧ iter 81 1085753249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120639250 ↔ P 1085753249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 120639250 ≠ iter k 1085753249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 818: u = 419 + 818*512 = 419235, B = 241479442, arrivals 147/147. -/
theorem cell8_arrivals :
    iter 147 241479442 = 1 ∧ iter 147 2173314977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241479442 ↔ P 2173314977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 40795670. -/
theorem cell8_meet : iter 20 241479442 = iter 20 2173314977 := by
  decide +kernel
/-- Cell 9 at j = 818: u = 675 + 818*1024 = 838307, B = 482864914, arrivals 83/159. -/
theorem cell9_arrivals :
    iter 83 482864914 = 1 ∧ iter 159 4345784225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482864914 ↔ P 4345784225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 158, value 2. -/
theorem cell9_meet : iter 158 482864914 = iter 158 4345784225 := by
  decide +kernel
/-- Cell 10 at j = 818: u = 163 + 818*2048 = 1675427, B = 965046034, arrivals 195/114. -/
theorem cell10_arrivals :
    iter 195 965046034 = 1 ∧ iter 114 8685414305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965046034 ↔ P 8685414305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 965046034 ≠ iter k 8685414305 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 818: u = 1187 + 818*4096 = 3351715, B = 1930587922, arrivals 161/134. -/
theorem cell11_arrivals :
    iter 161 1930587922 = 1 ∧ iter 134 17375291297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1930587922 ↔ P 17375291297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1930587922 ≠ iter k 17375291297 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 818: u = 7331 + 818*8192 = 6708387, B = 3864030994, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 3864030994 = 1 ∧ iter 162 34776278945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3864030994 ↔ P 34776278945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 363482. -/
theorem cell12_meet : iter 53 3864030994 = iter 53 34776278945 := by
  decide +kernel
/-- Cell 13 at j = 818: u = 3235 + 818*16384 = 13405347, B = 7721479954, arrivals 171/87. -/
theorem cell13_arrivals :
    iter 171 7721479954 = 1 ∧ iter 87 69493319585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7721479954 ↔ P 69493319585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 7721479954 = iter 170 69493319585 := by
  decide +kernel
/-- Cell 14 at j = 818: u = 11427 + 818*32768 = 26815651, B = 15445815058, arrivals 191/202. -/
theorem cell14_arrivals :
    iter 191 15445815058 = 1 ∧ iter 202 139012335521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15445815058 ↔ P 139012335521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15445815058 ≠ iter k 139012335521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 818: u = 27811 + 818*131072 = 107244707, B = 61772951314, arrivals 166/90. -/
theorem cell16_arrivals :
    iter 166 61772951314 = 1 ∧ iter 90 555956561825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61772951314 ↔ P 555956561825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 61772951314 = iter 165 555956561825 := by
  decide +kernel
/-- Cell 17 at j = 818: u = 224419 + 818*262144 = 214658211, B = 123643129618, arrivals 156/232. -/
theorem cell17_arrivals :
    iter 156 123643129618 = 1 ∧ iter 232 1112788166561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123643129618 ↔ P 1112788166561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 231, value 2. -/
theorem cell17_meet : iter 231 123643129618 = iter 231 1112788166561 := by
  decide +kernel
/-- Cell 18 at j = 818: u = 93347 + 818*524288 = 428960931, B = 247081496338, arrivals 176/203. -/
theorem cell18_arrivals :
    iter 176 247081496338 = 1 ∧ iter 203 2223733467041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247081496338 ↔ P 2223733467041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 247081496338 ≠ iter k 2223733467041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 818: u = 409824419 + 818*452984832 = 370951416995, B = 213668016189202, arrivals 181/181. -/
theorem cell28_arrivals :
    iter 181 213668016189202 = 1 ∧ iter 181 1923012145702817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213668016189202 ↔ P 1923012145702817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 63523740368. -/
theorem cell28_meet : iter 45 213668016189202 = iter 45 1923012145702817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 818: [3, 5, 7, 10, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7545106 ≠ iter k 67905953 ∧
    iter k 30156562 ≠ iter k 271409057 ∧
    iter k 120639250 ≠ iter k 1085753249 ∧
    iter k 965046034 ≠ iter k 8685414305 ∧
    iter k 1930587922 ≠ iter k 17375291297 ∧
    iter k 15445815058 ≠ iter k 139012335521 ∧
    iter k 247081496338 ≠ iter k 2223733467041 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ818
