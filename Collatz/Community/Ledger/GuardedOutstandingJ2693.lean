set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2693.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2693, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2693 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2693.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2693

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










/-- Cell 0 at j = 2693: u = 0 + 2693*2 = 5386, B = 3102418, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 3102418 = 1 ∧ iter 74 27921761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3102418 ↔ P 27921761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 40, value 9839. -/
theorem cell0_meet : iter 40 3102418 = iter 40 27921761 := by
  decide +kernel
/-- Cell 1 at j = 2693: u = 1 + 2693*4 = 10773, B = 6205330, arrivals 129/137. -/
theorem cell1_arrivals :
    iter 129 6205330 = 1 ∧ iter 137 55847969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6205330 ↔ P 55847969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 6205330 = iter 136 55847969 := by
  decide +kernel
/-- Cell 2 at j = 2693: u = 7 + 2693*8 = 21551, B = 12413458, arrivals 111/149. -/
theorem cell2_arrivals :
    iter 111 12413458 = 1 ∧ iter 149 111721121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12413458 ↔ P 111721121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12413458 = iter 148 111721121 := by
  decide +kernel
/-- Cell 3 at j = 2693: u = 11 + 2693*16 = 43099, B = 24825106, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 24825106 = 1 ∧ iter 112 223425953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24825106 ↔ P 223425953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 74729. -/
theorem cell3_meet : iter 48 24825106 = iter 48 223425953 := by
  decide +kernel
/-- Cell 4 at j = 2693: u = 19 + 2693*32 = 86195, B = 49648402, arrivals 75/151. -/
theorem cell4_arrivals :
    iter 75 49648402 = 1 ∧ iter 151 446835617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49648402 ↔ P 446835617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 49648402 = iter 150 446835617 := by
  decide +kernel
/-- Cell 5 at j = 2693: u = 3 + 2693*64 = 172355, B = 99276562, arrivals 141/141. -/
theorem cell5_arrivals :
    iter 141 99276562 = 1 ∧ iter 141 893489057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99276562 ↔ P 893489057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 56801. -/
theorem cell5_meet : iter 71 99276562 = iter 71 893489057 := by
  decide +kernel
/-- Cell 6 at j = 2693: u = 99 + 2693*128 = 344803, B = 198606610, arrivals 115/134. -/
theorem cell6_arrivals :
    iter 115 198606610 = 1 ∧ iter 134 1787459489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198606610 ↔ P 1787459489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198606610 ≠ iter k 1787459489 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2693: u = 35 + 2693*256 = 689443, B = 397119250, arrivals 135/200. -/
theorem cell7_arrivals :
    iter 135 397119250 = 1 ∧ iter 200 3574073249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397119250 ↔ P 3574073249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 397119250 ≠ iter k 3574073249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2693: u = 419 + 2693*512 = 1379235, B = 794439442, arrivals 82/174. -/
theorem cell8_arrivals :
    iter 82 794439442 = 1 ∧ iter 174 7149954977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794439442 ↔ P 7149954977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 794439442 = iter 173 7149954977 := by
  decide +kernel
/-- Cell 9 at j = 2693: u = 675 + 2693*1024 = 2758307, B = 1588784914, arrivals 118/221. -/
theorem cell9_arrivals :
    iter 118 1588784914 = 1 ∧ iter 221 14299064225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1588784914 ↔ P 14299064225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1588784914 ≠ iter k 14299064225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2693: u = 163 + 2693*2048 = 5515427, B = 3176886034, arrivals 146/222. -/
theorem cell10_arrivals :
    iter 146 3176886034 = 1 ∧ iter 222 28591974305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3176886034 ↔ P 28591974305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 221, value 2. -/
theorem cell10_meet : iter 221 3176886034 = iter 221 28591974305 := by
  decide +kernel
/-- Cell 11 at j = 2693: u = 1187 + 2693*4096 = 11031715, B = 6354267922, arrivals 177/269. -/
theorem cell11_arrivals :
    iter 177 6354267922 = 1 ∧ iter 269 57188411297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6354267922 ↔ P 57188411297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 268, value 2. -/
theorem cell11_meet : iter 268 6354267922 = iter 268 57188411297 := by
  decide +kernel
/-- Cell 12 at j = 2693: u = 7331 + 2693*8192 = 22068387, B = 12711390994, arrivals 262/200. -/
theorem cell12_arrivals :
    iter 262 12711390994 = 1 ∧ iter 200 114402518945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12711390994 ↔ P 114402518945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 261, value 2. -/
theorem cell12_meet : iter 261 12711390994 = iter 261 114402518945 := by
  decide +kernel
/-- Cell 13 at j = 2693: u = 3235 + 2693*16384 = 44125347, B = 25416199954, arrivals 149/141. -/
theorem cell13_arrivals :
    iter 149 25416199954 = 1 ∧ iter 141 228745799585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25416199954 ↔ P 228745799585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 148, value 2. -/
theorem cell13_meet : iter 148 25416199954 = iter 148 228745799585 := by
  decide +kernel
/-- Cell 14 at j = 2693: u = 11427 + 2693*32768 = 88255651, B = 50835255058, arrivals 150/153. -/
theorem cell14_arrivals :
    iter 150 50835255058 = 1 ∧ iter 153 457517295521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50835255058 ↔ P 457517295521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50835255058 ≠ iter k 457517295521 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2693: u = 27811 + 2693*131072 = 353004707, B = 203330711314, arrivals 182/152. -/
theorem cell16_arrivals :
    iter 182 203330711314 = 1 ∧ iter 152 1829976401825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203330711314 ↔ P 1829976401825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 181, value 2. -/
theorem cell16_meet : iter 181 203330711314 = iter 181 1829976401825 := by
  decide +kernel
/-- Cell 17 at j = 2693: u = 224419 + 2693*262144 = 706178211, B = 406758649618, arrivals 126/156. -/
theorem cell17_arrivals :
    iter 126 406758649618 = 1 ∧ iter 156 3660827846561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406758649618 ↔ P 3660827846561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 406758649618 = iter 155 3660827846561 := by
  decide +kernel
/-- Cell 18 at j = 2693: u = 93347 + 2693*524288 = 1412000931, B = 813312536338, arrivals 154/192. -/
theorem cell18_arrivals :
    iter 154 813312536338 = 1 ∧ iter 192 7319812827041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 813312536338 ↔ P 7319812827041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 813312536338 = iter 191 7319812827041 := by
  decide +kernel
/-- Cell 28 at j = 2693: u = 409824419 + 2693*452984832 = 1220297976995, B = 702891634749202, arrivals 235/281. -/
theorem cell28_arrivals :
    iter 235 702891634749202 = 1 ∧ iter 281 6326024712742817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702891634749202 ↔ P 6326024712742817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 702891634749202 = iter 280 6326024712742817 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2693: [6, 7, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 198606610 ≠ iter k 1787459489 ∧
    iter k 397119250 ≠ iter k 3574073249 ∧
    iter k 1588784914 ≠ iter k 14299064225 ∧
    iter k 50835255058 ≠ iter k 457517295521 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2693
