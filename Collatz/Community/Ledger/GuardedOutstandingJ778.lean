set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 778.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 778, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 778 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 778.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ778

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










/-- Cell 0 at j = 778: u = 0 + 778*2 = 1556, B = 896338, arrivals 93/123. -/
theorem cell0_arrivals :
    iter 93 896338 = 1 ∧ iter 123 8067041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 896338 ↔ P 8067041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 896338 = iter 122 8067041 := by
  decide +kernel
/-- Cell 1 at j = 778: u = 1 + 778*4 = 3113, B = 1793170, arrivals 105/94. -/
theorem cell1_arrivals :
    iter 105 1793170 = 1 ∧ iter 94 16138529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1793170 ↔ P 16138529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1793170 ≠ iter k 16138529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 778: u = 7 + 778*8 = 6231, B = 3589138, arrivals 152/209. -/
theorem cell2_arrivals :
    iter 152 3589138 = 1 ∧ iter 209 32302241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3589138 ↔ P 32302241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3589138 ≠ iter k 32302241 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 778: u = 11 + 778*16 = 12459, B = 7176466, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 7176466 = 1 ∧ iter 153 64588193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7176466 ↔ P 64588193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 56, value 2279. -/
theorem cell3_meet : iter 56 7176466 = iter 56 64588193 := by
  decide +kernel
/-- Cell 4 at j = 778: u = 19 + 778*32 = 24915, B = 14351122, arrivals 51/173. -/
theorem cell4_arrivals :
    iter 51 14351122 = 1 ∧ iter 173 129160097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14351122 ↔ P 129160097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 14351122 = iter 172 129160097 := by
  decide +kernel
/-- Cell 5 at j = 778: u = 3 + 778*64 = 49795, B = 28682002, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 28682002 = 1 ∧ iter 155 258138017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28682002 ↔ P 258138017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 242552. -/
theorem cell5_meet : iter 37 28682002 = iter 37 258138017 := by
  decide +kernel
/-- Cell 6 at j = 778: u = 99 + 778*128 = 99683, B = 57417490, arrivals 137/129. -/
theorem cell6_arrivals :
    iter 137 57417490 = 1 ∧ iter 129 516757409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57417490 ↔ P 516757409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 57417490 = iter 136 516757409 := by
  decide +kernel
/-- Cell 7 at j = 778: u = 35 + 778*256 = 199203, B = 114741010, arrivals 100/176. -/
theorem cell7_arrivals :
    iter 100 114741010 = 1 ∧ iter 176 1032669089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114741010 ↔ P 1032669089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 175, value 2. -/
theorem cell7_meet : iter 175 114741010 = iter 175 1032669089 := by
  decide +kernel
/-- Cell 8 at j = 778: u = 419 + 778*512 = 398755, B = 229682962, arrivals 139/177. -/
theorem cell8_arrivals :
    iter 139 229682962 = 1 ∧ iter 177 2067146657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229682962 ↔ P 2067146657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 229682962 = iter 176 2067146657 := by
  decide +kernel
/-- Cell 9 at j = 778: u = 675 + 778*1024 = 797347, B = 459271954, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 459271954 = 1 ∧ iter 178 4133447585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459271954 ↔ P 4133447585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 819254. -/
theorem cell9_meet : iter 44 459271954 = iter 44 4133447585 := by
  decide +kernel
/-- Cell 10 at j = 778: u = 163 + 778*2048 = 1593507, B = 917860114, arrivals 141/217. -/
theorem cell10_arrivals :
    iter 141 917860114 = 1 ∧ iter 217 8260741025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917860114 ↔ P 8260741025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 917860114 = iter 216 8260741025 := by
  decide +kernel
/-- Cell 11 at j = 778: u = 1187 + 778*4096 = 3187875, B = 1836216082, arrivals 142/134. -/
theorem cell11_arrivals :
    iter 142 1836216082 = 1 ∧ iter 134 16525944737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1836216082 ↔ P 16525944737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 1836216082 = iter 141 16525944737 := by
  decide +kernel
/-- Cell 12 at j = 778: u = 7331 + 778*8192 = 6380707, B = 3675287314, arrivals 162/173. -/
theorem cell12_arrivals :
    iter 162 3675287314 = 1 ∧ iter 173 33077585825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3675287314 ↔ P 33077585825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3675287314 ≠ iter k 33077585825 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 778: u = 3235 + 778*16384 = 12749987, B = 7343992594, arrivals 79/109. -/
theorem cell13_arrivals :
    iter 79 7343992594 = 1 ∧ iter 109 66095933345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7343992594 ↔ P 66095933345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 108, value 2. -/
theorem cell13_meet : iter 108 7343992594 = iter 108 66095933345 := by
  decide +kernel
/-- Cell 14 at j = 778: u = 11427 + 778*32768 = 25504931, B = 14690840338, arrivals 110/248. -/
theorem cell14_arrivals :
    iter 110 14690840338 = 1 ∧ iter 248 132217563041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14690840338 ↔ P 132217563041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 247, value 2. -/
theorem cell14_meet : iter 247 14690840338 = iter 247 132217563041 := by
  decide +kernel
/-- Cell 16 at j = 778: u = 27811 + 778*131072 = 102001827, B = 58753052434, arrivals 166/166. -/
theorem cell16_arrivals :
    iter 166 58753052434 = 1 ∧ iter 166 528777471905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58753052434 ↔ P 528777471905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 18401816. -/
theorem cell16_meet : iter 37 58753052434 = iter 37 528777471905 := by
  decide +kernel
/-- Cell 17 at j = 778: u = 224419 + 778*262144 = 204172451, B = 117603331858, arrivals 186/148. -/
theorem cell17_arrivals :
    iter 186 117603331858 = 1 ∧ iter 148 1058429986721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117603331858 ↔ P 1058429986721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 117603331858 = iter 185 1058429986721 := by
  decide +kernel
/-- Cell 18 at j = 778: u = 93347 + 778*524288 = 407989411, B = 235001900818, arrivals 187/225. -/
theorem cell18_arrivals :
    iter 187 235001900818 = 1 ∧ iter 225 2115017107361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235001900818 ↔ P 2115017107361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 235001900818 = iter 224 2115017107361 := by
  decide +kernel
/-- Cell 28 at j = 778: u = 409824419 + 778*452984832 = 352832023715, B = 203231245659922, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 203231245659922 = 1 ∧ iter 184 1829081210939297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203231245659922 ↔ P 1829081210939297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 8496685802. -/
theorem cell28_meet : iter 51 203231245659922 = iter 51 1829081210939297 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 778: [1, 2, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1793170 ≠ iter k 16138529 ∧
    iter k 3589138 ≠ iter k 32302241 ∧
    iter k 3675287314 ≠ iter k 33077585825 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ778
