set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 419.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 419, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 419 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 419.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ419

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










/-- Cell 0 at j = 419: u = 0 + 419*2 = 838, B = 482770, arrivals 65/138. -/
theorem cell0_arrivals :
    iter 65 482770 = 1 ∧ iter 138 4344929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482770 ↔ P 4344929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 482770 ≠ iter k 4344929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 419: u = 1 + 419*4 = 1677, B = 966034, arrivals 82/74. -/
theorem cell1_arrivals :
    iter 82 966034 = 1 ∧ iter 74 8694305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966034 ↔ P 8694305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 966034 = iter 81 8694305 := by
  decide +kernel
/-- Cell 2 at j = 419: u = 7 + 419*8 = 3359, B = 1934866, arrivals 67/86. -/
theorem cell2_arrivals :
    iter 67 1934866 = 1 ∧ iter 86 17413793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1934866 ↔ P 17413793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1934866 ≠ iter k 17413793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 419: u = 11 + 419*16 = 6715, B = 3867922, arrivals 87/76. -/
theorem cell3_arrivals :
    iter 87 3867922 = 1 ∧ iter 76 34811297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3867922 ↔ P 34811297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3867922 ≠ iter k 34811297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 419: u = 19 + 419*32 = 13427, B = 7734034, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 7734034 = 1 ∧ iter 134 69606305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7734034 ↔ P 69606305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 61247. -/
theorem cell4_meet : iter 26 7734034 = iter 26 69606305 := by
  decide +kernel
/-- Cell 5 at j = 419: u = 3 + 419*64 = 26819, B = 15447826, arrivals 162/246. -/
theorem cell5_arrivals :
    iter 162 15447826 = 1 ∧ iter 246 139030433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15447826 ↔ P 139030433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 245, value 2. -/
theorem cell5_meet : iter 245 15447826 = iter 245 139030433 := by
  decide +kernel
/-- Cell 6 at j = 419: u = 99 + 419*128 = 53731, B = 30949138, arrivals 106/87. -/
theorem cell6_arrivals :
    iter 106 30949138 = 1 ∧ iter 87 278542241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30949138 ↔ P 278542241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 30949138 ≠ iter k 278542241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 419: u = 35 + 419*256 = 107299, B = 61804306, arrivals 164/88. -/
theorem cell7_arrivals :
    iter 164 61804306 = 1 ∧ iter 88 556238753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61804306 ↔ P 556238753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 61804306 = iter 163 556238753 := by
  decide +kernel
/-- Cell 8 at j = 419: u = 419 + 419*512 = 214947, B = 123809554, arrivals 127/146. -/
theorem cell8_arrivals :
    iter 127 123809554 = 1 ∧ iter 146 1114285985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123809554 ↔ P 1114285985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 123809554 ≠ iter k 1114285985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 419: u = 675 + 419*1024 = 429731, B = 247525138, arrivals 109/139. -/
theorem cell9_arrivals :
    iter 109 247525138 = 1 ∧ iter 139 2227726241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247525138 ↔ P 2227726241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 247525138 = iter 138 2227726241 := by
  decide +kernel
/-- Cell 10 at j = 419: u = 163 + 419*2048 = 858275, B = 494366482, arrivals 167/129. -/
theorem cell10_arrivals :
    iter 167 494366482 = 1 ∧ iter 129 4449298337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494366482 ↔ P 4449298337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 494366482 = iter 166 4449298337 := by
  decide +kernel
/-- Cell 11 at j = 419: u = 1187 + 419*4096 = 1717411, B = 989228818, arrivals 92/168. -/
theorem cell11_arrivals :
    iter 92 989228818 = 1 ∧ iter 168 8903059361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989228818 ↔ P 8903059361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 989228818 = iter 167 8903059361 := by
  decide +kernel
/-- Cell 12 at j = 419: u = 7331 + 419*8192 = 3439779, B = 1981312786, arrivals 196/131. -/
theorem cell12_arrivals :
    iter 196 1981312786 = 1 ∧ iter 131 17831815073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1981312786 ↔ P 17831815073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1981312786 ≠ iter k 17831815073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 419: u = 3235 + 419*16384 = 6868131, B = 3956043538, arrivals 170/159. -/
theorem cell13_arrivals :
    iter 170 3956043538 = 1 ∧ iter 159 35604391841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3956043538 ↔ P 35604391841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3956043538 ≠ iter k 35604391841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 419: u = 11427 + 419*32768 = 13741219, B = 7914942226, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 7914942226 = 1 ∧ iter 133 71234480033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7914942226 ↔ P 71234480033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 97, value 11954. -/
theorem cell14_meet : iter 97 7914942226 = iter 97 71234480033 := by
  decide +kernel
/-- Cell 16 at j = 419: u = 27811 + 419*131072 = 54946979, B = 31649459986, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 31649459986 = 1 ∧ iter 154 284845139873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31649459986 ↔ P 284845139873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 93988073. -/
theorem cell16_meet : iter 29 31649459986 = iter 29 284845139873 := by
  decide +kernel
/-- Cell 17 at j = 419: u = 224419 + 419*262144 = 110062755, B = 63396146962, arrivals 155/185. -/
theorem cell17_arrivals :
    iter 155 63396146962 = 1 ∧ iter 185 570565322657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63396146962 ↔ P 570565322657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 63396146962 = iter 184 570565322657 := by
  decide +kernel
/-- Cell 18 at j = 419: u = 93347 + 419*524288 = 219770019, B = 126587531026, arrivals 156/221. -/
theorem cell18_arrivals :
    iter 156 126587531026 = 1 ∧ iter 221 1139287779233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126587531026 ↔ P 1139287779233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 126587531026 ≠ iter k 1139287779233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 419: u = 409824419 + 419*452984832 = 190210469027, B = 109561230159634, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 109561230159634 = 1 ∧ iter 169 986051071436705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109561230159634 ↔ P 986051071436705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 543490931. -/
theorem cell28_meet : iter 62 109561230159634 = iter 62 986051071436705 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 419: [0, 2, 3, 6, 8, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 482770 ≠ iter k 4344929 ∧
    iter k 1934866 ≠ iter k 17413793 ∧
    iter k 3867922 ≠ iter k 34811297 ∧
    iter k 30949138 ≠ iter k 278542241 ∧
    iter k 123809554 ≠ iter k 1114285985 ∧
    iter k 1981312786 ≠ iter k 17831815073 ∧
    iter k 3956043538 ≠ iter k 35604391841 ∧
    iter k 126587531026 ≠ iter k 1139287779233 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ419
