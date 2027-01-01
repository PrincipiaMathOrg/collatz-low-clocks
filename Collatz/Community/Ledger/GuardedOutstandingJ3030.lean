set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3030.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3030, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3030 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3030.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3030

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










/-- Cell 0 at j = 3030: u = 0 + 3030*2 = 6060, B = 3490642, arrivals 106/71. -/
theorem cell0_arrivals :
    iter 106 3490642 = 1 ∧ iter 71 31415777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3490642 ↔ P 31415777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3490642 ≠ iter k 31415777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3030: u = 1 + 3030*4 = 12121, B = 6981778, arrivals 145/126. -/
theorem cell1_arrivals :
    iter 145 6981778 = 1 ∧ iter 126 62836001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6981778 ↔ P 62836001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6981778 ≠ iter k 62836001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3030: u = 7 + 3030*8 = 24247, B = 13966354, arrivals 62/192. -/
theorem cell2_arrivals :
    iter 62 13966354 = 1 ∧ iter 192 125697185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13966354 ↔ P 125697185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 191, value 2. -/
theorem cell2_meet : iter 191 13966354 = iter 191 125697185 := by
  decide +kernel
/-- Cell 3 at j = 3030: u = 11 + 3030*16 = 48491, B = 27930898, arrivals 90/136. -/
theorem cell3_arrivals :
    iter 90 27930898 = 1 ∧ iter 136 251378081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27930898 ↔ P 251378081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 27930898 = iter 135 251378081 := by
  decide +kernel
/-- Cell 4 at j = 3030: u = 19 + 3030*32 = 96979, B = 55859986, arrivals 75/129. -/
theorem cell4_arrivals :
    iter 75 55859986 = 1 ∧ iter 129 502739873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55859986 ↔ P 502739873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 55859986 = iter 128 502739873 := by
  decide +kernel
/-- Cell 5 at j = 3030: u = 3 + 3030*64 = 193923, B = 111699730, arrivals 111/76. -/
theorem cell5_arrivals :
    iter 111 111699730 = 1 ∧ iter 76 1005297569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111699730 ↔ P 1005297569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111699730 ≠ iter k 1005297569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3030: u = 99 + 3030*128 = 387939, B = 223452946, arrivals 139/142. -/
theorem cell6_arrivals :
    iter 139 223452946 = 1 ∧ iter 142 2011076513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223452946 ↔ P 2011076513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 223452946 ≠ iter k 2011076513 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3030: u = 35 + 3030*256 = 775715, B = 446811922, arrivals 140/132. -/
theorem cell7_arrivals :
    iter 140 446811922 = 1 ∧ iter 132 4021307297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446811922 ↔ P 4021307297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 446811922 = iter 139 4021307297 := by
  decide +kernel
/-- Cell 8 at j = 3030: u = 419 + 3030*512 = 1551779, B = 893824786, arrivals 190/95. -/
theorem cell8_arrivals :
    iter 190 893824786 = 1 ∧ iter 95 8044423073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 893824786 ↔ P 8044423073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 893824786 ≠ iter k 8044423073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3030: u = 675 + 3030*1024 = 3103395, B = 1787555602, arrivals 218/134. -/
theorem cell9_arrivals :
    iter 218 1787555602 = 1 ∧ iter 134 16088000417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1787555602 ↔ P 16088000417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1787555602 = iter 217 16088000417 := by
  decide +kernel
/-- Cell 10 at j = 3030: u = 163 + 3030*2048 = 6205603, B = 3574427410, arrivals 127/173. -/
theorem cell10_arrivals :
    iter 127 3574427410 = 1 ∧ iter 173 32169846689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3574427410 ↔ P 32169846689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3574427410 = iter 172 32169846689 := by
  decide +kernel
/-- Cell 11 at j = 3030: u = 1187 + 3030*4096 = 12412067, B = 7149350674, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 7149350674 = 1 ∧ iter 174 64344156065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7149350674 ↔ P 64344156065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 17913764. -/
theorem cell11_meet : iter 34 7149350674 = iter 34 64344156065 := by
  decide +kernel
/-- Cell 12 at j = 3030: u = 7331 + 3030*8192 = 24829091, B = 14301556498, arrivals 137/118. -/
theorem cell12_arrivals :
    iter 137 14301556498 = 1 ∧ iter 118 128714008481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14301556498 ↔ P 128714008481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14301556498 ≠ iter k 128714008481 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3030: u = 3235 + 3030*16384 = 49646755, B = 28596530962, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 28596530962 = 1 ∧ iter 146 257368778657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28596530962 ↔ P 257368778657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 71, value 201980. -/
theorem cell13_meet : iter 71 28596530962 = iter 71 257368778657 := by
  decide +kernel
/-- Cell 14 at j = 3030: u = 11427 + 3030*32768 = 99298467, B = 57195917074, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 57195917074 = 1 ∧ iter 177 514763253665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57195917074 ↔ P 514763253665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 8618204. -/
theorem cell14_meet : iter 65 57195917074 = iter 65 514763253665 := by
  decide +kernel
/-- Cell 16 at j = 3030: u = 27811 + 3030*131072 = 397175971, B = 228773359378, arrivals 187/201. -/
theorem cell16_arrivals :
    iter 187 228773359378 = 1 ∧ iter 201 2058960234401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228773359378 ↔ P 2058960234401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 228773359378 = iter 200 2058960234401 := by
  decide +kernel
/-- Cell 17 at j = 3030: u = 224419 + 3030*262144 = 794520739, B = 457643945746, arrivals 188/142. -/
theorem cell17_arrivals :
    iter 188 457643945746 = 1 ∧ iter 142 4118795511713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457643945746 ↔ P 4118795511713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 187, value 2. -/
theorem cell17_meet : iter 187 457643945746 = iter 187 4118795511713 := by
  decide +kernel
/-- Cell 18 at j = 3030: u = 93347 + 3030*524288 = 1588685987, B = 915083128594, arrivals 208/203. -/
theorem cell18_arrivals :
    iter 208 915083128594 = 1 ∧ iter 203 8235748157345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915083128594 ↔ P 8235748157345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 915083128594 ≠ iter k 8235748157345 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3030: u = 409824419 + 3030*452984832 = 1372953865379, B = 790821426458386, arrivals 232/194. -/
theorem cell28_arrivals :
    iter 232 790821426458386 = 1 ∧ iter 194 7117392838125473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790821426458386 ↔ P 7117392838125473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 790821426458386 = iter 231 7117392838125473 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3030: [0, 1, 5, 6, 8, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3490642 ≠ iter k 31415777 ∧
    iter k 6981778 ≠ iter k 62836001 ∧
    iter k 111699730 ≠ iter k 1005297569 ∧
    iter k 223452946 ≠ iter k 2011076513 ∧
    iter k 893824786 ≠ iter k 8044423073 ∧
    iter k 14301556498 ≠ iter k 128714008481 ∧
    iter k 915083128594 ≠ iter k 8235748157345 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3030
