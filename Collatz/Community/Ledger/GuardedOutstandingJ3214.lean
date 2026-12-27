set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3214.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3214, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3214 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3214.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3214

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










/-- Cell 0 at j = 3214: u = 0 + 3214*2 = 6428, B = 3702610, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 3702610 = 1 ∧ iter 95 33323489 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3702610 ↔ P 33323489 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 236. -/
theorem cell0_meet : iter 71 3702610 = iter 71 33323489 := by
  decide +kernel
/-- Cell 1 at j = 3214: u = 1 + 3214*4 = 12857, B = 7405714, arrivals 218/58. -/
theorem cell1_arrivals :
    iter 218 7405714 = 1 ∧ iter 58 66651425 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7405714 ↔ P 66651425 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 217, value 2. -/
theorem cell1_meet : iter 217 7405714 = iter 217 66651425 := by
  decide +kernel
/-- Cell 2 at j = 3214: u = 7 + 3214*8 = 25719, B = 14814226, arrivals 127/127. -/
theorem cell2_arrivals :
    iter 127 14814226 = 1 ∧ iter 127 133328033 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14814226 ↔ P 133328033 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 911. -/
theorem cell2_meet : iter 98 14814226 = iter 98 133328033 := by
  decide +kernel
/-- Cell 3 at j = 3214: u = 11 + 3214*16 = 51435, B = 29626642, arrivals 201/144. -/
theorem cell3_arrivals :
    iter 201 29626642 = 1 ∧ iter 144 266639777 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29626642 ↔ P 266639777 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29626642 ≠ iter k 266639777 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3214: u = 19 + 3214*32 = 102867, B = 59251474, arrivals 99/129. -/
theorem cell4_arrivals :
    iter 99 59251474 = 1 ∧ iter 129 533263265 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59251474 ↔ P 533263265 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 59251474 = iter 128 533263265 := by
  decide +kernel
/-- Cell 5 at j = 3214: u = 3 + 3214*64 = 205699, B = 118482706, arrivals 146/100. -/
theorem cell5_arrivals :
    iter 146 118482706 = 1 ∧ iter 100 1066344353 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118482706 ↔ P 1066344353 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 118482706 = iter 145 1066344353 := by
  decide +kernel
/-- Cell 6 at j = 3214: u = 99 + 3214*128 = 411491, B = 237018898, arrivals 101/131. -/
theorem cell6_arrivals :
    iter 101 237018898 = 1 ∧ iter 131 2133170081 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237018898 ↔ P 2133170081 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 237018898 = iter 130 2133170081 := by
  decide +kernel
/-- Cell 7 at j = 3214: u = 35 + 3214*256 = 822819, B = 473943826, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 473943826 = 1 ∧ iter 121 4265494433 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 473943826 ↔ P 4265494433 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 10008542. -/
theorem cell7_meet : iter 23 473943826 = iter 23 4265494433 := by
  decide +kernel
/-- Cell 8 at j = 3214: u = 419 + 3214*512 = 1645987, B = 948088594, arrivals 290/290. -/
theorem cell8_arrivals :
    iter 290 948088594 = 1 ∧ iter 290 8532797345 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948088594 ↔ P 8532797345 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 106780403. -/
theorem cell8_meet : iter 19 948088594 = iter 19 8532797345 := by
  decide +kernel
/-- Cell 9 at j = 3214: u = 675 + 3214*1024 = 3291811, B = 1896083218, arrivals 118/188. -/
theorem cell9_arrivals :
    iter 118 1896083218 = 1 ∧ iter 188 17064748961 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1896083218 ↔ P 17064748961 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1896083218 = iter 187 17064748961 := by
  decide +kernel
/-- Cell 10 at j = 3214: u = 163 + 3214*2048 = 6582435, B = 3791482642, arrivals 86/124. -/
theorem cell10_arrivals :
    iter 86 3791482642 = 1 ∧ iter 124 34123343777 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3791482642 ↔ P 34123343777 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 3791482642 = iter 123 34123343777 := by
  decide +kernel
/-- Cell 11 at j = 3214: u = 1187 + 3214*4096 = 13165731, B = 7583461138, arrivals 106/152. -/
theorem cell11_arrivals :
    iter 106 7583461138 = 1 ∧ iter 152 68251150241 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7583461138 ↔ P 68251150241 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 7583461138 = iter 151 68251150241 := by
  decide +kernel
/-- Cell 12 at j = 3214: u = 7331 + 3214*8192 = 26336419, B = 15169777426, arrivals 137/137. -/
theorem cell12_arrivals :
    iter 137 15169777426 = 1 ∧ iter 137 136527996833 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15169777426 ↔ P 136527996833 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 911. -/
theorem cell12_meet : iter 108 15169777426 = iter 108 136527996833 := by
  decide +kernel
/-- Cell 13 at j = 3214: u = 3235 + 3214*16384 = 52661411, B = 30332972818, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 30332972818 = 1 ∧ iter 127 272996755361 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30332972818 ↔ P 272996755361 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 51360482. -/
theorem cell13_meet : iter 52 30332972818 = iter 52 272996755361 := by
  decide +kernel
/-- Cell 14 at j = 3214: u = 11427 + 3214*32768 = 105327779, B = 60668800786, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 60668800786 = 1 ∧ iter 155 546019207073 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60668800786 ↔ P 546019207073 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 98, value 45812. -/
theorem cell14_meet : iter 98 60668800786 = iter 98 546019207073 := by
  decide +kernel
/-- Cell 16 at j = 3214: u = 27811 + 3214*131072 = 421293219, B = 242664894226, arrivals 233/241. -/
theorem cell16_arrivals :
    iter 233 242664894226 = 1 ∧ iter 241 2183984048033 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242664894226 ↔ P 2183984048033 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 242664894226 = iter 240 2183984048033 := by
  decide +kernel
/-- Cell 17 at j = 3214: u = 224419 + 3214*262144 = 842755235, B = 485427015442, arrivals 142/158. -/
theorem cell17_arrivals :
    iter 142 485427015442 = 1 ∧ iter 158 4368843138977 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485427015442 ↔ P 4368843138977 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 2. -/
theorem cell17_meet : iter 157 485427015442 = iter 157 4368843138977 := by
  decide +kernel
/-- Cell 18 at j = 3214: u = 93347 + 3214*524288 = 1685154979, B = 970649267986, arrivals 216/132. -/
theorem cell18_arrivals :
    iter 216 970649267986 = 1 ∧ iter 132 8735843411873 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970649267986 ↔ P 8735843411873 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 970649267986 = iter 215 8735843411873 := by
  decide +kernel
/-- Cell 28 at j = 3214: u = 409824419 + 3214*452984832 = 1456303074467, B = 838830570893074, arrivals 332/305. -/
theorem cell28_arrivals :
    iter 332 838830570893074 = 1 ∧ iter 305 7549475138037665 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838830570893074 ↔ P 7549475138037665 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 838830570893074 ≠ iter k 7549475138037665 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 3214: [3, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29626642 ≠ iter k 266639777 ∧
    iter k 838830570893074 ≠ iter k 7549475138037665 :=
  ⟨cell3_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3214
