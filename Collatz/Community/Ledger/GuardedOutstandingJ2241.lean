set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2241.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2241, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2241 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2241.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2241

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










/-- Cell 0 at j = 2241: u = 0 + 2241*2 = 4482, B = 2581714, arrivals 150/150. -/
theorem cell0_arrivals :
    iter 150 2581714 = 1 ∧ iter 150 23235425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2581714 ↔ P 23235425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 839315. -/
theorem cell0_meet : iter 46 2581714 = iter 46 23235425 := by
  decide +kernel
/-- Cell 1 at j = 2241: u = 1 + 2241*4 = 8965, B = 5163922, arrivals 116/70. -/
theorem cell1_arrivals :
    iter 116 5163922 = 1 ∧ iter 70 46475297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5163922 ↔ P 46475297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 115, value 2. -/
theorem cell1_meet : iter 115 5163922 = iter 115 46475297 := by
  decide +kernel
/-- Cell 2 at j = 2241: u = 7 + 2241*8 = 17935, B = 10330642, arrivals 144/152. -/
theorem cell2_arrivals :
    iter 144 10330642 = 1 ∧ iter 152 92975777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10330642 ↔ P 92975777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10330642 = iter 151 92975777 := by
  decide +kernel
/-- Cell 3 at j = 2241: u = 11 + 2241*16 = 35867, B = 20659474, arrivals 153/91. -/
theorem cell3_arrivals :
    iter 153 20659474 = 1 ∧ iter 91 185935265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20659474 ↔ P 185935265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 20659474 = iter 152 185935265 := by
  decide +kernel
/-- Cell 4 at j = 2241: u = 19 + 2241*32 = 71731, B = 41317138, arrivals 127/127. -/
theorem cell4_arrivals :
    iter 127 41317138 = 1 ∧ iter 127 371854241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41317138 ↔ P 371854241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 2617553. -/
theorem cell4_meet : iter 23 41317138 = iter 23 371854241 := by
  decide +kernel
/-- Cell 5 at j = 2241: u = 3 + 2241*64 = 143427, B = 82614034, arrivals 166/212. -/
theorem cell5_arrivals :
    iter 166 82614034 = 1 ∧ iter 212 743526305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82614034 ↔ P 743526305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 211, value 2. -/
theorem cell5_meet : iter 211 82614034 = iter 211 743526305 := by
  decide +kernel
/-- Cell 6 at j = 2241: u = 99 + 2241*128 = 286947, B = 165281554, arrivals 148/167. -/
theorem cell6_arrivals :
    iter 148 165281554 = 1 ∧ iter 167 1487533985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165281554 ↔ P 1487533985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 165281554 ≠ iter k 1487533985 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2241: u = 35 + 2241*256 = 573731, B = 330469138, arrivals 130/130. -/
theorem cell7_arrivals :
    iter 130 330469138 = 1 ∧ iter 130 2974222241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 330469138 ↔ P 2974222241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49626344. -/
theorem cell7_meet : iter 17 330469138 = iter 17 2974222241 := by
  decide +kernel
/-- Cell 8 at j = 2241: u = 419 + 2241*512 = 1147811, B = 661139218, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 661139218 = 1 ∧ iter 131 5950252961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661139218 ↔ P 5950252961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 26505326. -/
theorem cell8_meet : iter 30 661139218 = iter 30 5950252961 := by
  decide +kernel
/-- Cell 9 at j = 2241: u = 675 + 2241*1024 = 2295459, B = 1322184466, arrivals 216/292. -/
theorem cell9_arrivals :
    iter 216 1322184466 = 1 ∧ iter 292 11899660193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1322184466 ↔ P 11899660193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 291, value 2. -/
theorem cell9_meet : iter 291 1322184466 = iter 291 11899660193 := by
  decide +kernel
/-- Cell 10 at j = 2241: u = 163 + 2241*2048 = 4589731, B = 2643685138, arrivals 190/228. -/
theorem cell10_arrivals :
    iter 190 2643685138 = 1 ∧ iter 228 23793166241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2643685138 ↔ P 23793166241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 227, value 2. -/
theorem cell10_meet : iter 227 2643685138 = iter 227 23793166241 := by
  decide +kernel
/-- Cell 11 at j = 2241: u = 1187 + 2241*4096 = 9180323, B = 5287866130, arrivals 134/99. -/
theorem cell11_arrivals :
    iter 134 5287866130 = 1 ∧ iter 99 47590795169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5287866130 ↔ P 47590795169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5287866130 ≠ iter k 47590795169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2241: u = 7331 + 2241*8192 = 18365603, B = 10578587410, arrivals 154/135. -/
theorem cell12_arrivals :
    iter 154 10578587410 = 1 ∧ iter 135 95207286689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10578587410 ↔ P 95207286689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10578587410 ≠ iter k 95207286689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2241: u = 3235 + 2241*16384 = 36719779, B = 21150592786, arrivals 193/285. -/
theorem cell13_arrivals :
    iter 193 21150592786 = 1 ∧ iter 285 190355335073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21150592786 ↔ P 190355335073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 284, value 2. -/
theorem cell13_meet : iter 284 21150592786 = iter 284 190355335073 := by
  decide +kernel
/-- Cell 14 at j = 2241: u = 11427 + 2241*32768 = 73444515, B = 42304040722, arrivals 221/221. -/
theorem cell14_arrivals :
    iter 221 42304040722 = 1 ∧ iter 221 380736366497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42304040722 ↔ P 380736366497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 93, value 340733. -/
theorem cell14_meet : iter 93 42304040722 = iter 93 380736366497 := by
  decide +kernel
/-- Cell 16 at j = 2241: u = 27811 + 2241*131072 = 293760163, B = 169205853970, arrivals 139/104. -/
theorem cell16_arrivals :
    iter 139 169205853970 = 1 ∧ iter 104 1522852685729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169205853970 ↔ P 1522852685729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 169205853970 ≠ iter k 1522852685729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2241: u = 224419 + 2241*262144 = 587689123, B = 338508934930, arrivals 197/167. -/
theorem cell17_arrivals :
    iter 197 338508934930 = 1 ∧ iter 167 3046580414369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 338508934930 ↔ P 3046580414369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 196, value 2. -/
theorem cell17_meet : iter 196 338508934930 = iter 196 3046580414369 := by
  decide +kernel
/-- Cell 18 at j = 2241: u = 93347 + 2241*524288 = 1175022755, B = 676813106962, arrivals 168/206. -/
theorem cell18_arrivals :
    iter 168 676813106962 = 1 ∧ iter 206 6091317962657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676813106962 ↔ P 6091317962657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 676813106962 = iter 205 6091317962657 := by
  decide +kernel
/-- Cell 28 at j = 2241: u = 409824419 + 2241*452984832 = 1015548832931, B = 584956127768338, arrivals 146/295. -/
theorem cell28_arrivals :
    iter 146 584956127768338 = 1 ∧ iter 295 5264605149915041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584956127768338 ↔ P 5264605149915041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 584956127768338 ≠ iter k 5264605149915041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2241: [6, 11, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 165281554 ≠ iter k 1487533985 ∧
    iter k 5287866130 ≠ iter k 47590795169 ∧
    iter k 10578587410 ≠ iter k 95207286689 ∧
    iter k 169205853970 ≠ iter k 1522852685729 ∧
    iter k 584956127768338 ≠ iter k 5264605149915041 :=
  ⟨cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2241
