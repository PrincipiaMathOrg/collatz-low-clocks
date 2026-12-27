set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2787.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2787, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2787 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2787.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2787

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










/-- Cell 0 at j = 2787: u = 0 + 2787*2 = 5574, B = 3210706, arrivals 98/155. -/
theorem cell0_arrivals :
    iter 98 3210706 = 1 ∧ iter 155 28896353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3210706 ↔ P 28896353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3210706 ≠ iter k 28896353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2787: u = 1 + 2787*4 = 11149, B = 6421906, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 6421906 = 1 ∧ iter 83 57797153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6421906 ↔ P 57797153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 241094. -/
theorem cell1_meet : iter 19 6421906 = iter 19 57797153 := by
  decide +kernel
/-- Cell 2 at j = 2787: u = 7 + 2787*8 = 22303, B = 12846610, arrivals 54/138. -/
theorem cell2_arrivals :
    iter 54 12846610 = 1 ∧ iter 138 115619489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12846610 ↔ P 115619489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 12846610 = iter 137 115619489 := by
  decide +kernel
/-- Cell 3 at j = 2787: u = 11 + 2787*16 = 44603, B = 25691410, arrivals 104/104. -/
theorem cell3_arrivals :
    iter 104 25691410 = 1 ∧ iter 104 231222689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25691410 ↔ P 231222689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 34841. -/
theorem cell3_meet : iter 65 25691410 = iter 65 231222689 := by
  decide +kernel
/-- Cell 4 at j = 2787: u = 19 + 2787*32 = 89203, B = 51381010, arrivals 102/243. -/
theorem cell4_arrivals :
    iter 102 51381010 = 1 ∧ iter 243 462429089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51381010 ↔ P 462429089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51381010 ≠ iter k 462429089 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2787: u = 3 + 2787*64 = 178371, B = 102741778, arrivals 103/168. -/
theorem cell5_arrivals :
    iter 103 102741778 = 1 ∧ iter 168 924676001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102741778 ↔ P 924676001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102741778 ≠ iter k 924676001 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2787: u = 99 + 2787*128 = 356835, B = 205537042, arrivals 104/142. -/
theorem cell6_arrivals :
    iter 104 205537042 = 1 ∧ iter 142 1849833377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205537042 ↔ P 1849833377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 205537042 = iter 141 1849833377 := by
  decide +kernel
/-- Cell 7 at j = 2787: u = 35 + 2787*256 = 713507, B = 410980114, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 410980114 = 1 ∧ iter 124 3698821025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410980114 ↔ P 3698821025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 25, value 19527527. -/
theorem cell7_meet : iter 25 410980114 = iter 25 3698821025 := by
  decide +kernel
/-- Cell 8 at j = 2787: u = 419 + 2787*512 = 1427363, B = 822161170, arrivals 190/174. -/
theorem cell8_arrivals :
    iter 190 822161170 = 1 ∧ iter 174 7399450529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822161170 ↔ P 7399450529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 822161170 = iter 189 7399450529 := by
  decide +kernel
/-- Cell 9 at j = 2787: u = 675 + 2787*1024 = 2854563, B = 1644228370, arrivals 107/172. -/
theorem cell9_arrivals :
    iter 107 1644228370 = 1 ∧ iter 172 14798055329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1644228370 ↔ P 14798055329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1644228370 ≠ iter k 14798055329 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2787: u = 163 + 2787*2048 = 5707939, B = 3287772946, arrivals 165/249. -/
theorem cell10_arrivals :
    iter 165 3287772946 = 1 ∧ iter 249 29589956513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3287772946 ↔ P 29589956513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 248, value 2. -/
theorem cell10_meet : iter 248 3287772946 = iter 248 29589956513 := by
  decide +kernel
/-- Cell 11 at j = 2787: u = 1187 + 2787*4096 = 11416739, B = 6576041746, arrivals 174/147. -/
theorem cell11_arrivals :
    iter 174 6576041746 = 1 ∧ iter 147 59184375713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6576041746 ↔ P 59184375713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6576041746 ≠ iter k 59184375713 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2787: u = 7331 + 2787*8192 = 22838435, B = 13154938642, arrivals 213/194. -/
theorem cell12_arrivals :
    iter 213 13154938642 = 1 ∧ iter 194 118394447777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13154938642 ↔ P 118394447777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13154938642 ≠ iter k 118394447777 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2787: u = 3235 + 2787*16384 = 45665443, B = 26303295250, arrivals 149/206. -/
theorem cell13_arrivals :
    iter 149 26303295250 = 1 ∧ iter 206 236729657249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26303295250 ↔ P 236729657249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26303295250 ≠ iter k 236729657249 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2787: u = 11427 + 2787*32768 = 91335843, B = 52609445650, arrivals 150/253. -/
theorem cell14_arrivals :
    iter 150 52609445650 = 1 ∧ iter 253 473485010849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52609445650 ↔ P 473485010849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52609445650 ≠ iter k 473485010849 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2787: u = 27811 + 2787*131072 = 365325475, B = 210427473682, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 210427473682 = 1 ∧ iter 171 1893847263137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210427473682 ↔ P 1893847263137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 624897632. -/
theorem cell16_meet : iter 29 210427473682 = iter 29 1893847263137 := by
  decide +kernel
/-- Cell 17 at j = 2787: u = 224419 + 2787*262144 = 730819747, B = 420952174354, arrivals 153/218. -/
theorem cell17_arrivals :
    iter 153 420952174354 = 1 ∧ iter 218 3788569569185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420952174354 ↔ P 3788569569185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 420952174354 ≠ iter k 3788569569185 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2787: u = 93347 + 2787*524288 = 1461284003, B = 841699585810, arrivals 154/200. -/
theorem cell18_arrivals :
    iter 154 841699585810 = 1 ∧ iter 200 7575296272289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841699585810 ↔ P 7575296272289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 841699585810 = iter 199 7575296272289 := by
  decide +kernel
/-- Cell 28 at j = 2787: u = 409824419 + 2787*452984832 = 1262878551203, B = 727418045493010, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 727418045493010 = 1 ∧ iter 235 6546762409437089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727418045493010 ↔ P 6546762409437089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 1804219931. -/
theorem cell28_meet : iter 63 727418045493010 = iter 63 6546762409437089 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2787: [0, 4, 5, 9, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3210706 ≠ iter k 28896353 ∧
    iter k 51381010 ≠ iter k 462429089 ∧
    iter k 102741778 ≠ iter k 924676001 ∧
    iter k 1644228370 ≠ iter k 14798055329 ∧
    iter k 6576041746 ≠ iter k 59184375713 ∧
    iter k 13154938642 ≠ iter k 118394447777 ∧
    iter k 26303295250 ≠ iter k 236729657249 ∧
    iter k 52609445650 ≠ iter k 473485010849 ∧
    iter k 420952174354 ≠ iter k 3788569569185 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2787
