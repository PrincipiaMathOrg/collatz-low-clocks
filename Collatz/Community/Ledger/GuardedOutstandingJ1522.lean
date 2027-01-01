set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1522.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1522, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1522 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1522.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1522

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










/-- Cell 0 at j = 1522: u = 0 + 1522*2 = 3044, B = 1753426, arrivals 143/97. -/
theorem cell0_arrivals :
    iter 143 1753426 = 1 ∧ iter 97 15780833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1753426 ↔ P 15780833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1753426 = iter 142 15780833 := by
  decide +kernel
/-- Cell 1 at j = 1522: u = 1 + 1522*4 = 6089, B = 3507346, arrivals 190/101. -/
theorem cell1_arrivals :
    iter 190 3507346 = 1 ∧ iter 101 31566113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3507346 ↔ P 31566113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3507346 ≠ iter k 31566113 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1522: u = 7 + 1522*8 = 12183, B = 7017490, arrivals 118/118. -/
theorem cell2_arrivals :
    iter 118 7017490 = 1 ∧ iter 118 63157409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7017490 ↔ P 63157409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 61, value 1883. -/
theorem cell2_meet : iter 61 7017490 = iter 61 63157409 := by
  decide +kernel
/-- Cell 3 at j = 1522: u = 11 + 1522*16 = 24363, B = 14033170, arrivals 108/89. -/
theorem cell3_arrivals :
    iter 108 14033170 = 1 ∧ iter 89 126298529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14033170 ↔ P 126298529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14033170 ≠ iter k 126298529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1522: u = 19 + 1522*32 = 48723, B = 28064530, arrivals 63/193. -/
theorem cell4_arrivals :
    iter 63 28064530 = 1 ∧ iter 193 252580769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28064530 ↔ P 252580769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 192, value 2. -/
theorem cell4_meet : iter 192 28064530 = iter 192 252580769 := by
  decide +kernel
/-- Cell 5 at j = 1522: u = 3 + 1522*64 = 97411, B = 56108818, arrivals 194/194. -/
theorem cell5_arrivals :
    iter 194 56108818 = 1 ∧ iter 194 504979361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56108818 ↔ P 504979361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 11996930. -/
theorem cell5_meet : iter 26 56108818 = iter 26 504979361 := by
  decide +kernel
/-- Cell 6 at j = 1522: u = 99 + 1522*128 = 194915, B = 112271122, arrivals 92/92. -/
theorem cell6_arrivals :
    iter 92 112271122 = 1 ∧ iter 92 1010440097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112271122 ↔ P 1010440097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 18003971. -/
theorem cell6_meet : iter 28 112271122 = iter 28 1010440097 := by
  decide +kernel
/-- Cell 7 at j = 1522: u = 35 + 1522*256 = 389667, B = 224448274, arrivals 123/196. -/
theorem cell7_arrivals :
    iter 123 224448274 = 1 ∧ iter 196 2020034465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224448274 ↔ P 2020034465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 224448274 ≠ iter k 2020034465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1522: u = 419 + 1522*512 = 779683, B = 449097490, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 449097490 = 1 ∧ iter 124 4041877409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449097490 ↔ P 4041877409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 75870776. -/
theorem cell8_meet : iter 20 449097490 = iter 20 4041877409 := by
  decide +kernel
/-- Cell 9 at j = 1522: u = 675 + 1522*1024 = 1559203, B = 898101010, arrivals 144/125. -/
theorem cell9_arrivals :
    iter 144 898101010 = 1 ∧ iter 125 8082909089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 898101010 ↔ P 8082909089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 898101010 ≠ iter k 8082909089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1522: u = 163 + 1522*2048 = 3117219, B = 1795518226, arrivals 194/153. -/
theorem cell10_arrivals :
    iter 194 1795518226 = 1 ∧ iter 153 16159664033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1795518226 ↔ P 16159664033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1795518226 ≠ iter k 16159664033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1522: u = 1187 + 1522*4096 = 6235299, B = 3591532306, arrivals 127/127. -/
theorem cell11_arrivals :
    iter 127 3591532306 = 1 ∧ iter 127 32323790753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3591532306 ↔ P 32323790753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 75, value 1586. -/
theorem cell11_meet : iter 75 3591532306 = iter 75 32323790753 := by
  decide +kernel
/-- Cell 12 at j = 1522: u = 7331 + 1522*8192 = 12475555, B = 7185919762, arrivals 128/196. -/
theorem cell12_arrivals :
    iter 128 7185919762 = 1 ∧ iter 196 64673277857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7185919762 ↔ P 64673277857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 7185919762 = iter 195 64673277857 := by
  decide +kernel
/-- Cell 13 at j = 1522: u = 3235 + 1522*16384 = 24939683, B = 14365257490, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 14365257490 = 1 ∧ iter 183 129287317409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14365257490 ↔ P 129287317409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 129725768. -/
theorem cell13_meet : iter 48 14365257490 = iter 48 129287317409 := by
  decide +kernel
/-- Cell 14 at j = 1522: u = 11427 + 1522*32768 = 49884323, B = 28733370130, arrivals 214/203. -/
theorem cell14_arrivals :
    iter 214 28733370130 = 1 ∧ iter 203 258600331169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28733370130 ↔ P 258600331169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28733370130 ≠ iter k 258600331169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1522: u = 27811 + 1522*131072 = 199519395, B = 114923171602, arrivals 186/205. -/
theorem cell16_arrivals :
    iter 186 114923171602 = 1 ∧ iter 205 1034308544417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114923171602 ↔ P 1034308544417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114923171602 ≠ iter k 1034308544417 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1522: u = 224419 + 1522*262144 = 399207587, B = 229943570194, arrivals 103/152. -/
theorem cell17_arrivals :
    iter 103 229943570194 = 1 ∧ iter 152 2069492131745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229943570194 ↔ P 2069492131745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 229943570194 ≠ iter k 2069492131745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1522: u = 93347 + 1522*524288 = 798059683, B = 459682377490, arrivals 118/218. -/
theorem cell18_arrivals :
    iter 118 459682377490 = 1 ∧ iter 218 4137141397409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459682377490 ↔ P 4137141397409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 459682377490 = iter 217 4137141397409 := by
  decide +kernel
/-- Cell 28 at j = 1522: u = 409824419 + 1522*452984832 = 689852738723, B = 397355177504530, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 397355177504530 = 1 ∧ iter 158 3576196597540769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397355177504530 ↔ P 3576196597540769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 19689023171. -/
theorem cell28_meet : iter 46 397355177504530 = iter 46 3576196597540769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1522: [1, 3, 7, 9, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3507346 ≠ iter k 31566113 ∧
    iter k 14033170 ≠ iter k 126298529 ∧
    iter k 224448274 ≠ iter k 2020034465 ∧
    iter k 898101010 ≠ iter k 8082909089 ∧
    iter k 1795518226 ≠ iter k 16159664033 ∧
    iter k 28733370130 ≠ iter k 258600331169 ∧
    iter k 114923171602 ≠ iter k 1034308544417 ∧
    iter k 229943570194 ≠ iter k 2069492131745 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1522
