set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 784.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 784, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 784 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 784.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ784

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










/-- Cell 0 at j = 784: u = 0 + 784*2 = 1568, B = 903250, arrivals 61/161. -/
theorem cell0_arrivals :
    iter 61 903250 = 1 ∧ iter 161 8129249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903250 ↔ P 8129249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 903250 = iter 160 8129249 := by
  decide +kernel
/-- Cell 1 at j = 784: u = 1 + 784*4 = 3137, B = 1806994, arrivals 94/132. -/
theorem cell1_arrivals :
    iter 94 1806994 = 1 ∧ iter 132 16262945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1806994 ↔ P 16262945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 1806994 = iter 131 16262945 := by
  decide +kernel
/-- Cell 2 at j = 784: u = 7 + 784*8 = 6279, B = 3616786, arrivals 160/125. -/
theorem cell2_arrivals :
    iter 160 3616786 = 1 ∧ iter 125 32551073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3616786 ↔ P 32551073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3616786 ≠ iter k 32551073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 784: u = 11 + 784*16 = 12555, B = 7231762, arrivals 80/172. -/
theorem cell3_arrivals :
    iter 80 7231762 = 1 ∧ iter 172 65085857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7231762 ↔ P 65085857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 171, value 2. -/
theorem cell3_meet : iter 171 7231762 = iter 171 65085857 := by
  decide +kernel
/-- Cell 4 at j = 784: u = 19 + 784*32 = 25107, B = 14461714, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 14461714 = 1 ∧ iter 89 130155425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14461714 ↔ P 130155425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 687143. -/
theorem cell4_meet : iter 25 14461714 = iter 25 130155425 := by
  decide +kernel
/-- Cell 5 at j = 784: u = 3 + 784*64 = 50179, B = 28903186, arrivals 66/166. -/
theorem cell5_arrivals :
    iter 66 28903186 = 1 ∧ iter 166 260128673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28903186 ↔ P 260128673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 28903186 = iter 165 260128673 := by
  decide +kernel
/-- Cell 6 at j = 784: u = 99 + 784*128 = 100451, B = 57859858, arrivals 156/83. -/
theorem cell6_arrivals :
    iter 156 57859858 = 1 ∧ iter 83 520738721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57859858 ↔ P 520738721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 57859858 ≠ iter k 520738721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 784: u = 35 + 784*256 = 200739, B = 115625746, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 115625746 = 1 ∧ iter 138 1040631713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115625746 ↔ P 1040631713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11575631. -/
theorem cell7_meet : iter 16 115625746 = iter 16 1040631713 := by
  decide +kernel
/-- Cell 8 at j = 784: u = 419 + 784*512 = 401827, B = 231452434, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 231452434 = 1 ∧ iter 177 2083071905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231452434 ↔ P 2083071905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17378534. -/
theorem cell8_meet : iter 18 231452434 = iter 18 2083071905 := by
  decide +kernel
/-- Cell 9 at j = 784: u = 675 + 784*1024 = 803491, B = 462810898, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 462810898 = 1 ∧ iter 94 4165298081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462810898 ↔ P 4165298081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 2319284. -/
theorem cell9_meet : iter 33 462810898 = iter 33 4165298081 := by
  decide +kernel
/-- Cell 10 at j = 784: u = 163 + 784*2048 = 1605795, B = 924938002, arrivals 87/225. -/
theorem cell10_arrivals :
    iter 87 924938002 = 1 ∧ iter 225 8324442017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 924938002 ↔ P 8324442017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 924938002 = iter 224 8324442017 := by
  decide +kernel
/-- Cell 11 at j = 784: u = 1187 + 784*4096 = 3212451, B = 1850371858, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 1850371858 = 1 ∧ iter 104 16653346721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850371858 ↔ P 16653346721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 8714. -/
theorem cell11_meet : iter 70 1850371858 = iter 70 16653346721 := by
  decide +kernel
/-- Cell 12 at j = 784: u = 7331 + 784*8192 = 6429859, B = 3703598866, arrivals 246/192. -/
theorem cell12_arrivals :
    iter 246 3703598866 = 1 ∧ iter 192 33332389793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3703598866 ↔ P 33332389793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 245, value 2. -/
theorem cell12_meet : iter 245 3703598866 = iter 245 33332389793 := by
  decide +kernel
/-- Cell 13 at j = 784: u = 3235 + 784*16384 = 12848291, B = 7400615698, arrivals 171/128. -/
theorem cell13_arrivals :
    iter 171 7400615698 = 1 ∧ iter 128 66605541281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7400615698 ↔ P 66605541281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7400615698 ≠ iter k 66605541281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 784: u = 11427 + 784*32768 = 25701539, B = 14804086546, arrivals 164/107. -/
theorem cell14_arrivals :
    iter 164 14804086546 = 1 ∧ iter 107 133236778913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14804086546 ↔ P 133236778913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14804086546 ≠ iter k 133236778913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 784: u = 27811 + 784*131072 = 102788259, B = 59206037266, arrivals 147/288. -/
theorem cell16_arrivals :
    iter 147 59206037266 = 1 ∧ iter 288 532854335393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59206037266 ↔ P 532854335393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 59206037266 ≠ iter k 532854335393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 784: u = 224419 + 784*262144 = 205745315, B = 118509301522, arrivals 148/197. -/
theorem cell17_arrivals :
    iter 148 118509301522 = 1 ∧ iter 197 1066583713697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118509301522 ↔ P 1066583713697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 118509301522 ≠ iter k 1066583713697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 784: u = 93347 + 784*524288 = 411135139, B = 236813840146, arrivals 168/195. -/
theorem cell18_arrivals :
    iter 168 236813840146 = 1 ∧ iter 195 2131324561313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236813840146 ↔ P 2131324561313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 236813840146 ≠ iter k 2131324561313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 784: u = 409824419 + 784*452984832 = 355549932707, B = 204796761239314, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 204796761239314 = 1 ∧ iter 168 1843170851153825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204796761239314 ↔ P 1843170851153825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 72161548256. -/
theorem cell28_meet : iter 40 204796761239314 = iter 40 1843170851153825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 784: [2, 6, 13, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3616786 ≠ iter k 32551073 ∧
    iter k 57859858 ≠ iter k 520738721 ∧
    iter k 7400615698 ≠ iter k 66605541281 ∧
    iter k 14804086546 ≠ iter k 133236778913 ∧
    iter k 59206037266 ≠ iter k 532854335393 ∧
    iter k 118509301522 ≠ iter k 1066583713697 ∧
    iter k 236813840146 ≠ iter k 2131324561313 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ784
