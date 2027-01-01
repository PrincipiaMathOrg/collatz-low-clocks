set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4042.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4042, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4042 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4042.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4042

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










/-- Cell 0 at j = 4042: u = 0 + 4042*2 = 8084, B = 4656466, arrivals 62/211. -/
theorem cell0_arrivals :
    iter 62 4656466 = 1 ∧ iter 211 41908193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4656466 ↔ P 41908193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4656466 ≠ iter k 41908193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4042: u = 1 + 4042*4 = 16169, B = 9313426, arrivals 63/166. -/
theorem cell1_arrivals :
    iter 63 9313426 = 1 ∧ iter 166 83820833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9313426 ↔ P 83820833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9313426 ≠ iter k 83820833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4042: u = 7 + 4042*8 = 32343, B = 18629650, arrivals 64/213. -/
theorem cell2_arrivals :
    iter 64 18629650 = 1 ∧ iter 213 167666849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18629650 ↔ P 167666849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18629650 ≠ iter k 167666849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4042: u = 11 + 4042*16 = 64683, B = 37257490, arrivals 149/130. -/
theorem cell3_arrivals :
    iter 149 37257490 = 1 ∧ iter 130 335317409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37257490 ↔ P 335317409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37257490 ≠ iter k 335317409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4042: u = 19 + 4042*32 = 129363, B = 74513170, arrivals 77/215. -/
theorem cell4_arrivals :
    iter 77 74513170 = 1 ∧ iter 215 670618529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74513170 ↔ P 670618529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 214, value 2. -/
theorem cell4_meet : iter 214 74513170 = iter 214 670618529 := by
  decide +kernel
/-- Cell 5 at j = 4042: u = 3 + 4042*64 = 258691, B = 149006098, arrivals 113/143. -/
theorem cell5_arrivals :
    iter 113 149006098 = 1 ∧ iter 143 1341054881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149006098 ↔ P 1341054881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 149006098 = iter 142 1341054881 := by
  decide +kernel
/-- Cell 6 at j = 4042: u = 99 + 4042*128 = 517475, B = 298065682, arrivals 171/114. -/
theorem cell6_arrivals :
    iter 171 298065682 = 1 ∧ iter 114 2682591137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298065682 ↔ P 2682591137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 298065682 ≠ iter k 2682591137 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4042: u = 35 + 4042*256 = 1034787, B = 596037394, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 596037394 = 1 ∧ iter 172 5364336545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596037394 ↔ P 5364336545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 2986922. -/
theorem cell7_meet : iter 33 596037394 = iter 33 5364336545 := by
  decide +kernel
/-- Cell 8 at j = 4042: u = 419 + 4042*512 = 2069923, B = 1192275730, arrivals 135/154. -/
theorem cell8_arrivals :
    iter 135 1192275730 = 1 ∧ iter 154 10730481569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192275730 ↔ P 10730481569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1192275730 ≠ iter k 10730481569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4042: u = 675 + 4042*1024 = 4139683, B = 2384457490, arrivals 220/117. -/
theorem cell9_arrivals :
    iter 220 2384457490 = 1 ∧ iter 117 21460117409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2384457490 ↔ P 21460117409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2384457490 ≠ iter k 21460117409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4042: u = 163 + 4042*2048 = 8278179, B = 4768231186, arrivals 145/175. -/
theorem cell10_arrivals :
    iter 145 4768231186 = 1 ∧ iter 175 42914080673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4768231186 ↔ P 42914080673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4768231186 = iter 174 42914080673 := by
  decide +kernel
/-- Cell 11 at j = 4042: u = 1187 + 4042*4096 = 16557219, B = 9536958226, arrivals 198/138. -/
theorem cell11_arrivals :
    iter 198 9536958226 = 1 ∧ iter 138 85832624033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9536958226 ↔ P 85832624033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 197, value 2. -/
theorem cell11_meet : iter 197 9536958226 = iter 197 85832624033 := by
  decide +kernel
/-- Cell 12 at j = 4042: u = 7331 + 4042*8192 = 33119395, B = 19076771602, arrivals 223/158. -/
theorem cell12_arrivals :
    iter 223 19076771602 = 1 ∧ iter 158 171690944417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19076771602 ↔ P 171690944417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19076771602 ≠ iter k 171690944417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4042: u = 3235 + 4042*16384 = 66227363, B = 38146961170, arrivals 178/159. -/
theorem cell13_arrivals :
    iter 178 38146961170 = 1 ∧ iter 159 343322650529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38146961170 ↔ P 343322650529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38146961170 ≠ iter k 343322650529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4042: u = 11427 + 4042*32768 = 132459683, B = 76296777490, arrivals 206/152. -/
theorem cell14_arrivals :
    iter 206 76296777490 = 1 ∧ iter 152 686670997409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76296777490 ↔ P 686670997409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 76296777490 = iter 205 686670997409 := by
  decide +kernel
/-- Cell 16 at j = 4042: u = 27811 + 4042*131072 = 529820835, B = 305176801042, arrivals 151/181. -/
theorem cell16_arrivals :
    iter 151 305176801042 = 1 ∧ iter 181 2746591209377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305176801042 ↔ P 2746591209377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 180, value 2. -/
theorem cell16_meet : iter 180 305176801042 = iter 180 2746591209377 := by
  decide +kernel
/-- Cell 17 at j = 4042: u = 224419 + 4042*262144 = 1059810467, B = 610450829074, arrivals 106/144. -/
theorem cell17_arrivals :
    iter 106 610450829074 = 1 ∧ iter 144 5494057461665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610450829074 ↔ P 5494057461665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 610450829074 = iter 143 5494057461665 := by
  decide +kernel
/-- Cell 18 at j = 4042: u = 93347 + 4042*524288 = 2119265443, B = 1220696895250, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1220696895250 = 1 ∧ iter 153 10986272057249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220696895250 ↔ P 10986272057249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 48443246. -/
theorem cell18_meet : iter 59 1220696895250 = iter 59 10986272057249 := by
  decide +kernel
/-- Cell 28 at j = 4042: u = 409824419 + 4042*452984832 = 1831374515363, B = 1054871720849170, arrivals 234/242. -/
theorem cell28_arrivals :
    iter 234 1054871720849170 = 1 ∧ iter 242 9493845487642529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054871720849170 ↔ P 9493845487642529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 1054871720849170 = iter 241 9493845487642529 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4042: [0, 1, 2, 3, 6, 8, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4656466 ≠ iter k 41908193 ∧
    iter k 9313426 ≠ iter k 83820833 ∧
    iter k 18629650 ≠ iter k 167666849 ∧
    iter k 37257490 ≠ iter k 335317409 ∧
    iter k 298065682 ≠ iter k 2682591137 ∧
    iter k 1192275730 ≠ iter k 10730481569 ∧
    iter k 2384457490 ≠ iter k 21460117409 ∧
    iter k 19076771602 ≠ iter k 171690944417 ∧
    iter k 38146961170 ≠ iter k 343322650529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ4042
