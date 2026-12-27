set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1308.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1308, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1308 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1308.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1308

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










/-- Cell 0 at j = 1308: u = 0 + 1308*2 = 2616, B = 1506898, arrivals 62/165. -/
theorem cell0_arrivals :
    iter 62 1506898 = 1 ∧ iter 165 13562081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1506898 ↔ P 13562081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1506898 ≠ iter k 13562081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1308: u = 1 + 1308*4 = 5233, B = 3014290, arrivals 90/93. -/
theorem cell1_arrivals :
    iter 90 3014290 = 1 ∧ iter 93 27128609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3014290 ↔ P 27128609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3014290 ≠ iter k 27128609 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1308: u = 7 + 1308*8 = 10471, B = 6031378, arrivals 121/167. -/
theorem cell2_arrivals :
    iter 121 6031378 = 1 ∧ iter 167 54282401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6031378 ↔ P 54282401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 6031378 = iter 166 54282401 := by
  decide +kernel
/-- Cell 3 at j = 1308: u = 11 + 1308*16 = 20939, B = 12060946, arrivals 160/168. -/
theorem cell3_arrivals :
    iter 160 12060946 = 1 ∧ iter 168 108548513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12060946 ↔ P 108548513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 12060946 = iter 167 108548513 := by
  decide +kernel
/-- Cell 4 at j = 1308: u = 19 + 1308*32 = 41875, B = 24120082, arrivals 161/207. -/
theorem cell4_arrivals :
    iter 161 24120082 = 1 ∧ iter 207 217080737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24120082 ↔ P 217080737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 206, value 2. -/
theorem cell4_meet : iter 206 24120082 = iter 206 217080737 := by
  decide +kernel
/-- Cell 5 at j = 1308: u = 3 + 1308*64 = 83715, B = 48219922, arrivals 151/97. -/
theorem cell5_arrivals :
    iter 151 48219922 = 1 ∧ iter 97 433979297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48219922 ↔ P 433979297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 48219922 = iter 150 433979297 := by
  decide +kernel
/-- Cell 6 at j = 1308: u = 99 + 1308*128 = 167523, B = 96493330, arrivals 171/117. -/
theorem cell6_arrivals :
    iter 171 96493330 = 1 ∧ iter 117 868439969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96493330 ↔ P 868439969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 96493330 = iter 170 868439969 := by
  decide +kernel
/-- Cell 7 at j = 1308: u = 35 + 1308*256 = 334883, B = 192892690, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 192892690 = 1 ∧ iter 172 1736034209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192892690 ↔ P 1736034209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 19311050. -/
theorem cell7_meet : iter 16 192892690 = iter 16 1736034209 := by
  decide +kernel
/-- Cell 8 at j = 1308: u = 419 + 1308*512 = 670115, B = 385986322, arrivals 135/97. -/
theorem cell8_arrivals :
    iter 135 385986322 = 1 ∧ iter 97 3473876897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385986322 ↔ P 3473876897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 134, value 2. -/
theorem cell8_meet : iter 134 385986322 = iter 134 3473876897 := by
  decide +kernel
/-- Cell 9 at j = 1308: u = 675 + 1308*1024 = 1340067, B = 771878674, arrivals 212/101. -/
theorem cell9_arrivals :
    iter 212 771878674 = 1 ∧ iter 101 6946908065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771878674 ↔ P 6946908065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 771878674 ≠ iter k 6946908065 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1308: u = 163 + 1308*2048 = 2678947, B = 1543073554, arrivals 148/137. -/
theorem cell10_arrivals :
    iter 148 1543073554 = 1 ∧ iter 137 13887661985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1543073554 ↔ P 13887661985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1543073554 ≠ iter k 13887661985 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1308: u = 1187 + 1308*4096 = 5358755, B = 3086642962, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 3086642962 = 1 ∧ iter 119 27779786657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3086642962 ↔ P 27779786657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 4894202. -/
theorem cell11_meet : iter 41 3086642962 = iter 41 27779786657 := by
  decide +kernel
/-- Cell 12 at j = 1308: u = 7331 + 1308*8192 = 10722467, B = 6176141074, arrivals 131/139. -/
theorem cell12_arrivals :
    iter 131 6176141074 = 1 ∧ iter 139 55585269665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6176141074 ↔ P 55585269665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 6176141074 = iter 138 55585269665 := by
  decide +kernel
/-- Cell 13 at j = 1308: u = 3235 + 1308*16384 = 21433507, B = 12345700114, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 12345700114 = 1 ∧ iter 162 111111301025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12345700114 ↔ P 111111301025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 95681. -/
theorem cell13_meet : iter 120 12345700114 = iter 120 111111301025 := by
  decide +kernel
/-- Cell 14 at j = 1308: u = 11427 + 1308*32768 = 42871971, B = 24694255378, arrivals 141/122. -/
theorem cell14_arrivals :
    iter 141 24694255378 = 1 ∧ iter 122 222248298401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24694255378 ↔ P 222248298401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24694255378 ≠ iter k 222248298401 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1308: u = 27811 + 1308*131072 = 171469987, B = 98766712594, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 98766712594 = 1 ∧ iter 143 888900413345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98766712594 ↔ P 888900413345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 835227146. -/
theorem cell16_meet : iter 37 98766712594 = iter 37 888900413345 := by
  decide +kernel
/-- Cell 17 at j = 1308: u = 224419 + 1308*262144 = 343108771, B = 197630652178, arrivals 109/125. -/
theorem cell17_arrivals :
    iter 109 197630652178 = 1 ∧ iter 125 1778675869601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197630652178 ↔ P 1778675869601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 2. -/
theorem cell17_meet : iter 124 197630652178 = iter 124 1778675869601 := by
  decide +kernel
/-- Cell 18 at j = 1308: u = 93347 + 1308*524288 = 685862051, B = 395056541458, arrivals 126/167. -/
theorem cell18_arrivals :
    iter 126 395056541458 = 1 ∧ iter 167 3555508873121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395056541458 ↔ P 3555508873121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 395056541458 ≠ iter k 3555508873121 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1308: u = 409824419 + 1308*452984832 = 592913984675, B = 341518455172882, arrivals 337/337. -/
theorem cell28_arrivals :
    iter 337 341518455172882 = 1 ∧ iter 337 3073666096555937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341518455172882 ↔ P 3073666096555937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 64251869822. -/
theorem cell28_meet : iter 52 341518455172882 = iter 52 3073666096555937 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1308: [0, 1, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1506898 ≠ iter k 13562081 ∧
    iter k 3014290 ≠ iter k 27128609 ∧
    iter k 771878674 ≠ iter k 6946908065 ∧
    iter k 1543073554 ≠ iter k 13887661985 ∧
    iter k 24694255378 ≠ iter k 222248298401 ∧
    iter k 395056541458 ≠ iter k 3555508873121 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1308
