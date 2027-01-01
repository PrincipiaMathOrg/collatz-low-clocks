set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3487.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3487, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3487 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3487.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3487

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










/-- Cell 0 at j = 3487: u = 0 + 3487*2 = 6974, B = 4017106, arrivals 168/79. -/
theorem cell0_arrivals :
    iter 168 4017106 = 1 ∧ iter 79 36153953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4017106 ↔ P 36153953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4017106 ≠ iter k 36153953 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3487: u = 1 + 3487*4 = 13949, B = 8034706, arrivals 93/112. -/
theorem cell1_arrivals :
    iter 93 8034706 = 1 ∧ iter 112 72312353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8034706 ↔ P 72312353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8034706 ≠ iter k 72312353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3487: u = 7 + 3487*8 = 27903, B = 16072210, arrivals 170/132. -/
theorem cell2_arrivals :
    iter 170 16072210 = 1 ∧ iter 132 144649889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16072210 ↔ P 144649889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 16072210 = iter 169 144649889 := by
  decide +kernel
/-- Cell 3 at j = 3487: u = 11 + 3487*16 = 55803, B = 32142610, arrivals 171/171. -/
theorem cell3_arrivals :
    iter 171 32142610 = 1 ∧ iter 171 289283489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32142610 ↔ P 289283489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 389. -/
theorem cell3_meet : iter 94 32142610 = iter 94 289283489 := by
  decide +kernel
/-- Cell 4 at j = 3487: u = 19 + 3487*32 = 111603, B = 64283410, arrivals 172/210. -/
theorem cell4_arrivals :
    iter 172 64283410 = 1 ∧ iter 210 578550689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64283410 ↔ P 578550689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 64283410 = iter 209 578550689 := by
  decide +kernel
/-- Cell 5 at j = 3487: u = 3 + 3487*64 = 223171, B = 128546578, arrivals 135/173. -/
theorem cell5_arrivals :
    iter 135 128546578 = 1 ∧ iter 173 1156919201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128546578 ↔ P 1156919201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 128546578 = iter 172 1156919201 := by
  decide +kernel
/-- Cell 6 at j = 3487: u = 99 + 3487*128 = 446435, B = 257146642, arrivals 258/98. -/
theorem cell6_arrivals :
    iter 258 257146642 = 1 ∧ iter 98 2314319777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257146642 ↔ P 2314319777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 257, value 2. -/
theorem cell6_meet : iter 257 257146642 = iter 257 2314319777 := by
  decide +kernel
/-- Cell 7 at j = 3487: u = 35 + 3487*256 = 892707, B = 514199314, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 514199314 = 1 ∧ iter 156 4627793825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514199314 ↔ P 4627793825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 115825484. -/
theorem cell7_meet : iter 18 514199314 = iter 18 4627793825 := by
  decide +kernel
/-- Cell 8 at j = 3487: u = 419 + 3487*512 = 1785763, B = 1028599570, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1028599570 = 1 ∧ iter 119 9257396129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028599570 ↔ P 9257396129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 4581884. -/
theorem cell8_meet : iter 30 1028599570 = iter 30 9257396129 := by
  decide +kernel
/-- Cell 9 at j = 3487: u = 675 + 3487*1024 = 3571363, B = 2057105170, arrivals 74/177. -/
theorem cell9_arrivals :
    iter 74 2057105170 = 1 ∧ iter 177 18513946529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2057105170 ↔ P 18513946529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2057105170 ≠ iter k 18513946529 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3487: u = 163 + 3487*2048 = 7141539, B = 4113526546, arrivals 178/159. -/
theorem cell10_arrivals :
    iter 178 4113526546 = 1 ∧ iter 159 37021738913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4113526546 ↔ P 37021738913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4113526546 ≠ iter k 37021738913 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3487: u = 1187 + 3487*4096 = 14283939, B = 8227548946, arrivals 90/179. -/
theorem cell11_arrivals :
    iter 90 8227548946 = 1 ∧ iter 179 74047940513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8227548946 ↔ P 74047940513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8227548946 ≠ iter k 74047940513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3487: u = 7331 + 3487*8192 = 28572835, B = 16457953042, arrivals 104/237. -/
theorem cell12_arrivals :
    iter 104 16457953042 = 1 ∧ iter 237 148121577377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16457953042 ↔ P 148121577377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16457953042 ≠ iter k 148121577377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3487: u = 3235 + 3487*16384 = 57134243, B = 32909324050, arrivals 181/124. -/
theorem cell13_arrivals :
    iter 181 32909324050 = 1 ∧ iter 124 296183916449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32909324050 ↔ P 296183916449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32909324050 ≠ iter k 296183916449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3487: u = 11427 + 3487*32768 = 114273443, B = 65821503250, arrivals 201/304. -/
theorem cell14_arrivals :
    iter 201 65821503250 = 1 ∧ iter 304 592393529249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65821503250 ↔ P 592393529249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65821503250 ≠ iter k 592393529249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3487: u = 27811 + 3487*131072 = 457075875, B = 263275704082, arrivals 184/146. -/
theorem cell16_arrivals :
    iter 184 263275704082 = 1 ∧ iter 146 2369481336737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263275704082 ↔ P 2369481336737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 263275704082 = iter 183 2369481336737 := by
  decide +kernel
/-- Cell 17 at j = 3487: u = 224419 + 3487*262144 = 914320547, B = 526648635154, arrivals 82/185. -/
theorem cell17_arrivals :
    iter 82 526648635154 = 1 ∧ iter 185 4739837716385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526648635154 ↔ P 4739837716385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 526648635154 ≠ iter k 4739837716385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3487: u = 93347 + 3487*524288 = 1828285603, B = 1053092507410, arrivals 197/186. -/
theorem cell18_arrivals :
    iter 197 1053092507410 = 1 ∧ iter 186 9477832566689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053092507410 ↔ P 9477832566689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1053092507410 ≠ iter k 9477832566689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3487: u = 409824419 + 3487*452984832 = 1579967933603, B = 910061529755410, arrivals 267/229. -/
theorem cell28_arrivals :
    iter 267 910061529755410 = 1 ∧ iter 229 8190553767798689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910061529755410 ↔ P 8190553767798689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 910061529755410 = iter 266 8190553767798689 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3487: [0, 1, 9, 10, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4017106 ≠ iter k 36153953 ∧
    iter k 8034706 ≠ iter k 72312353 ∧
    iter k 2057105170 ≠ iter k 18513946529 ∧
    iter k 4113526546 ≠ iter k 37021738913 ∧
    iter k 8227548946 ≠ iter k 74047940513 ∧
    iter k 16457953042 ≠ iter k 148121577377 ∧
    iter k 32909324050 ≠ iter k 296183916449 ∧
    iter k 65821503250 ≠ iter k 592393529249 ∧
    iter k 526648635154 ≠ iter k 4739837716385 ∧
    iter k 1053092507410 ≠ iter k 9477832566689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3487
