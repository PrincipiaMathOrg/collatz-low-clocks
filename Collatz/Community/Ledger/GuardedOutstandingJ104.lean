set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 104.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 104, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 104 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 104.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ104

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










/-- Cell 0 at j = 104: u = 0 + 104*2 = 208, B = 119890, arrivals 131/82. -/
theorem cell0_arrivals :
    iter 131 119890 = 1 ∧ iter 82 1079009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119890 ↔ P 1079009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 119890 ≠ iter k 1079009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 104: u = 1 + 104*4 = 417, B = 240274, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 240274 = 1 ∧ iter 110 2162465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240274 ↔ P 2162465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 20297. -/
theorem cell1_meet : iter 21 240274 = iter 21 2162465 := by
  decide +kernel
/-- Cell 2 at j = 104: u = 7 + 104*8 = 839, B = 483346, arrivals 65/122. -/
theorem cell2_arrivals :
    iter 65 483346 = 1 ∧ iter 122 4350113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483346 ↔ P 4350113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 483346 ≠ iter k 4350113 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 104: u = 11 + 104*16 = 1675, B = 964882, arrivals 120/150. -/
theorem cell3_arrivals :
    iter 120 964882 = 1 ∧ iter 150 8683937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964882 ↔ P 8683937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 964882 = iter 149 8683937 := by
  decide +kernel
/-- Cell 4 at j = 104: u = 19 + 104*32 = 3347, B = 1927954, arrivals 148/243. -/
theorem cell4_arrivals :
    iter 148 1927954 = 1 ∧ iter 243 17351585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927954 ↔ P 17351585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1927954 ≠ iter k 17351585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 104: u = 3 + 104*64 = 6659, B = 3835666, arrivals 179/179. -/
theorem cell5_arrivals :
    iter 179 3835666 = 1 ∧ iter 179 34520993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3835666 ↔ P 34520993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 90, value 2225. -/
theorem cell5_meet : iter 90 3835666 = iter 90 34520993 := by
  decide +kernel
/-- Cell 6 at j = 104: u = 99 + 104*128 = 13411, B = 7724818, arrivals 115/134. -/
theorem cell6_arrivals :
    iter 115 7724818 = 1 ∧ iter 134 69523361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7724818 ↔ P 69523361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 7724818 ≠ iter k 69523361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 104: u = 35 + 104*256 = 26659, B = 15355666, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 15355666 = 1 ∧ iter 78 138200993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15355666 ↔ P 138200993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1537301. -/
theorem cell7_meet : iter 16 15355666 = iter 16 138200993 := by
  decide +kernel
/-- Cell 8 at j = 104: u = 419 + 104*512 = 53667, B = 30912274, arrivals 87/87. -/
theorem cell8_arrivals :
    iter 87 30912274 = 1 ∧ iter 87 278210465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30912274 ↔ P 278210465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 2321039. -/
theorem cell8_meet : iter 18 30912274 = iter 18 278210465 := by
  decide +kernel
/-- Cell 9 at j = 104: u = 675 + 104*1024 = 107171, B = 61730578, arrivals 91/56. -/
theorem cell9_arrivals :
    iter 91 61730578 = 1 ∧ iter 56 555575201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61730578 ↔ P 555575201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 61730578 ≠ iter k 555575201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 104: u = 163 + 104*2048 = 213155, B = 122777362, arrivals 62/276. -/
theorem cell10_arrivals :
    iter 62 122777362 = 1 ∧ iter 276 1104996257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122777362 ↔ P 1104996257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 275, value 2. -/
theorem cell10_meet : iter 275 122777362 = iter 275 1104996257 := by
  decide +kernel
/-- Cell 11 at j = 104: u = 1187 + 104*4096 = 427171, B = 246050578, arrivals 142/142. -/
theorem cell11_arrivals :
    iter 142 246050578 = 1 ∧ iter 142 2214455201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246050578 ↔ P 2214455201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 66, value 55613. -/
theorem cell11_meet : iter 66 246050578 = iter 66 2214455201 := by
  decide +kernel
/-- Cell 12 at j = 104: u = 7331 + 104*8192 = 859299, B = 494956306, arrivals 140/194. -/
theorem cell12_arrivals :
    iter 140 494956306 = 1 ∧ iter 194 4454606753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494956306 ↔ P 4454606753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 494956306 = iter 193 4454606753 := by
  decide +kernel
/-- Cell 13 at j = 104: u = 3235 + 104*16384 = 1707171, B = 983330578, arrivals 130/103. -/
theorem cell13_arrivals :
    iter 130 983330578 = 1 ∧ iter 103 8849975201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983330578 ↔ P 8849975201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 983330578 ≠ iter k 8849975201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 104: u = 11427 + 104*32768 = 3419299, B = 1969516306, arrivals 150/150. -/
theorem cell14_arrivals :
    iter 150 1969516306 = 1 ∧ iter 150 17725646753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1969516306 ↔ P 17725646753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 4386593. -/
theorem cell14_meet : iter 31 1969516306 = iter 31 17725646753 := by
  decide +kernel
/-- Cell 16 at j = 104: u = 27811 + 104*131072 = 13659299, B = 7867756306, arrivals 152/163. -/
theorem cell16_arrivals :
    iter 152 7867756306 = 1 ∧ iter 163 70809806753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7867756306 ↔ P 70809806753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 7867756306 ≠ iter k 70809806753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 104: u = 224419 + 104*262144 = 27487395, B = 15832739602, arrivals 153/180. -/
theorem cell17_arrivals :
    iter 153 15832739602 = 1 ∧ iter 180 142494656417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15832739602 ↔ P 142494656417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 15832739602 ≠ iter k 142494656417 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 104: u = 93347 + 104*524288 = 54619299, B = 31460716306, arrivals 192/108. -/
theorem cell18_arrivals :
    iter 192 31460716306 = 1 ∧ iter 108 283146446753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31460716306 ↔ P 283146446753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 31460716306 = iter 191 283146446753 := by
  decide +kernel
/-- Cell 28 at j = 104: u = 409824419 + 104*452984832 = 47520246947, B = 27371662241554, arrivals 216/205. -/
theorem cell28_arrivals :
    iter 216 27371662241554 = 1 ∧ iter 205 246344960173985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27371662241554 ↔ P 246344960173985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 27371662241554 ≠ iter k 246344960173985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 104: [0, 2, 4, 6, 9, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 119890 ≠ iter k 1079009 ∧
    iter k 483346 ≠ iter k 4350113 ∧
    iter k 1927954 ≠ iter k 17351585 ∧
    iter k 7724818 ≠ iter k 69523361 ∧
    iter k 61730578 ≠ iter k 555575201 ∧
    iter k 983330578 ≠ iter k 8849975201 ∧
    iter k 7867756306 ≠ iter k 70809806753 ∧
    iter k 15832739602 ≠ iter k 142494656417 ∧
    iter k 27371662241554 ≠ iter k 246344960173985 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ104
