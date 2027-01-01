set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1782.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1782, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1782 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1782.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1782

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










/-- Cell 0 at j = 1782: u = 0 + 1782*2 = 3564, B = 2052946, arrivals 148/148. -/
theorem cell0_arrivals :
    iter 148 2052946 = 1 ∧ iter 148 18476513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2052946 ↔ P 18476513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 52, value 31286. -/
theorem cell0_meet : iter 52 2052946 = iter 52 18476513 := by
  decide +kernel
/-- Cell 1 at j = 1782: u = 1 + 1782*4 = 7129, B = 4106386, arrivals 149/149. -/
theorem cell1_arrivals :
    iter 149 4106386 = 1 ∧ iter 149 36957473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4106386 ↔ P 36957473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 780455. -/
theorem cell1_meet : iter 23 4106386 = iter 23 36957473 := by
  decide +kernel
/-- Cell 2 at j = 1782: u = 7 + 1782*8 = 14263, B = 8215570, arrivals 150/126. -/
theorem cell2_arrivals :
    iter 150 8215570 = 1 ∧ iter 126 73940129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8215570 ↔ P 73940129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8215570 = iter 149 73940129 := by
  decide +kernel
/-- Cell 3 at j = 1782: u = 11 + 1782*16 = 28523, B = 16429330, arrivals 143/113. -/
theorem cell3_arrivals :
    iter 143 16429330 = 1 ∧ iter 113 147863969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16429330 ↔ P 147863969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 16429330 = iter 142 147863969 := by
  decide +kernel
/-- Cell 4 at j = 1782: u = 19 + 1782*32 = 57043, B = 32856850, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 32856850 = 1 ∧ iter 79 295711649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32856850 ↔ P 295711649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 15437. -/
theorem cell4_meet : iter 38 32856850 = iter 38 295711649 := by
  decide +kernel
/-- Cell 5 at j = 1782: u = 3 + 1782*64 = 114051, B = 65693458, arrivals 153/126. -/
theorem cell5_arrivals :
    iter 153 65693458 = 1 ∧ iter 126 591241121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65693458 ↔ P 591241121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 65693458 ≠ iter k 591241121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1782: u = 99 + 1782*128 = 228195, B = 131440402, arrivals 219/219. -/
theorem cell6_arrivals :
    iter 219 131440402 = 1 ∧ iter 219 1182963617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131440402 ↔ P 1182963617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 4220363. -/
theorem cell6_meet : iter 43 131440402 = iter 43 1182963617 := by
  decide +kernel
/-- Cell 7 at j = 1782: u = 35 + 1782*256 = 456227, B = 262786834, arrivals 155/147. -/
theorem cell7_arrivals :
    iter 155 262786834 = 1 ∧ iter 147 2365081505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262786834 ↔ P 2365081505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 262786834 = iter 154 2365081505 := by
  decide +kernel
/-- Cell 8 at j = 1782: u = 419 + 1782*512 = 912803, B = 525774610, arrivals 156/156. -/
theorem cell8_arrivals :
    iter 156 525774610 = 1 ∧ iter 156 4731971489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525774610 ↔ P 4731971489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 12490967. -/
theorem cell8_meet : iter 26 525774610 = iter 26 4731971489 := by
  decide +kernel
/-- Cell 9 at j = 1782: u = 675 + 1782*1024 = 1825443, B = 1051455250, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 1051455250 = 1 ∧ iter 133 9463097249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051455250 ↔ P 9463097249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 16880339. -/
theorem cell9_meet : iter 44 1051455250 = iter 44 9463097249 := by
  decide +kernel
/-- Cell 10 at j = 1782: u = 163 + 1782*2048 = 3649699, B = 2102226706, arrivals 101/150. -/
theorem cell10_arrivals :
    iter 101 2102226706 = 1 ∧ iter 150 18920040353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2102226706 ↔ P 18920040353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2102226706 ≠ iter k 18920040353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1782: u = 1187 + 1782*4096 = 7300259, B = 4204949266, arrivals 186/186. -/
theorem cell11_arrivals :
    iter 186 4204949266 = 1 ∧ iter 186 37844543393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4204949266 ↔ P 37844543393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 12657629. -/
theorem cell11_meet : iter 48 4204949266 = iter 48 37844543393 := by
  decide +kernel
/-- Cell 12 at j = 1782: u = 7331 + 1782*8192 = 14605475, B = 8412753682, arrivals 122/122. -/
theorem cell12_arrivals :
    iter 122 8412753682 = 1 ∧ iter 122 75714783137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8412753682 ↔ P 75714783137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 1976195. -/
theorem cell12_meet : iter 39 8412753682 = iter 39 75714783137 := by
  decide +kernel
/-- Cell 13 at j = 1782: u = 3235 + 1782*16384 = 29199523, B = 16818925330, arrivals 123/329. -/
theorem cell13_arrivals :
    iter 123 16818925330 = 1 ∧ iter 329 151370327969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16818925330 ↔ P 151370327969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 328, value 2. -/
theorem cell13_meet : iter 328 16818925330 = iter 328 151370327969 := by
  decide +kernel
/-- Cell 14 at j = 1782: u = 11427 + 1782*32768 = 58404003, B = 33640705810, arrivals 127/189. -/
theorem cell14_arrivals :
    iter 127 33640705810 = 1 ∧ iter 189 302766352289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33640705810 ↔ P 302766352289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 33640705810 = iter 188 302766352289 := by
  decide +kernel
/-- Cell 16 at j = 1782: u = 27811 + 1782*131072 = 233598115, B = 134552514322, arrivals 126/237. -/
theorem cell16_arrivals :
    iter 126 134552514322 = 1 ∧ iter 237 1210972628897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134552514322 ↔ P 1210972628897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 134552514322 ≠ iter k 1210972628897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1782: u = 224419 + 1782*262144 = 467365027, B = 269202255634, arrivals 173/157. -/
theorem cell17_arrivals :
    iter 173 269202255634 = 1 ∧ iter 157 2422820300705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269202255634 ↔ P 2422820300705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 172, value 2. -/
theorem cell17_meet : iter 172 269202255634 = iter 172 2422820300705 := by
  decide +kernel
/-- Cell 18 at j = 1782: u = 93347 + 1782*524288 = 934374563, B = 538199748370, arrivals 231/158. -/
theorem cell18_arrivals :
    iter 231 538199748370 = 1 ∧ iter 158 4843797735329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538199748370 ↔ P 4843797735329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 538199748370 ≠ iter k 4843797735329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1782: u = 409824419 + 1782*452984832 = 807628795043, B = 465194185944850, arrivals 198/201. -/
theorem cell28_arrivals :
    iter 198 465194185944850 = 1 ∧ iter 201 4186747673503649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465194185944850 ↔ P 4186747673503649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 465194185944850 ≠ iter k 4186747673503649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1782: [5, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 65693458 ≠ iter k 591241121 ∧
    iter k 2102226706 ≠ iter k 18920040353 ∧
    iter k 134552514322 ≠ iter k 1210972628897 ∧
    iter k 538199748370 ≠ iter k 4843797735329 ∧
    iter k 465194185944850 ≠ iter k 4186747673503649 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1782
