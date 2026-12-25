set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1554.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1554, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1554 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1554.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1554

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










/-- Cell 0 at j = 1554: u = 0 + 1554*2 = 3108, B = 1790290, arrivals 94/94. -/
theorem cell0_arrivals :
    iter 94 1790290 = 1 ∧ iter 94 16112609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1790290 ↔ P 16112609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 46, value 21557. -/
theorem cell0_meet : iter 46 1790290 = iter 46 16112609 := by
  decide +kernel
/-- Cell 1 at j = 1554: u = 1 + 1554*4 = 6217, B = 3581074, arrivals 125/98. -/
theorem cell1_arrivals :
    iter 125 3581074 = 1 ∧ iter 98 32229665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3581074 ↔ P 32229665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3581074 ≠ iter k 32229665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1554: u = 7 + 1554*8 = 12439, B = 7164946, arrivals 134/145. -/
theorem cell2_arrivals :
    iter 134 7164946 = 1 ∧ iter 145 64484513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7164946 ↔ P 64484513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7164946 ≠ iter k 64484513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1554: u = 11 + 1554*16 = 24875, B = 14328082, arrivals 146/146. -/
theorem cell3_arrivals :
    iter 146 14328082 = 1 ∧ iter 146 128952737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14328082 ↔ P 128952737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 4595348. -/
theorem cell3_meet : iter 27 14328082 = iter 27 128952737 := by
  decide +kernel
/-- Cell 4 at j = 1554: u = 19 + 1554*32 = 49747, B = 28654354, arrivals 52/174. -/
theorem cell4_arrivals :
    iter 52 28654354 = 1 ∧ iter 174 257889185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28654354 ↔ P 257889185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 173, value 2. -/
theorem cell4_meet : iter 173 28654354 = iter 173 257889185 := by
  decide +kernel
/-- Cell 5 at j = 1554: u = 3 + 1554*64 = 99459, B = 57288466, arrivals 129/137. -/
theorem cell5_arrivals :
    iter 129 57288466 = 1 ∧ iter 137 515596193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57288466 ↔ P 515596193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 57288466 = iter 136 515596193 := by
  decide +kernel
/-- Cell 6 at j = 1554: u = 99 + 1554*128 = 199011, B = 114630418, arrivals 149/122. -/
theorem cell6_arrivals :
    iter 149 114630418 = 1 ∧ iter 122 1031673761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114630418 ↔ P 1031673761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 114630418 ≠ iter k 1031673761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1554: u = 35 + 1554*256 = 397859, B = 229166866, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 229166866 = 1 ∧ iter 150 2062501793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229166866 ↔ P 2062501793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 71777. -/
theorem cell7_meet : iter 37 229166866 = iter 37 2062501793 := by
  decide +kernel
/-- Cell 8 at j = 1554: u = 419 + 1554*512 = 796067, B = 458534674, arrivals 140/140. -/
theorem cell8_arrivals :
    iter 140 458534674 = 1 ∧ iter 140 4126812065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458534674 ↔ P 4126812065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 77465099. -/
theorem cell8_meet : iter 20 458534674 = iter 20 4126812065 := by
  decide +kernel
/-- Cell 9 at j = 1554: u = 675 + 1554*1024 = 1591971, B = 916975378, arrivals 141/152. -/
theorem cell9_arrivals :
    iter 141 916975378 = 1 ∧ iter 152 8252778401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916975378 ↔ P 8252778401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 916975378 ≠ iter k 8252778401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1554: u = 163 + 1554*2048 = 3182755, B = 1833266962, arrivals 80/142. -/
theorem cell10_arrivals :
    iter 80 1833266962 = 1 ∧ iter 142 16499402657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1833266962 ↔ P 16499402657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1833266962 = iter 141 16499402657 := by
  decide +kernel
/-- Cell 11 at j = 1554: u = 1187 + 1554*4096 = 6366371, B = 3667029778, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3667029778 = 1 ∧ iter 143 33003268001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3667029778 ↔ P 33003268001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 109145. -/
theorem cell11_meet : iter 61 3667029778 = iter 61 33003268001 := by
  decide +kernel
/-- Cell 12 at j = 1554: u = 7331 + 1554*8192 = 12737699, B = 7336914706, arrivals 106/144. -/
theorem cell12_arrivals :
    iter 106 7336914706 = 1 ∧ iter 144 66032232353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7336914706 ↔ P 66032232353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 143, value 2. -/
theorem cell12_meet : iter 143 7336914706 = iter 143 66032232353 := by
  decide +kernel
/-- Cell 13 at j = 1554: u = 3235 + 1554*16384 = 25463971, B = 14667247378, arrivals 118/164. -/
theorem cell13_arrivals :
    iter 118 14667247378 = 1 ∧ iter 164 132005226401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14667247378 ↔ P 132005226401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 2. -/
theorem cell13_meet : iter 163 14667247378 = iter 163 132005226401 := by
  decide +kernel
/-- Cell 14 at j = 1554: u = 11427 + 1554*32768 = 50932899, B = 29337349906, arrivals 146/184. -/
theorem cell14_arrivals :
    iter 146 29337349906 = 1 ∧ iter 184 264036149153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29337349906 ↔ P 264036149153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 29337349906 = iter 183 264036149153 := by
  decide +kernel
/-- Cell 16 at j = 1554: u = 27811 + 1554*131072 = 203713699, B = 117339090706, arrivals 159/159. -/
theorem cell16_arrivals :
    iter 159 117339090706 = 1 ∧ iter 159 1056051816353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117339090706 ↔ P 1056051816353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 1460. -/
theorem cell16_meet : iter 96 117339090706 = iter 96 1056051816353 := by
  decide +kernel
/-- Cell 17 at j = 1554: u = 224419 + 1554*262144 = 407596195, B = 234775408402, arrivals 84/198. -/
theorem cell17_arrivals :
    iter 84 234775408402 = 1 ∧ iter 198 2112978675617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234775408402 ↔ P 2112978675617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 234775408402 = iter 197 2112978675617 := by
  decide +kernel
/-- Cell 18 at j = 1554: u = 93347 + 1554*524288 = 814836899, B = 469346053906, arrivals 161/188. -/
theorem cell18_arrivals :
    iter 161 469346053906 = 1 ∧ iter 188 4224114485153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469346053906 ↔ P 4224114485153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 469346053906 ≠ iter k 4224114485153 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1554: u = 409824419 + 1554*452984832 = 704348253347, B = 405704593927954, arrivals 258/315. -/
theorem cell28_arrivals :
    iter 258 405704593927954 = 1 ∧ iter 315 3651341345351585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405704593927954 ↔ P 3651341345351585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 405704593927954 ≠ iter k 3651341345351585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1554: [1, 2, 6, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3581074 ≠ iter k 32229665 ∧
    iter k 7164946 ≠ iter k 64484513 ∧
    iter k 114630418 ≠ iter k 1031673761 ∧
    iter k 916975378 ≠ iter k 8252778401 ∧
    iter k 469346053906 ≠ iter k 4224114485153 ∧
    iter k 405704593927954 ≠ iter k 3651341345351585 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1554
