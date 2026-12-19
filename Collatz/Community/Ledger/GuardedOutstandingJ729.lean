set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 729.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 729, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 729 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 729.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ729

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










/-- Cell 0 at j = 729: u = 0 + 729*2 = 1458, B = 839890, arrivals 134/115. -/
theorem cell0_arrivals :
    iter 134 839890 = 1 ∧ iter 115 7559009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839890 ↔ P 7559009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 839890 ≠ iter k 7559009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 729: u = 1 + 729*4 = 2917, B = 1680274, arrivals 43/181. -/
theorem cell1_arrivals :
    iter 43 1680274 = 1 ∧ iter 181 15122465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1680274 ↔ P 15122465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 180, value 2. -/
theorem cell1_meet : iter 180 1680274 = iter 180 15122465 := by
  decide +kernel
/-- Cell 2 at j = 729: u = 7 + 729*8 = 5839, B = 3363346, arrivals 136/106. -/
theorem cell2_arrivals :
    iter 136 3363346 = 1 ∧ iter 106 30270113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3363346 ↔ P 30270113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 135, value 2. -/
theorem cell2_meet : iter 135 3363346 = iter 135 30270113 := by
  decide +kernel
/-- Cell 3 at j = 729: u = 11 + 729*16 = 11675, B = 6724882, arrivals 229/183. -/
theorem cell3_arrivals :
    iter 229 6724882 = 1 ∧ iter 183 60523937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6724882 ↔ P 60523937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 228, value 2. -/
theorem cell3_meet : iter 228 6724882 = iter 228 60523937 := by
  decide +kernel
/-- Cell 4 at j = 729: u = 19 + 729*32 = 23347, B = 13447954, arrivals 222/222. -/
theorem cell4_arrivals :
    iter 222 13447954 = 1 ∧ iter 222 121031585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13447954 ↔ P 121031585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 561512. -/
theorem cell4_meet : iter 87 13447954 = iter 87 121031585 := by
  decide +kernel
/-- Cell 5 at j = 729: u = 3 + 729*64 = 46659, B = 26875666, arrivals 147/101. -/
theorem cell5_arrivals :
    iter 147 26875666 = 1 ∧ iter 101 241880993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26875666 ↔ P 241880993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 26875666 = iter 146 241880993 := by
  decide +kernel
/-- Cell 6 at j = 729: u = 99 + 729*128 = 93411, B = 53804818, arrivals 83/167. -/
theorem cell6_arrivals :
    iter 83 53804818 = 1 ∧ iter 167 484243361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53804818 ↔ P 484243361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 166, value 2. -/
theorem cell6_meet : iter 166 53804818 = iter 166 484243361 := by
  decide +kernel
/-- Cell 7 at j = 729: u = 35 + 729*256 = 186659, B = 107515666, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 107515666 = 1 ∧ iter 111 967640993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107515666 ↔ P 967640993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 16145561. -/
theorem cell7_meet : iter 17 107515666 = iter 17 967640993 := by
  decide +kernel
/-- Cell 8 at j = 729: u = 419 + 729*512 = 373667, B = 215232274, arrivals 169/96. -/
theorem cell8_arrivals :
    iter 169 215232274 = 1 ∧ iter 96 1937090465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215232274 ↔ P 1937090465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 215232274 ≠ iter k 1937090465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 729: u = 675 + 729*1024 = 747171, B = 430370578, arrivals 143/170. -/
theorem cell9_arrivals :
    iter 143 430370578 = 1 ∧ iter 170 3873335201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430370578 ↔ P 3873335201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 430370578 ≠ iter k 3873335201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 729: u = 163 + 729*2048 = 1493155, B = 860057362, arrivals 171/166. -/
theorem cell10_arrivals :
    iter 171 860057362 = 1 ∧ iter 166 7740516257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860057362 ↔ P 7740516257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 860057362 ≠ iter k 7740516257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 729: u = 1187 + 729*4096 = 2987171, B = 1720610578, arrivals 153/153. -/
theorem cell11_arrivals :
    iter 153 1720610578 = 1 ∧ iter 153 15485495201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1720610578 ↔ P 15485495201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 91973252. -/
theorem cell11_meet : iter 28 1720610578 = iter 28 15485495201 := by
  decide +kernel
/-- Cell 12 at j = 729: u = 7331 + 729*8192 = 5979299, B = 3444076306, arrivals 173/127. -/
theorem cell12_arrivals :
    iter 173 3444076306 = 1 ∧ iter 127 30996686753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3444076306 ↔ P 30996686753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 172, value 2. -/
theorem cell12_meet : iter 172 3444076306 = iter 172 30996686753 := by
  decide +kernel
/-- Cell 13 at j = 729: u = 3235 + 729*16384 = 11947171, B = 6881570578, arrivals 120/155. -/
theorem cell13_arrivals :
    iter 120 6881570578 = 1 ∧ iter 155 61934135201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6881570578 ↔ P 61934135201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6881570578 ≠ iter k 61934135201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 729: u = 11427 + 729*32768 = 23899299, B = 13765996306, arrivals 110/175. -/
theorem cell14_arrivals :
    iter 110 13765996306 = 1 ∧ iter 175 123893966753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13765996306 ↔ P 123893966753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13765996306 ≠ iter k 123893966753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 729: u = 27811 + 729*131072 = 95579299, B = 55053676306, arrivals 253/196. -/
theorem cell16_arrivals :
    iter 253 55053676306 = 1 ∧ iter 196 495483086753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55053676306 ↔ P 495483086753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 55053676306 ≠ iter k 495483086753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 729: u = 224419 + 729*262144 = 191327395, B = 110204579602, arrivals 346/216. -/
theorem cell17_arrivals :
    iter 346 110204579602 = 1 ∧ iter 216 991841216417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110204579602 ↔ P 991841216417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 345, value 2. -/
theorem cell17_meet : iter 345 110204579602 = iter 345 991841216417 := by
  decide +kernel
/-- Cell 18 at j = 729: u = 93347 + 729*524288 = 382299299, B = 220204396306, arrivals 152/152. -/
theorem cell18_arrivals :
    iter 152 220204396306 = 1 ∧ iter 152 1981839566753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220204396306 ↔ P 1981839566753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 2332982. -/
theorem cell18_meet : iter 72 220204396306 = iter 72 1981839566753 := by
  decide +kernel
/-- Cell 28 at j = 729: u = 409824419 + 729*452984832 = 330635766947, B = 190446201761554, arrivals 222/222. -/
theorem cell28_arrivals :
    iter 222 190446201761554 = 1 ∧ iter 222 1714015815853985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190446201761554 ↔ P 1714015815853985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 39765943622. -/
theorem cell28_meet : iter 36 190446201761554 = iter 36 1714015815853985 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 729: [0, 8, 9, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 839890 ≠ iter k 7559009 ∧
    iter k 215232274 ≠ iter k 1937090465 ∧
    iter k 430370578 ≠ iter k 3873335201 ∧
    iter k 860057362 ≠ iter k 7740516257 ∧
    iter k 6881570578 ≠ iter k 61934135201 ∧
    iter k 13765996306 ≠ iter k 123893966753 ∧
    iter k 55053676306 ≠ iter k 495483086753 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ729
