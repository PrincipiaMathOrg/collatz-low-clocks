set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1979.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1979, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1979 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1979.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1979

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










/-- Cell 0 at j = 1979: u = 0 + 1979*2 = 3958, B = 2279890, arrivals 56/91. -/
theorem cell0_arrivals :
    iter 56 2279890 = 1 ∧ iter 91 20519009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2279890 ↔ P 20519009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2279890 ≠ iter k 20519009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1979: u = 1 + 1979*4 = 7917, B = 4560274, arrivals 73/141. -/
theorem cell1_arrivals :
    iter 73 4560274 = 1 ∧ iter 141 41042465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4560274 ↔ P 41042465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 4560274 = iter 140 41042465 := by
  decide +kernel
/-- Cell 2 at j = 1979: u = 7 + 1979*8 = 15839, B = 9123346, arrivals 147/147. -/
theorem cell2_arrivals :
    iter 147 9123346 = 1 ∧ iter 147 82110113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9123346 ↔ P 82110113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 47. -/
theorem cell2_meet : iter 81 9123346 = iter 81 82110113 := by
  decide +kernel
/-- Cell 3 at j = 1979: u = 11 + 1979*16 = 31675, B = 18244882, arrivals 159/91. -/
theorem cell3_arrivals :
    iter 159 18244882 = 1 ∧ iter 91 164203937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18244882 ↔ P 164203937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 18244882 = iter 158 164203937 := by
  decide +kernel
/-- Cell 4 at j = 1979: u = 19 + 1979*32 = 63347, B = 36487954, arrivals 149/95. -/
theorem cell4_arrivals :
    iter 149 36487954 = 1 ∧ iter 95 328391585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36487954 ↔ P 328391585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 148, value 2. -/
theorem cell4_meet : iter 148 36487954 = iter 148 328391585 := by
  decide +kernel
/-- Cell 5 at j = 1979: u = 3 + 1979*64 = 126659, B = 72955666, arrivals 96/169. -/
theorem cell5_arrivals :
    iter 96 72955666 = 1 ∧ iter 169 656600993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72955666 ↔ P 656600993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72955666 ≠ iter k 656600993 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1979: u = 99 + 1979*128 = 253411, B = 145964818, arrivals 132/178. -/
theorem cell6_arrivals :
    iter 132 145964818 = 1 ∧ iter 178 1313683361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145964818 ↔ P 1313683361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 145964818 = iter 177 1313683361 := by
  decide +kernel
/-- Cell 7 at j = 1979: u = 35 + 1979*256 = 506659, B = 291835666, arrivals 255/133. -/
theorem cell7_arrivals :
    iter 255 291835666 = 1 ∧ iter 133 2626520993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291835666 ↔ P 2626520993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 254, value 2. -/
theorem cell7_meet : iter 254 291835666 = iter 254 2626520993 := by
  decide +kernel
/-- Cell 8 at j = 1979: u = 419 + 1979*512 = 1013667, B = 583872274, arrivals 164/264. -/
theorem cell8_arrivals :
    iter 164 583872274 = 1 ∧ iter 264 5254850465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583872274 ↔ P 5254850465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 263, value 2. -/
theorem cell8_meet : iter 263 583872274 = iter 263 5254850465 := by
  decide +kernel
/-- Cell 9 at j = 1979: u = 675 + 1979*1024 = 2027171, B = 1167650578, arrivals 154/181. -/
theorem cell9_arrivals :
    iter 154 1167650578 = 1 ∧ iter 181 10508855201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1167650578 ↔ P 10508855201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1167650578 ≠ iter k 10508855201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1979: u = 163 + 1979*2048 = 4053155, B = 2334617362, arrivals 166/101. -/
theorem cell10_arrivals :
    iter 166 2334617362 = 1 ∧ iter 101 21011556257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2334617362 ↔ P 21011556257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2334617362 ≠ iter k 21011556257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1979: u = 1187 + 1979*4096 = 8107171, B = 4669730578, arrivals 167/129. -/
theorem cell11_arrivals :
    iter 167 4669730578 = 1 ∧ iter 129 42027575201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4669730578 ↔ P 42027575201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4669730578 = iter 166 42027575201 := by
  decide +kernel
/-- Cell 12 at j = 1979: u = 7331 + 1979*8192 = 16219299, B = 9342316306, arrivals 168/152. -/
theorem cell12_arrivals :
    iter 168 9342316306 = 1 ∧ iter 152 84080846753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9342316306 ↔ P 84080846753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 9342316306 = iter 167 84080846753 := by
  decide +kernel
/-- Cell 13 at j = 1979: u = 3235 + 1979*16384 = 32427171, B = 18678050578, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 18678050578 = 1 ∧ iter 169 168102455201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18678050578 ↔ P 168102455201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 66636065. -/
theorem cell13_meet : iter 43 18678050578 = iter 43 168102455201 := by
  decide +kernel
/-- Cell 14 at j = 1979: u = 11427 + 1979*32768 = 64859299, B = 37358956306, arrivals 121/154. -/
theorem cell14_arrivals :
    iter 121 37358956306 = 1 ∧ iter 154 336230606753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37358956306 ↔ P 336230606753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37358956306 ≠ iter k 336230606753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1979: u = 27811 + 1979*131072 = 259419299, B = 149425516306, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 149425516306 = 1 ∧ iter 123 1344829646753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149425516306 ↔ P 1344829646753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 295828454. -/
theorem cell16_meet : iter 28 149425516306 = iter 28 1344829646753 := by
  decide +kernel
/-- Cell 17 at j = 1979: u = 224419 + 1979*262144 = 519007395, B = 298948259602, arrivals 173/173. -/
theorem cell17_arrivals :
    iter 173 298948259602 = 1 ∧ iter 173 2690534336417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298948259602 ↔ P 2690534336417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 53, value 759279008. -/
theorem cell17_meet : iter 53 298948259602 = iter 53 2690534336417 := by
  decide +kernel
/-- Cell 18 at j = 1979: u = 93347 + 1979*524288 = 1037659299, B = 597691756306, arrivals 163/247. -/
theorem cell18_arrivals :
    iter 163 597691756306 = 1 ∧ iter 247 5379225806753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 597691756306 ↔ P 5379225806753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 246, value 2. -/
theorem cell18_meet : iter 246 597691756306 = iter 246 5379225806753 := by
  decide +kernel
/-- Cell 28 at j = 1979: u = 409824419 + 1979*452984832 = 896866806947, B = 516595280801554, arrivals 252/179. -/
theorem cell28_arrivals :
    iter 252 516595280801554 = 1 ∧ iter 179 4649357527213985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516595280801554 ↔ P 4649357527213985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 516595280801554 ≠ iter k 4649357527213985 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1979: [0, 5, 9, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2279890 ≠ iter k 20519009 ∧
    iter k 72955666 ≠ iter k 656600993 ∧
    iter k 1167650578 ≠ iter k 10508855201 ∧
    iter k 2334617362 ≠ iter k 21011556257 ∧
    iter k 37358956306 ≠ iter k 336230606753 ∧
    iter k 516595280801554 ≠ iter k 4649357527213985 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1979
