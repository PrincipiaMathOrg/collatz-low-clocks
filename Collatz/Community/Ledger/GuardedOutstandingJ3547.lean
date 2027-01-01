set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3547.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3547, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3547 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3547.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3547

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










/-- Cell 0 at j = 3547: u = 0 + 3547*2 = 7094, B = 4086226, arrivals 149/141. -/
theorem cell0_arrivals :
    iter 149 4086226 = 1 ∧ iter 141 36776033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4086226 ↔ P 36776033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4086226 = iter 148 36776033 := by
  decide +kernel
/-- Cell 1 at j = 3547: u = 1 + 3547*4 = 14189, B = 8172946, arrivals 150/188. -/
theorem cell1_arrivals :
    iter 150 8172946 = 1 ∧ iter 188 73556513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8172946 ↔ P 73556513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 8172946 = iter 187 73556513 := by
  decide +kernel
/-- Cell 2 at j = 3547: u = 7 + 3547*8 = 28383, B = 16348690, arrivals 189/189. -/
theorem cell2_arrivals :
    iter 189 16348690 = 1 ∧ iter 189 147138209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16348690 ↔ P 147138209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 103691. -/
theorem cell2_meet : iter 39 16348690 = iter 39 147138209 := by
  decide +kernel
/-- Cell 3 at j = 3547: u = 11 + 3547*16 = 56763, B = 32695570, arrivals 198/217. -/
theorem cell3_arrivals :
    iter 198 32695570 = 1 ∧ iter 217 294260129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32695570 ↔ P 294260129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32695570 ≠ iter k 294260129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3547: u = 19 + 3547*32 = 113523, B = 65389330, arrivals 107/115. -/
theorem cell4_arrivals :
    iter 107 65389330 = 1 ∧ iter 115 588503969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65389330 ↔ P 588503969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 114, value 2. -/
theorem cell4_meet : iter 114 65389330 = iter 114 588503969 := by
  decide +kernel
/-- Cell 5 at j = 3547: u = 3 + 3547*64 = 227011, B = 130758418, arrivals 116/135. -/
theorem cell5_arrivals :
    iter 116 130758418 = 1 ∧ iter 135 1176825761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130758418 ↔ P 1176825761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 130758418 ≠ iter k 1176825761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3547: u = 99 + 3547*128 = 454115, B = 261570322, arrivals 201/220. -/
theorem cell6_arrivals :
    iter 201 261570322 = 1 ∧ iter 220 2354132897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261570322 ↔ P 2354132897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261570322 ≠ iter k 2354132897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3547: u = 35 + 3547*256 = 908067, B = 523046674, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 523046674 = 1 ∧ iter 118 4707420065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523046674 ↔ P 4707420065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 22, value 596455589. -/
theorem cell7_meet : iter 22 523046674 = iter 22 4707420065 := by
  decide +kernel
/-- Cell 8 at j = 3547: u = 419 + 3547*512 = 1816483, B = 1046294290, arrivals 195/260. -/
theorem cell8_arrivals :
    iter 195 1046294290 = 1 ∧ iter 260 9416648609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046294290 ↔ P 9416648609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1046294290 ≠ iter k 9416648609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3547: u = 675 + 3547*1024 = 3632803, B = 2092494610, arrivals 204/204. -/
theorem cell9_arrivals :
    iter 204 2092494610 = 1 ∧ iter 204 18832451489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2092494610 ↔ P 18832451489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 311051. -/
theorem cell9_meet : iter 46 2092494610 = iter 46 18832451489 := by
  decide +kernel
/-- Cell 10 at j = 3547: u = 163 + 3547*2048 = 7264419, B = 4184305426, arrivals 205/205. -/
theorem cell10_arrivals :
    iter 205 4184305426 = 1 ∧ iter 205 37658748833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4184305426 ↔ P 37658748833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 15726602. -/
theorem cell10_meet : iter 35 4184305426 = iter 35 37658748833 := by
  decide +kernel
/-- Cell 11 at j = 3547: u = 1187 + 3547*4096 = 14529699, B = 8369106706, arrivals 206/152. -/
theorem cell11_arrivals :
    iter 206 8369106706 = 1 ∧ iter 152 75321960353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8369106706 ↔ P 75321960353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 8369106706 = iter 205 75321960353 := by
  decide +kernel
/-- Cell 12 at j = 3547: u = 7331 + 3547*8192 = 29064355, B = 16741068562, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 16741068562 = 1 ∧ iter 199 150669617057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16741068562 ↔ P 150669617057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 75590291. -/
theorem cell12_meet : iter 49 16741068562 = iter 49 150669617057 := by
  decide +kernel
/-- Cell 13 at j = 3547: u = 3235 + 3547*16384 = 58117283, B = 33475555090, arrivals 200/162. -/
theorem cell13_arrivals :
    iter 200 33475555090 = 1 ∧ iter 162 301279995809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33475555090 ↔ P 301279995809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 33475555090 = iter 199 301279995809 := by
  decide +kernel
/-- Cell 14 at j = 3547: u = 11427 + 3547*32768 = 116239523, B = 66953965330, arrivals 155/247. -/
theorem cell14_arrivals :
    iter 155 66953965330 = 1 ∧ iter 247 602585687969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66953965330 ↔ P 602585687969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 66953965330 = iter 246 602585687969 := by
  decide +kernel
/-- Cell 16 at j = 3547: u = 27811 + 3547*131072 = 464940195, B = 267805552402, arrivals 100/100. -/
theorem cell16_arrivals :
    iter 100 267805552402 = 1 ∧ iter 100 2410249971617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267805552402 ↔ P 2410249971617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 530193935. -/
theorem cell16_meet : iter 28 267805552402 = iter 28 2410249971617 := by
  decide +kernel
/-- Cell 17 at j = 3547: u = 224419 + 3547*262144 = 930049187, B = 535708331794, arrivals 204/174. -/
theorem cell17_arrivals :
    iter 204 535708331794 = 1 ∧ iter 174 4821374986145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535708331794 ↔ P 4821374986145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 535708331794 = iter 203 4821374986145 := by
  decide +kernel
/-- Cell 18 at j = 3547: u = 93347 + 3547*524288 = 1859742883, B = 1071211900690, arrivals 251/205. -/
theorem cell18_arrivals :
    iter 251 1071211900690 = 1 ∧ iter 205 9640907106209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071211900690 ↔ P 9640907106209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1071211900690 = iter 250 9640907106209 := by
  decide +kernel
/-- Cell 28 at j = 3547: u = 409824419 + 3547*452984832 = 1607147023523, B = 925716685549330, arrivals 210/232. -/
theorem cell28_arrivals :
    iter 210 925716685549330 = 1 ∧ iter 232 8331450169943969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925716685549330 ↔ P 8331450169943969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 925716685549330 = iter 231 8331450169943969 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3547: [3, 5, 6, 8]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32695570 ≠ iter k 294260129 ∧
    iter k 130758418 ≠ iter k 1176825761 ∧
    iter k 261570322 ≠ iter k 2354132897 ∧
    iter k 1046294290 ≠ iter k 9416648609 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k⟩

end GuardedOutstandingJ3547
