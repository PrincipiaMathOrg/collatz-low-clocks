set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1396.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1396, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1396 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1396.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1396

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










/-- Cell 0 at j = 1396: u = 0 + 1396*2 = 2792, B = 1608274, arrivals 70/154. -/
theorem cell0_arrivals :
    iter 70 1608274 = 1 ∧ iter 154 14474465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1608274 ↔ P 14474465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 1608274 = iter 153 14474465 := by
  decide +kernel
/-- Cell 1 at j = 1396: u = 1 + 1396*4 = 5585, B = 3217042, arrivals 98/98. -/
theorem cell1_arrivals :
    iter 98 3217042 = 1 ∧ iter 98 28953377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3217042 ↔ P 28953377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 692. -/
theorem cell1_meet : iter 74 3217042 = iter 74 28953377 := by
  decide +kernel
/-- Cell 2 at j = 1396: u = 7 + 1396*8 = 11175, B = 6436882, arrivals 99/129. -/
theorem cell2_arrivals :
    iter 99 6436882 = 1 ∧ iter 129 57931937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6436882 ↔ P 57931937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 6436882 = iter 128 57931937 := by
  decide +kernel
/-- Cell 3 at j = 1396: u = 11 + 1396*16 = 22347, B = 12871954, arrivals 157/157. -/
theorem cell3_arrivals :
    iter 157 12871954 = 1 ∧ iter 157 115847585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12871954 ↔ P 115847585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 413300. -/
theorem cell3_meet : iter 43 12871954 = iter 43 115847585 := by
  decide +kernel
/-- Cell 4 at j = 1396: u = 19 + 1396*32 = 44691, B = 25742098, arrivals 101/101. -/
theorem cell4_arrivals :
    iter 101 25742098 = 1 ∧ iter 101 231678881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25742098 ↔ P 231678881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 4844. -/
theorem cell4_meet : iter 52 25742098 = iter 52 231678881 := by
  decide +kernel
/-- Cell 5 at j = 1396: u = 3 + 1396*64 = 89347, B = 51463954, arrivals 102/94. -/
theorem cell5_arrivals :
    iter 102 51463954 = 1 ∧ iter 94 463175585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51463954 ↔ P 463175585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 51463954 = iter 101 463175585 := by
  decide +kernel
/-- Cell 6 at j = 1396: u = 99 + 1396*128 = 178787, B = 102981394, arrivals 87/103. -/
theorem cell6_arrivals :
    iter 87 102981394 = 1 ∧ iter 103 926832545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102981394 ↔ P 926832545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 2. -/
theorem cell6_meet : iter 102 102981394 = iter 102 926832545 := by
  decide +kernel
/-- Cell 7 at j = 1396: u = 35 + 1396*256 = 357411, B = 205868818, arrivals 104/104. -/
theorem cell7_arrivals :
    iter 104 205868818 = 1 ∧ iter 104 1852819361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205868818 ↔ P 1852819361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20610128. -/
theorem cell7_meet : iter 16 205868818 = iter 16 1852819361 := by
  decide +kernel
/-- Cell 8 at j = 1396: u = 419 + 1396*512 = 715171, B = 411938578, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 411938578 = 1 ∧ iter 143 3707447201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411938578 ↔ P 3707447201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 533. -/
theorem cell8_meet : iter 121 411938578 = iter 121 3707447201 := by
  decide +kernel
/-- Cell 9 at j = 1396: u = 675 + 1396*1024 = 1430179, B = 823783186, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 823783186 = 1 ∧ iter 201 7414048673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823783186 ↔ P 7414048673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 7837175. -/
theorem cell9_meet : iter 40 823783186 = iter 40 7414048673 := by
  decide +kernel
/-- Cell 10 at j = 1396: u = 163 + 1396*2048 = 2859171, B = 1646882578, arrivals 126/183. -/
theorem cell10_arrivals :
    iter 126 1646882578 = 1 ∧ iter 183 14821943201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1646882578 ↔ P 14821943201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1646882578 ≠ iter k 14821943201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1396: u = 1187 + 1396*4096 = 5719203, B = 3294261010, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 3294261010 = 1 ∧ iter 108 29648349089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3294261010 ↔ P 29648349089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 34783391. -/
theorem cell11_meet : iter 24 3294261010 = iter 24 29648349089 := by
  decide +kernel
/-- Cell 12 at j = 1396: u = 7331 + 1396*8192 = 11443363, B = 6591377170, arrivals 63/204. -/
theorem cell12_arrivals :
    iter 63 6591377170 = 1 ∧ iter 204 59322394529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6591377170 ↔ P 59322394529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6591377170 ≠ iter k 59322394529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1396: u = 3235 + 1396*16384 = 22875299, B = 13176172306, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 13176172306 = 1 ∧ iter 148 118585550753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13176172306 ↔ P 118585550753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 117785. -/
theorem cell13_meet : iter 77 13176172306 = iter 77 118585550753 := by
  decide +kernel
/-- Cell 14 at j = 1396: u = 11427 + 1396*32768 = 45755555, B = 26355199762, arrivals 168/176. -/
theorem cell14_arrivals :
    iter 168 26355199762 = 1 ∧ iter 176 237196797857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26355199762 ↔ P 237196797857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 26355199762 = iter 175 237196797857 := by
  decide +kernel
/-- Cell 16 at j = 1396: u = 27811 + 1396*131072 = 183004323, B = 105410490130, arrivals 151/170. -/
theorem cell16_arrivals :
    iter 151 105410490130 = 1 ∧ iter 170 948694411169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105410490130 ↔ P 948694411169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 105410490130 ≠ iter k 948694411169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1396: u = 224419 + 1396*262144 = 366177443, B = 210918207250, arrivals 171/209. -/
theorem cell17_arrivals :
    iter 171 210918207250 = 1 ∧ iter 209 1898263865249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210918207250 ↔ P 1898263865249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 210918207250 = iter 208 1898263865249 := by
  decide +kernel
/-- Cell 18 at j = 1396: u = 93347 + 1396*524288 = 731999395, B = 421631651602, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 421631651602 = 1 ∧ iter 153 3794684864417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421631651602 ↔ P 3794684864417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 69, value 107208380. -/
theorem cell18_meet : iter 69 421631651602 = iter 69 3794684864417 := by
  decide +kernel
/-- Cell 28 at j = 1396: u = 409824419 + 1396*452984832 = 632776649891, B = 364479350337298, arrivals 269/269. -/
theorem cell28_arrivals :
    iter 269 364479350337298 = 1 ∧ iter 269 3280314153035681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364479350337298 ↔ P 3280314153035681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 243810267320. -/
theorem cell28_meet : iter 47 364479350337298 = iter 47 3280314153035681 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1396: [10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1646882578 ≠ iter k 14821943201 ∧
    iter k 6591377170 ≠ iter k 59322394529 ∧
    iter k 105410490130 ≠ iter k 948694411169 :=
  ⟨cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1396
