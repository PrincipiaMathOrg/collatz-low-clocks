set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4070.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4070, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4070 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4070.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4070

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










/-- Cell 0 at j = 4070: u = 0 + 4070*2 = 8140, B = 4688722, arrivals 70/165. -/
theorem cell0_arrivals :
    iter 70 4688722 = 1 ∧ iter 165 42198497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4688722 ↔ P 42198497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4688722 ≠ iter k 42198497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4070: u = 1 + 4070*4 = 16281, B = 9377938, arrivals 71/212. -/
theorem cell1_arrivals :
    iter 71 9377938 = 1 ∧ iter 212 84401441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9377938 ↔ P 84401441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9377938 ≠ iter k 84401441 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4070: u = 7 + 4070*8 = 32567, B = 18758674, arrivals 91/137. -/
theorem cell2_arrivals :
    iter 91 18758674 = 1 ∧ iter 137 168828065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18758674 ↔ P 168828065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 18758674 = iter 136 168828065 := by
  decide +kernel
/-- Cell 3 at j = 4070: u = 11 + 4070*16 = 65131, B = 37515538, arrivals 76/241. -/
theorem cell3_arrivals :
    iter 76 37515538 = 1 ∧ iter 241 337639841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37515538 ↔ P 337639841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37515538 ≠ iter k 337639841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4070: u = 19 + 4070*32 = 130259, B = 75029266, arrivals 150/150. -/
theorem cell4_arrivals :
    iter 150 75029266 = 1 ∧ iter 150 675263393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75029266 ↔ P 675263393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 142922. -/
theorem cell4_meet : iter 55 75029266 = iter 55 675263393 := by
  decide +kernel
/-- Cell 5 at j = 4070: u = 3 + 4070*64 = 260483, B = 150038290, arrivals 75/75. -/
theorem cell5_arrivals :
    iter 75 150038290 = 1 ∧ iter 75 1350344609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150038290 ↔ P 1350344609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 8449184. -/
theorem cell5_meet : iter 20 150038290 = iter 20 1350344609 := by
  decide +kernel
/-- Cell 6 at j = 4070: u = 99 + 4070*128 = 521059, B = 300130066, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 300130066 = 1 ∧ iter 109 2701170593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300130066 ↔ P 2701170593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 85, value 68762. -/
theorem cell6_meet : iter 85 300130066 = iter 85 2701170593 := by
  decide +kernel
/-- Cell 7 at j = 4070: u = 35 + 4070*256 = 1041955, B = 600166162, arrivals 110/80. -/
theorem cell7_arrivals :
    iter 110 600166162 = 1 ∧ iter 80 5401495457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600166162 ↔ P 5401495457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 109, value 2. -/
theorem cell7_meet : iter 109 600166162 = iter 109 5401495457 := by
  decide +kernel
/-- Cell 8 at j = 4070: u = 419 + 4070*512 = 2084259, B = 1200533266, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1200533266 = 1 ∧ iter 127 10804799393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200533266 ↔ P 10804799393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 69, value 101756. -/
theorem cell8_meet : iter 69 1200533266 = iter 69 10804799393 := by
  decide +kernel
/-- Cell 9 at j = 4070: u = 675 + 4070*1024 = 4168355, B = 2400972562, arrivals 209/228. -/
theorem cell9_arrivals :
    iter 209 2400972562 = 1 ∧ iter 228 21608753057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2400972562 ↔ P 21608753057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2400972562 ≠ iter k 21608753057 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4070: u = 163 + 4070*2048 = 8335523, B = 4801261330, arrivals 213/221. -/
theorem cell10_arrivals :
    iter 213 4801261330 = 1 ∧ iter 221 43211351969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4801261330 ↔ P 43211351969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 220, value 2. -/
theorem cell10_meet : iter 220 4801261330 = iter 220 43211351969 := by
  decide +kernel
/-- Cell 11 at j = 4070: u = 1187 + 4070*4096 = 16671907, B = 9603018514, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9603018514 = 1 ∧ iter 176 86427166625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9603018514 ↔ P 86427166625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 27069518. -/
theorem cell11_meet : iter 37 9603018514 = iter 37 86427166625 := by
  decide +kernel
/-- Cell 12 at j = 4070: u = 7331 + 4070*8192 = 33348771, B = 19208892178, arrivals 131/204. -/
theorem cell12_arrivals :
    iter 131 19208892178 = 1 ∧ iter 204 172880029601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19208892178 ↔ P 172880029601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19208892178 ≠ iter k 172880029601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4070: u = 3235 + 4070*16384 = 66686115, B = 38411202322, arrivals 116/116. -/
theorem cell13_arrivals :
    iter 116 38411202322 = 1 ∧ iter 116 345700820897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38411202322 ↔ P 345700820897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 2170406. -/
theorem cell13_meet : iter 68 38411202322 = iter 68 345700820897 := by
  decide +kernel
/-- Cell 14 at j = 4070: u = 11427 + 4070*32768 = 133377187, B = 76825259794, arrivals 160/152. -/
theorem cell14_arrivals :
    iter 160 76825259794 = 1 ∧ iter 152 691427338145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76825259794 ↔ P 691427338145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 76825259794 = iter 159 691427338145 := by
  decide +kernel
/-- Cell 16 at j = 4070: u = 27811 + 4070*131072 = 533490851, B = 307290730258, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 307290730258 = 1 ∧ iter 181 2765616572321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307290730258 ↔ P 2765616572321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 307290730258 ≠ iter k 2765616572321 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4070: u = 224419 + 4070*262144 = 1067150499, B = 614678687506, arrivals 136/217. -/
theorem cell17_arrivals :
    iter 136 614678687506 = 1 ∧ iter 217 5532108187553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614678687506 ↔ P 5532108187553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 614678687506 ≠ iter k 5532108187553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4070: u = 93347 + 4070*524288 = 2133945507, B = 1229152612114, arrivals 145/121. -/
theorem cell18_arrivals :
    iter 145 1229152612114 = 1 ∧ iter 121 11062373509025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1229152612114 ↔ P 11062373509025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 1229152612114 = iter 144 11062373509025 := by
  decide +kernel
/-- Cell 28 at j = 4070: u = 409824419 + 4070*452984832 = 1844058090659, B = 1062177460219666, arrivals 215/242. -/
theorem cell28_arrivals :
    iter 215 1062177460219666 = 1 ∧ iter 242 9559597141976993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062177460219666 ↔ P 9559597141976993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1062177460219666 ≠ iter k 9559597141976993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4070: [0, 1, 3, 9, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4688722 ≠ iter k 42198497 ∧
    iter k 9377938 ≠ iter k 84401441 ∧
    iter k 37515538 ≠ iter k 337639841 ∧
    iter k 2400972562 ≠ iter k 21608753057 ∧
    iter k 19208892178 ≠ iter k 172880029601 ∧
    iter k 307290730258 ≠ iter k 2765616572321 ∧
    iter k 614678687506 ≠ iter k 5532108187553 ∧
    iter k 1062177460219666 ≠ iter k 9559597141976993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4070
