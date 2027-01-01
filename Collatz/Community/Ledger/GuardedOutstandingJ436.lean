set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 436.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 436, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 436 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 436.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ436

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










/-- Cell 0 at j = 436: u = 0 + 436*2 = 872, B = 502354, arrivals 119/92. -/
theorem cell0_arrivals :
    iter 119 502354 = 1 ∧ iter 92 4521185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502354 ↔ P 4521185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 502354 ≠ iter k 4521185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 436: u = 1 + 436*4 = 1745, B = 1005202, arrivals 120/166. -/
theorem cell1_arrivals :
    iter 120 1005202 = 1 ∧ iter 166 9046817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005202 ↔ P 9046817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 1005202 = iter 165 9046817 := by
  decide +kernel
/-- Cell 2 at j = 436: u = 7 + 436*8 = 3495, B = 2013202, arrivals 140/121. -/
theorem cell2_arrivals :
    iter 140 2013202 = 1 ∧ iter 121 18118817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2013202 ↔ P 18118817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2013202 ≠ iter k 18118817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 436: u = 11 + 436*16 = 6987, B = 4024594, arrivals 168/114. -/
theorem cell3_arrivals :
    iter 168 4024594 = 1 ∧ iter 114 36221345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4024594 ↔ P 36221345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 4024594 = iter 167 36221345 := by
  decide +kernel
/-- Cell 4 at j = 436: u = 19 + 436*32 = 13971, B = 8047378, arrivals 93/66. -/
theorem cell4_arrivals :
    iter 93 8047378 = 1 ∧ iter 66 72426401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8047378 ↔ P 72426401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8047378 ≠ iter k 72426401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 436: u = 3 + 436*64 = 27907, B = 16074514, arrivals 151/170. -/
theorem cell5_arrivals :
    iter 151 16074514 = 1 ∧ iter 170 144670625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16074514 ↔ P 144670625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16074514 ≠ iter k 144670625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 436: u = 99 + 436*128 = 55907, B = 32202514, arrivals 68/117. -/
theorem cell6_arrivals :
    iter 68 32202514 = 1 ∧ iter 117 289822625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32202514 ↔ P 289822625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 32202514 ≠ iter k 289822625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 436: u = 35 + 436*256 = 111651, B = 64311058, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 64311058 = 1 ∧ iter 172 578799521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64311058 ↔ P 578799521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6438368. -/
theorem cell7_meet : iter 16 64311058 = iter 16 578799521 := by
  decide +kernel
/-- Cell 8 at j = 436: u = 419 + 436*512 = 223651, B = 128823058, arrivals 100/181. -/
theorem cell8_arrivals :
    iter 100 128823058 = 1 ∧ iter 181 1159407521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128823058 ↔ P 1159407521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 128823058 ≠ iter k 1159407521 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 436: u = 675 + 436*1024 = 447139, B = 257552146, arrivals 155/117. -/
theorem cell9_arrivals :
    iter 155 257552146 = 1 ∧ iter 117 2317969313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257552146 ↔ P 2317969313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 257552146 = iter 154 2317969313 := by
  decide +kernel
/-- Cell 10 at j = 436: u = 163 + 436*2048 = 893091, B = 514420498, arrivals 118/167. -/
theorem cell10_arrivals :
    iter 118 514420498 = 1 ∧ iter 167 4629784481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514420498 ↔ P 4629784481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 514420498 ≠ iter k 4629784481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 436: u = 1187 + 436*4096 = 1787043, B = 1029336850, arrivals 222/222. -/
theorem cell11_arrivals :
    iter 222 1029336850 = 1 ∧ iter 222 9264031649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029336850 ↔ P 9264031649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 10868546. -/
theorem cell11_meet : iter 24 1029336850 = iter 24 9264031649 := by
  decide +kernel
/-- Cell 12 at j = 436: u = 7331 + 436*8192 = 3579043, B = 2061528850, arrivals 150/177. -/
theorem cell12_arrivals :
    iter 150 2061528850 = 1 ∧ iter 177 18553759649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2061528850 ↔ P 18553759649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2061528850 ≠ iter k 18553759649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 436: u = 3235 + 436*16384 = 7146659, B = 4116475666, arrivals 216/235. -/
theorem cell13_arrivals :
    iter 216 4116475666 = 1 ∧ iter 235 37048280993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4116475666 ↔ P 37048280993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4116475666 ≠ iter k 37048280993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 436: u = 11427 + 436*32768 = 14298275, B = 8235806482, arrivals 160/179. -/
theorem cell14_arrivals :
    iter 160 8235806482 = 1 ∧ iter 179 74122258337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8235806482 ↔ P 74122258337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8235806482 ≠ iter k 74122258337 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 436: u = 27811 + 436*131072 = 57175203, B = 32932917010, arrivals 124/162. -/
theorem cell16_arrivals :
    iter 124 32932917010 = 1 ∧ iter 162 296396253089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32932917010 ↔ P 296396253089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 32932917010 = iter 161 296396253089 := by
  decide +kernel
/-- Cell 17 at j = 436: u = 224419 + 436*262144 = 114519203, B = 65963061010, arrivals 109/128. -/
theorem cell17_arrivals :
    iter 109 65963061010 = 1 ∧ iter 128 593667549089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65963061010 ↔ P 593667549089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 65963061010 ≠ iter k 593667549089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 436: u = 93347 + 436*524288 = 228682915, B = 131721359122, arrivals 126/110. -/
theorem cell18_arrivals :
    iter 126 131721359122 = 1 ∧ iter 110 1185492232097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131721359122 ↔ P 1185492232097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 125, value 2. -/
theorem cell18_meet : iter 125 131721359122 = iter 125 1185492232097 := by
  decide +kernel
/-- Cell 28 at j = 436: u = 409824419 + 436*452984832 = 197911211171, B = 113996857634578, arrivals 264/337. -/
theorem cell28_arrivals :
    iter 264 113996857634578 = 1 ∧ iter 337 1025971718711201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113996857634578 ↔ P 1025971718711201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 113996857634578 ≠ iter k 1025971718711201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 436: [0, 2, 4, 5, 6, 8, 10, 12, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 502354 ≠ iter k 4521185 ∧
    iter k 2013202 ≠ iter k 18118817 ∧
    iter k 8047378 ≠ iter k 72426401 ∧
    iter k 16074514 ≠ iter k 144670625 ∧
    iter k 32202514 ≠ iter k 289822625 ∧
    iter k 128823058 ≠ iter k 1159407521 ∧
    iter k 514420498 ≠ iter k 4629784481 ∧
    iter k 2061528850 ≠ iter k 18553759649 ∧
    iter k 4116475666 ≠ iter k 37048280993 ∧
    iter k 8235806482 ≠ iter k 74122258337 ∧
    iter k 65963061010 ≠ iter k 593667549089 ∧
    iter k 113996857634578 ≠ iter k 1025971718711201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ436
