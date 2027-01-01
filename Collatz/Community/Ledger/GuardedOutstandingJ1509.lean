set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1509.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1509, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1509 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1509.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1509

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










/-- Cell 0 at j = 1509: u = 0 + 1509*2 = 3018, B = 1738450, arrivals 132/67. -/
theorem cell0_arrivals :
    iter 132 1738450 = 1 ∧ iter 67 15646049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1738450 ↔ P 15646049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1738450 ≠ iter k 15646049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1509: u = 1 + 1509*4 = 6037, B = 3477394, arrivals 125/106. -/
theorem cell1_arrivals :
    iter 125 3477394 = 1 ∧ iter 106 31296545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3477394 ↔ P 31296545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3477394 ≠ iter k 31296545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1509: u = 7 + 1509*8 = 12079, B = 6957586, arrivals 145/164. -/
theorem cell2_arrivals :
    iter 145 6957586 = 1 ∧ iter 164 62618273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6957586 ↔ P 62618273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6957586 ≠ iter k 62618273 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1509: u = 11 + 1509*16 = 24155, B = 13913362, arrivals 70/70. -/
theorem cell3_arrivals :
    iter 70 13913362 = 1 ∧ iter 70 125220257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13913362 ↔ P 125220257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 20, value 2350532. -/
theorem cell3_meet : iter 20 13913362 = iter 20 125220257 := by
  decide +kernel
/-- Cell 4 at j = 1509: u = 19 + 1509*32 = 48307, B = 27824914, arrivals 147/109. -/
theorem cell4_arrivals :
    iter 147 27824914 = 1 ∧ iter 109 250424225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27824914 ↔ P 250424225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 27824914 = iter 146 250424225 := by
  decide +kernel
/-- Cell 5 at j = 1509: u = 3 + 1509*64 = 96579, B = 55629586, arrivals 110/137. -/
theorem cell5_arrivals :
    iter 110 55629586 = 1 ∧ iter 137 500666273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55629586 ↔ P 500666273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 55629586 ≠ iter k 500666273 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1509: u = 99 + 1509*128 = 193251, B = 111312658, arrivals 111/111. -/
theorem cell6_arrivals :
    iter 111 111312658 = 1 ∧ iter 111 1001813921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111312658 ↔ P 1001813921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 96, value 38. -/
theorem cell6_meet : iter 96 111312658 = iter 96 1001813921 := by
  decide +kernel
/-- Cell 7 at j = 1509: u = 35 + 1509*256 = 386339, B = 222531346, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 222531346 = 1 ∧ iter 169 2002782113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222531346 ↔ P 2002782113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 7048982. -/
theorem cell7_meet : iter 24 222531346 = iter 24 2002782113 := by
  decide +kernel
/-- Cell 8 at j = 1509: u = 419 + 1509*512 = 773027, B = 445263634, arrivals 216/216. -/
theorem cell8_arrivals :
    iter 216 445263634 = 1 ∧ iter 216 4007372705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445263634 ↔ P 4007372705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 1882703. -/
theorem cell8_meet : iter 38 445263634 = iter 38 4007372705 := by
  decide +kernel
/-- Cell 9 at j = 1509: u = 675 + 1509*1024 = 1545891, B = 890433298, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 890433298 = 1 ∧ iter 114 8013899681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890433298 ↔ P 8013899681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 14102840. -/
theorem cell9_meet : iter 25 890433298 = iter 25 8013899681 := by
  decide +kernel
/-- Cell 10 at j = 1509: u = 163 + 1509*2048 = 3090595, B = 1780182802, arrivals 180/180. -/
theorem cell10_arrivals :
    iter 180 1780182802 = 1 ∧ iter 180 16021645217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1780182802 ↔ P 16021645217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2801. -/
theorem cell10_meet : iter 154 1780182802 = iter 154 16021645217 := by
  decide +kernel
/-- Cell 11 at j = 1509: u = 1187 + 1509*4096 = 6182051, B = 3560861458, arrivals 173/100. -/
theorem cell11_arrivals :
    iter 173 3560861458 = 1 ∧ iter 100 32047753121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3560861458 ↔ P 32047753121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3560861458 ≠ iter k 32047753121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1509: u = 7331 + 1509*8192 = 12369059, B = 7124578066, arrivals 144/182. -/
theorem cell12_arrivals :
    iter 144 7124578066 = 1 ∧ iter 182 64121202593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7124578066 ↔ P 64121202593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 7124578066 = iter 181 64121202593 := by
  decide +kernel
/-- Cell 13 at j = 1509: u = 3235 + 1509*16384 = 24726691, B = 14242574098, arrivals 102/175. -/
theorem cell13_arrivals :
    iter 102 14242574098 = 1 ∧ iter 175 128183166881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14242574098 ↔ P 128183166881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14242574098 ≠ iter k 128183166881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1509: u = 11427 + 1509*32768 = 49458339, B = 28488003346, arrivals 103/157. -/
theorem cell14_arrivals :
    iter 103 28488003346 = 1 ∧ iter 157 256392030113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28488003346 ↔ P 256392030113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 156, value 2. -/
theorem cell14_meet : iter 156 28488003346 = iter 156 256392030113 := by
  decide +kernel
/-- Cell 16 at j = 1509: u = 27811 + 1509*131072 = 197815459, B = 113941704466, arrivals 105/216. -/
theorem cell16_arrivals :
    iter 105 113941704466 = 1 ∧ iter 216 1025475340193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113941704466 ↔ P 1025475340193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 113941704466 ≠ iter k 1025475340193 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1509: u = 224419 + 1509*262144 = 395799715, B = 227980635922, arrivals 179/179. -/
theorem cell17_arrivals :
    iter 179 227980635922 = 1 ∧ iter 179 2051825723297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227980635922 ↔ P 2051825723297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 91, value 3359. -/
theorem cell17_meet : iter 91 227980635922 = iter 91 2051825723297 := by
  decide +kernel
/-- Cell 18 at j = 1509: u = 93347 + 1509*524288 = 791243939, B = 455756508946, arrivals 161/188. -/
theorem cell18_arrivals :
    iter 161 455756508946 = 1 ∧ iter 188 4101808580513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455756508946 ↔ P 4101808580513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 455756508946 ≠ iter k 4101808580513 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1509: u = 409824419 + 1509*452984832 = 683963935907, B = 393963227082514, arrivals 231/212. -/
theorem cell28_arrivals :
    iter 231 393963227082514 = 1 ∧ iter 212 3545669043742625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393963227082514 ↔ P 3545669043742625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 393963227082514 ≠ iter k 3545669043742625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1509: [0, 1, 2, 5, 11, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1738450 ≠ iter k 15646049 ∧
    iter k 3477394 ≠ iter k 31296545 ∧
    iter k 6957586 ≠ iter k 62618273 ∧
    iter k 55629586 ≠ iter k 500666273 ∧
    iter k 3560861458 ≠ iter k 32047753121 ∧
    iter k 14242574098 ≠ iter k 128183166881 ∧
    iter k 113941704466 ≠ iter k 1025475340193 ∧
    iter k 455756508946 ≠ iter k 4101808580513 ∧
    iter k 393963227082514 ≠ iter k 3545669043742625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1509
