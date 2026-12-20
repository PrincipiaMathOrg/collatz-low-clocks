set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 940.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 940, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 940 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 940.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ940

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










/-- Cell 0 at j = 940: u = 0 + 940*2 = 1880, B = 1082962, arrivals 71/101. -/
theorem cell0_arrivals :
    iter 71 1082962 = 1 ∧ iter 101 9746657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082962 ↔ P 9746657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1082962 = iter 100 9746657 := by
  decide +kernel
/-- Cell 1 at j = 940: u = 1 + 940*4 = 3761, B = 2166418, arrivals 137/102. -/
theorem cell1_arrivals :
    iter 137 2166418 = 1 ∧ iter 102 19497761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2166418 ↔ P 19497761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2166418 ≠ iter k 19497761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 940: u = 7 + 940*8 = 7527, B = 4335634, arrivals 100/119. -/
theorem cell2_arrivals :
    iter 100 4335634 = 1 ∧ iter 119 39020705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4335634 ↔ P 39020705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4335634 ≠ iter k 39020705 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 940: u = 11 + 940*16 = 15051, B = 8669458, arrivals 120/204. -/
theorem cell3_arrivals :
    iter 120 8669458 = 1 ∧ iter 204 78025121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8669458 ↔ P 78025121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 203, value 2. -/
theorem cell3_meet : iter 203 8669458 = iter 203 78025121 := by
  decide +kernel
/-- Cell 4 at j = 940: u = 19 + 940*32 = 30099, B = 17337106, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 17337106 = 1 ∧ iter 140 156033953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17337106 ↔ P 156033953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 9164. -/
theorem cell4_meet : iter 41 17337106 = iter 41 156033953 := by
  decide +kernel
/-- Cell 5 at j = 940: u = 3 + 940*64 = 60163, B = 34653970, arrivals 106/206. -/
theorem cell5_arrivals :
    iter 106 34653970 = 1 ∧ iter 206 311885729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34653970 ↔ P 311885729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 205, value 2. -/
theorem cell5_meet : iter 205 34653970 = iter 205 311885729 := by
  decide +kernel
/-- Cell 6 at j = 940: u = 99 + 940*128 = 120419, B = 69361426, arrivals 161/169. -/
theorem cell6_arrivals :
    iter 161 69361426 = 1 ∧ iter 169 624252833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69361426 ↔ P 624252833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 69361426 = iter 168 624252833 := by
  decide +kernel
/-- Cell 7 at j = 940: u = 35 + 940*256 = 240675, B = 138628882, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 138628882 = 1 ∧ iter 108 1247659937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138628882 ↔ P 1247659937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13878542. -/
theorem cell7_meet : iter 16 138628882 = iter 16 1247659937 := by
  decide +kernel
/-- Cell 8 at j = 940: u = 419 + 940*512 = 481699, B = 277458706, arrivals 109/106. -/
theorem cell8_arrivals :
    iter 109 277458706 = 1 ∧ iter 106 2497128353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277458706 ↔ P 2497128353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 277458706 ≠ iter k 2497128353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 940: u = 675 + 940*1024 = 963235, B = 554823442, arrivals 110/137. -/
theorem cell9_arrivals :
    iter 110 554823442 = 1 ∧ iter 137 4993410977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554823442 ↔ P 4993410977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 554823442 ≠ iter k 4993410977 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 940: u = 163 + 940*2048 = 1925283, B = 1108963090, arrivals 127/184. -/
theorem cell10_arrivals :
    iter 127 1108963090 = 1 ∧ iter 184 9980667809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1108963090 ↔ P 9980667809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1108963090 ≠ iter k 9980667809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 940: u = 1187 + 940*4096 = 3851427, B = 2218422034, arrivals 174/147. -/
theorem cell11_arrivals :
    iter 174 2218422034 = 1 ∧ iter 147 19965798305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2218422034 ↔ P 19965798305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2218422034 ≠ iter k 19965798305 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 940: u = 7331 + 940*8192 = 7707811, B = 4439699218, arrivals 148/175. -/
theorem cell12_arrivals :
    iter 148 4439699218 = 1 ∧ iter 175 39957292961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4439699218 ↔ P 39957292961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4439699218 ≠ iter k 39957292961 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 940: u = 3235 + 940*16384 = 15404195, B = 8872816402, arrivals 92/160. -/
theorem cell13_arrivals :
    iter 92 8872816402 = 1 ∧ iter 160 79855347617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8872816402 ↔ P 79855347617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 8872816402 = iter 159 79855347617 := by
  decide +kernel
/-- Cell 14 at j = 940: u = 11427 + 940*32768 = 30813347, B = 17748487954, arrivals 177/115. -/
theorem cell14_arrivals :
    iter 177 17748487954 = 1 ∧ iter 115 159736391585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17748487954 ↔ P 159736391585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 17748487954 = iter 176 159736391585 := by
  decide +kernel
/-- Cell 16 at j = 940: u = 27811 + 940*131072 = 123235491, B = 70983642898, arrivals 190/182. -/
theorem cell16_arrivals :
    iter 190 70983642898 = 1 ∧ iter 182 638852786081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70983642898 ↔ P 638852786081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 2. -/
theorem cell16_meet : iter 189 70983642898 = iter 189 638852786081 := by
  decide +kernel
/-- Cell 17 at j = 940: u = 224419 + 940*262144 = 246639779, B = 142064512786, arrivals 99/302. -/
theorem cell17_arrivals :
    iter 99 142064512786 = 1 ∧ iter 302 1278580615073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142064512786 ↔ P 1278580615073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 142064512786 ≠ iter k 1278580615073 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 940: u = 93347 + 940*524288 = 492924067, B = 283924262674, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 283924262674 = 1 ∧ iter 181 2555318364065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283924262674 ↔ P 2555318364065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 173. -/
theorem cell18_meet : iter 159 283924262674 = iter 159 2555318364065 := by
  decide +kernel
/-- Cell 28 at j = 940: u = 409824419 + 940*452984832 = 426215566499, B = 245500166303506, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 245500166303506 = 1 ∧ iter 238 2209501496731553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245500166303506 ↔ P 2209501496731553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 69281079050. -/
theorem cell28_meet : iter 53 245500166303506 = iter 53 2209501496731553 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 940: [1, 2, 8, 9, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2166418 ≠ iter k 19497761 ∧
    iter k 4335634 ≠ iter k 39020705 ∧
    iter k 277458706 ≠ iter k 2497128353 ∧
    iter k 554823442 ≠ iter k 4993410977 ∧
    iter k 1108963090 ≠ iter k 9980667809 ∧
    iter k 2218422034 ≠ iter k 19965798305 ∧
    iter k 4439699218 ≠ iter k 39957292961 ∧
    iter k 142064512786 ≠ iter k 1278580615073 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ940
