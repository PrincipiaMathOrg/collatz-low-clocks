set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1767.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1767, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1767 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1767.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1767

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










/-- Cell 0 at j = 1767: u = 0 + 1767*2 = 3534, B = 2035666, arrivals 148/148. -/
theorem cell0_arrivals :
    iter 148 2035666 = 1 ∧ iter 148 18320993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2035666 ↔ P 18320993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 18, value 458543. -/
theorem cell0_meet : iter 18 2035666 = iter 18 18320993 := by
  decide +kernel
/-- Cell 1 at j = 1767: u = 1 + 1767*4 = 7069, B = 4071826, arrivals 46/111. -/
theorem cell1_arrivals :
    iter 46 4071826 = 1 ∧ iter 111 36646433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4071826 ↔ P 36646433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4071826 ≠ iter k 36646433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1767: u = 7 + 1767*8 = 14143, B = 8146450, arrivals 93/112. -/
theorem cell2_arrivals :
    iter 93 8146450 = 1 ∧ iter 112 73318049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8146450 ↔ P 73318049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8146450 ≠ iter k 73318049 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1767: u = 11 + 1767*16 = 28283, B = 16291090, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16291090 = 1 ∧ iter 151 146619809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16291090 ↔ P 146619809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 3449. -/
theorem cell3_meet : iter 55 16291090 = iter 55 146619809 := by
  decide +kernel
/-- Cell 4 at j = 1767: u = 19 + 1767*32 = 56563, B = 32580370, arrivals 152/171. -/
theorem cell4_arrivals :
    iter 152 32580370 = 1 ∧ iter 171 293223329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32580370 ↔ P 293223329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32580370 ≠ iter k 293223329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1767: u = 3 + 1767*64 = 113091, B = 65140498, arrivals 134/96. -/
theorem cell5_arrivals :
    iter 134 65140498 = 1 ∧ iter 96 586264481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65140498 ↔ P 586264481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 65140498 = iter 133 586264481 := by
  decide +kernel
/-- Cell 6 at j = 1767: u = 99 + 1767*128 = 226275, B = 130334482, arrivals 135/154. -/
theorem cell6_arrivals :
    iter 135 130334482 = 1 ∧ iter 154 1173010337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130334482 ↔ P 1173010337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 130334482 ≠ iter k 1173010337 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1767: u = 35 + 1767*256 = 452387, B = 260574994, arrivals 136/90. -/
theorem cell7_arrivals :
    iter 136 260574994 = 1 ∧ iter 90 2345174945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260574994 ↔ P 2345174945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 260574994 = iter 135 2345174945 := by
  decide +kernel
/-- Cell 8 at j = 1767: u = 419 + 1767*512 = 905123, B = 521350930, arrivals 53/140. -/
theorem cell8_arrivals :
    iter 53 521350930 = 1 ∧ iter 140 4692158369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521350930 ↔ P 4692158369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 521350930 ≠ iter k 4692158369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1767: u = 675 + 1767*1024 = 1810083, B = 1042607890, arrivals 138/195. -/
theorem cell9_arrivals :
    iter 138 1042607890 = 1 ∧ iter 195 9383471009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042607890 ↔ P 9383471009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1042607890 ≠ iter k 9383471009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1767: u = 163 + 1767*2048 = 3618979, B = 2084531986, arrivals 158/139. -/
theorem cell10_arrivals :
    iter 158 2084531986 = 1 ∧ iter 139 18760787873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2084531986 ↔ P 18760787873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2084531986 ≠ iter k 18760787873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1767: u = 1187 + 1767*4096 = 7238819, B = 4169559826, arrivals 121/216. -/
theorem cell11_arrivals :
    iter 121 4169559826 = 1 ∧ iter 216 37526038433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4169559826 ↔ P 37526038433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4169559826 ≠ iter k 37526038433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1767: u = 7331 + 1767*8192 = 14482595, B = 8341974802, arrivals 160/122. -/
theorem cell12_arrivals :
    iter 160 8341974802 = 1 ∧ iter 122 75077773217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8341974802 ↔ P 75077773217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 8341974802 = iter 159 75077773217 := by
  decide +kernel
/-- Cell 13 at j = 1767: u = 3235 + 1767*16384 = 28953763, B = 16677367570, arrivals 245/142. -/
theorem cell13_arrivals :
    iter 245 16677367570 = 1 ∧ iter 142 150096308129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16677367570 ↔ P 150096308129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16677367570 ≠ iter k 150096308129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1767: u = 11427 + 1767*32768 = 57912483, B = 33357590290, arrivals 162/192. -/
theorem cell14_arrivals :
    iter 162 33357590290 = 1 ∧ iter 192 300218312609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33357590290 ↔ P 300218312609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 191, value 2. -/
theorem cell14_meet : iter 191 33357590290 = iter 191 300218312609 := by
  decide +kernel
/-- Cell 16 at j = 1767: u = 27811 + 1767*131072 = 231632035, B = 133420052242, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 133420052242 = 1 ∧ iter 145 1200780470177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133420052242 ↔ P 1200780470177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 26443955. -/
theorem cell16_meet : iter 44 133420052242 = iter 44 1200780470177 := by
  decide +kernel
/-- Cell 17 at j = 1767: u = 224419 + 1767*262144 = 463432867, B = 266937331474, arrivals 165/268. -/
theorem cell17_arrivals :
    iter 165 266937331474 = 1 ∧ iter 268 2402435983265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266937331474 ↔ P 2402435983265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 266937331474 ≠ iter k 2402435983265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1767: u = 93347 + 1767*524288 = 926510243, B = 533669900050, arrivals 147/109. -/
theorem cell18_arrivals :
    iter 147 533669900050 = 1 ∧ iter 109 4803029100449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 533669900050 ↔ P 4803029100449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 146, value 2. -/
theorem cell18_meet : iter 146 533669900050 = iter 146 4803029100449 := by
  decide +kernel
/-- Cell 28 at j = 1767: u = 409824419 + 1767*452984832 = 800834022563, B = 461280396996370, arrivals 152/236. -/
theorem cell28_arrivals :
    iter 152 461280396996370 = 1 ∧ iter 236 4151523572967329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461280396996370 ↔ P 4151523572967329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 461280396996370 = iter 235 4151523572967329 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1767: [1, 2, 4, 6, 8, 9, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4071826 ≠ iter k 36646433 ∧
    iter k 8146450 ≠ iter k 73318049 ∧
    iter k 32580370 ≠ iter k 293223329 ∧
    iter k 130334482 ≠ iter k 1173010337 ∧
    iter k 521350930 ≠ iter k 4692158369 ∧
    iter k 1042607890 ≠ iter k 9383471009 ∧
    iter k 2084531986 ≠ iter k 18760787873 ∧
    iter k 4169559826 ≠ iter k 37526038433 ∧
    iter k 16677367570 ≠ iter k 150096308129 ∧
    iter k 266937331474 ≠ iter k 2402435983265 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1767
