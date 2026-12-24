set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1877.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1877, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1877 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1877.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1877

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










/-- Cell 0 at j = 1877: u = 0 + 1877*2 = 3754, B = 2162386, arrivals 221/156. -/
theorem cell0_arrivals :
    iter 221 2162386 = 1 ∧ iter 156 19461473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162386 ↔ P 19461473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2162386 ≠ iter k 19461473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1877: u = 1 + 1877*4 = 7509, B = 4325266, arrivals 65/138. -/
theorem cell1_arrivals :
    iter 65 4325266 = 1 ∧ iter 138 38927393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4325266 ↔ P 38927393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4325266 ≠ iter k 38927393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1877: u = 7 + 1877*8 = 15023, B = 8653330, arrivals 120/120. -/
theorem cell2_arrivals :
    iter 120 8653330 = 1 ∧ iter 120 77879969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8653330 ↔ P 77879969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 86, value 8930. -/
theorem cell2_meet : iter 86 8653330 = iter 86 77879969 := by
  decide +kernel
/-- Cell 3 at j = 1877: u = 11 + 1877*16 = 30043, B = 17304850, arrivals 159/113. -/
theorem cell3_arrivals :
    iter 159 17304850 = 1 ∧ iter 113 155743649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17304850 ↔ P 155743649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17304850 = iter 158 155743649 := by
  decide +kernel
/-- Cell 4 at j = 1877: u = 19 + 1877*32 = 60083, B = 34607890, arrivals 122/187. -/
theorem cell4_arrivals :
    iter 122 34607890 = 1 ∧ iter 187 311471009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34607890 ↔ P 311471009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34607890 ≠ iter k 311471009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1877: u = 3 + 1877*64 = 120131, B = 69195538, arrivals 161/85. -/
theorem cell5_arrivals :
    iter 161 69195538 = 1 ∧ iter 85 622759841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69195538 ↔ P 622759841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 69195538 = iter 160 622759841 := by
  decide +kernel
/-- Cell 6 at j = 1877: u = 99 + 1877*128 = 240355, B = 138444562, arrivals 124/70. -/
theorem cell6_arrivals :
    iter 124 138444562 = 1 ∧ iter 70 1246001057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138444562 ↔ P 1246001057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 138444562 = iter 123 1246001057 := by
  decide +kernel
/-- Cell 7 at j = 1877: u = 35 + 1877*256 = 480547, B = 276795154, arrivals 79/155. -/
theorem cell7_arrivals :
    iter 79 276795154 = 1 ∧ iter 155 2491156385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276795154 ↔ P 2491156385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 154, value 2. -/
theorem cell7_meet : iter 154 276795154 = iter 154 2491156385 := by
  decide +kernel
/-- Cell 8 at j = 1877: u = 419 + 1877*512 = 961443, B = 553791250, arrivals 172/210. -/
theorem cell8_arrivals :
    iter 172 553791250 = 1 ∧ iter 210 4984121249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553791250 ↔ P 4984121249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 209, value 2. -/
theorem cell8_meet : iter 209 553791250 = iter 209 4984121249 := by
  decide +kernel
/-- Cell 9 at j = 1877: u = 675 + 1877*1024 = 1922723, B = 1107488530, arrivals 184/184. -/
theorem cell9_arrivals :
    iter 184 1107488530 = 1 ∧ iter 184 9967396769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107488530 ↔ P 9967396769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 23387465. -/
theorem cell9_meet : iter 23 1107488530 = iter 23 9967396769 := by
  decide +kernel
/-- Cell 10 at j = 1877: u = 163 + 1877*2048 = 3844259, B = 2214293266, arrivals 231/131. -/
theorem cell10_arrivals :
    iter 231 2214293266 = 1 ∧ iter 131 19928639393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2214293266 ↔ P 19928639393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 230, value 2. -/
theorem cell10_meet : iter 230 2214293266 = iter 230 19928639393 := by
  decide +kernel
/-- Cell 11 at j = 1877: u = 1187 + 1877*4096 = 7689379, B = 4429082386, arrivals 143/75. -/
theorem cell11_arrivals :
    iter 143 4429082386 = 1 ∧ iter 75 39861741473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4429082386 ↔ P 39861741473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 4429082386 = iter 142 39861741473 := by
  decide +kernel
/-- Cell 12 at j = 1877: u = 7331 + 1877*8192 = 15383715, B = 8861019922, arrivals 130/111. -/
theorem cell12_arrivals :
    iter 130 8861019922 = 1 ∧ iter 111 79749179297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8861019922 ↔ P 79749179297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8861019922 ≠ iter k 79749179297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1877: u = 3235 + 1877*16384 = 30756003, B = 17715457810, arrivals 234/169. -/
theorem cell13_arrivals :
    iter 234 17715457810 = 1 ∧ iter 169 159439120289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17715457810 ↔ P 159439120289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17715457810 ≠ iter k 159439120289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1877: u = 11427 + 1877*32768 = 61516963, B = 35433770770, arrivals 273/151. -/
theorem cell14_arrivals :
    iter 273 35433770770 = 1 ∧ iter 151 318903936929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35433770770 ↔ P 318903936929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 272, value 2. -/
theorem cell14_meet : iter 272 35433770770 = iter 272 318903936929 := by
  decide +kernel
/-- Cell 16 at j = 1877: u = 27811 + 1877*131072 = 246049955, B = 141724774162, arrivals 88/134. -/
theorem cell16_arrivals :
    iter 88 141724774162 = 1 ∧ iter 134 1275522967457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141724774162 ↔ P 1275522967457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 2. -/
theorem cell16_meet : iter 133 141724774162 = iter 133 1275522967457 := by
  decide +kernel
/-- Cell 17 at j = 1877: u = 224419 + 1877*262144 = 492268707, B = 283546775314, arrivals 203/173. -/
theorem cell17_arrivals :
    iter 203 283546775314 = 1 ∧ iter 173 2551920977825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283546775314 ↔ P 2551920977825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 202, value 2. -/
theorem cell17_meet : iter 202 283546775314 = iter 202 2551920977825 := by
  decide +kernel
/-- Cell 18 at j = 1877: u = 93347 + 1877*524288 = 984181923, B = 566888787730, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 566888787730 = 1 ∧ iter 136 5101999089569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566888787730 ↔ P 5101999089569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 2252234. -/
theorem cell18_meet : iter 75 566888787730 = iter 75 5101999089569 := by
  decide +kernel
/-- Cell 28 at j = 1877: u = 409824419 + 1877*452984832 = 850662354083, B = 489981515951890, arrivals 244/206. -/
theorem cell28_arrivals :
    iter 244 489981515951890 = 1 ∧ iter 206 4409833643567009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489981515951890 ↔ P 4409833643567009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 489981515951890 = iter 243 4409833643567009 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1877: [0, 1, 4, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2162386 ≠ iter k 19461473 ∧
    iter k 4325266 ≠ iter k 38927393 ∧
    iter k 34607890 ≠ iter k 311471009 ∧
    iter k 8861019922 ≠ iter k 79749179297 ∧
    iter k 17715457810 ≠ iter k 159439120289 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1877
