set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1985.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1985, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1985 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1985.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1985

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










/-- Cell 0 at j = 1985: u = 0 + 1985*2 = 3970, B = 2286802, arrivals 145/156. -/
theorem cell0_arrivals :
    iter 145 2286802 = 1 ∧ iter 156 20581217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2286802 ↔ P 20581217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2286802 ≠ iter k 20581217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1985: u = 1 + 1985*4 = 7941, B = 4574098, arrivals 73/108. -/
theorem cell1_arrivals :
    iter 73 4574098 = 1 ∧ iter 108 41166881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4574098 ↔ P 41166881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4574098 ≠ iter k 41166881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1985: u = 7 + 1985*8 = 15887, B = 9150994, arrivals 82/128. -/
theorem cell2_arrivals :
    iter 82 9150994 = 1 ∧ iter 128 82358945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9150994 ↔ P 82358945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9150994 = iter 127 82358945 := by
  decide +kernel
/-- Cell 3 at j = 1985: u = 11 + 1985*16 = 31771, B = 18300178, arrivals 159/140. -/
theorem cell3_arrivals :
    iter 159 18300178 = 1 ∧ iter 140 164701601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18300178 ↔ P 164701601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18300178 ≠ iter k 164701601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1985: u = 19 + 1985*32 = 63539, B = 36598546, arrivals 168/92. -/
theorem cell4_arrivals :
    iter 168 36598546 = 1 ∧ iter 92 329386913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36598546 ↔ P 329386913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 167, value 2. -/
theorem cell4_meet : iter 167 36598546 = iter 167 329386913 := by
  decide +kernel
/-- Cell 5 at j = 1985: u = 3 + 1985*64 = 127043, B = 73176850, arrivals 158/158. -/
theorem cell5_arrivals :
    iter 158 73176850 = 1 ∧ iter 158 658591649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73176850 ↔ P 658591649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 33416543. -/
theorem cell5_meet : iter 36 73176850 = iter 36 658591649 := by
  decide +kernel
/-- Cell 6 at j = 1985: u = 99 + 1985*128 = 254179, B = 146407186, arrivals 151/162. -/
theorem cell6_arrivals :
    iter 151 146407186 = 1 ∧ iter 162 1317664673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146407186 ↔ P 1317664673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 146407186 ≠ iter k 1317664673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1985: u = 35 + 1985*256 = 508195, B = 292720402, arrivals 63/63. -/
theorem cell7_arrivals :
    iter 63 292720402 = 1 ∧ iter 63 2634483617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292720402 ↔ P 2634483617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 43957640. -/
theorem cell7_meet : iter 17 292720402 = iter 17 2634483617 := by
  decide +kernel
/-- Cell 8 at j = 1985: u = 419 + 1985*512 = 1016739, B = 585641746, arrivals 199/134. -/
theorem cell8_arrivals :
    iter 199 585641746 = 1 ∧ iter 134 5270775713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585641746 ↔ P 5270775713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 585641746 ≠ iter k 5270775713 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1985: u = 675 + 1985*1024 = 2033315, B = 1171189522, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1171189522 = 1 ∧ iter 173 10540705697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171189522 ↔ P 10540705697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 166945556. -/
theorem cell9_meet : iter 25 1171189522 = iter 25 10540705697 := by
  decide +kernel
/-- Cell 10 at j = 1985: u = 163 + 1985*2048 = 4065443, B = 2341695250, arrivals 155/136. -/
theorem cell10_arrivals :
    iter 155 2341695250 = 1 ∧ iter 136 21075257249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2341695250 ↔ P 21075257249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2341695250 ≠ iter k 21075257249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1985: u = 1187 + 1985*4096 = 8131747, B = 4683886354, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4683886354 = 1 ∧ iter 137 42154977185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4683886354 ↔ P 42154977185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 31296467. -/
theorem cell11_meet : iter 31 4683886354 = iter 31 42154977185 := by
  decide +kernel
/-- Cell 12 at j = 1985: u = 7331 + 1985*8192 = 16268451, B = 9370627858, arrivals 92/241. -/
theorem cell12_arrivals :
    iter 92 9370627858 = 1 ∧ iter 241 84335650721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9370627858 ↔ P 84335650721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9370627858 ≠ iter k 84335650721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1985: u = 3235 + 1985*16384 = 32525475, B = 18734673682, arrivals 123/166. -/
theorem cell13_arrivals :
    iter 123 18734673682 = 1 ∧ iter 166 168612063137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18734673682 ↔ P 168612063137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18734673682 ≠ iter k 168612063137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1985: u = 11427 + 1985*32768 = 65055907, B = 37472202514, arrivals 102/121. -/
theorem cell14_arrivals :
    iter 102 37472202514 = 1 ∧ iter 121 337249822625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37472202514 ↔ P 337249822625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37472202514 ≠ iter k 337249822625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1985: u = 27811 + 1985*131072 = 260205731, B = 149878501138, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 149878501138 = 1 ∧ iter 161 1348906510241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149878501138 ↔ P 1348906510241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 2349794. -/
theorem cell16_meet : iter 54 149878501138 = iter 54 1348906510241 := by
  decide +kernel
/-- Cell 17 at j = 1985: u = 224419 + 1985*262144 = 520580259, B = 299854229266, arrivals 143/170. -/
theorem cell17_arrivals :
    iter 143 299854229266 = 1 ∧ iter 170 2698688063393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299854229266 ↔ P 2698688063393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 299854229266 ≠ iter k 2698688063393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1985: u = 93347 + 1985*524288 = 1040805027, B = 599503695634, arrivals 182/201. -/
theorem cell18_arrivals :
    iter 182 599503695634 = 1 ∧ iter 201 5395533260705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599503695634 ↔ P 5395533260705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 599503695634 ≠ iter k 5395533260705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1985: u = 409824419 + 1985*452984832 = 899584715939, B = 518160796380946, arrivals 176/176. -/
theorem cell28_arrivals :
    iter 176 518160796380946 = 1 ∧ iter 176 4663447167428513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518160796380946 ↔ P 4663447167428513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 16247438237. -/
theorem cell28_meet : iter 53 518160796380946 = iter 53 4663447167428513 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 1985: [0, 1, 3, 6, 8, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2286802 ≠ iter k 20581217 ∧
    iter k 4574098 ≠ iter k 41166881 ∧
    iter k 18300178 ≠ iter k 164701601 ∧
    iter k 146407186 ≠ iter k 1317664673 ∧
    iter k 585641746 ≠ iter k 5270775713 ∧
    iter k 2341695250 ≠ iter k 21075257249 ∧
    iter k 9370627858 ≠ iter k 84335650721 ∧
    iter k 18734673682 ≠ iter k 168612063137 ∧
    iter k 37472202514 ≠ iter k 337249822625 ∧
    iter k 299854229266 ≠ iter k 2698688063393 ∧
    iter k 599503695634 ≠ iter k 5395533260705 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1985
