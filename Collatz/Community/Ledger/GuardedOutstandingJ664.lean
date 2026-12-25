set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 664.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 664, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 664 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 664.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ664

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










/-- Cell 0 at j = 664: u = 0 + 664*2 = 1328, B = 765010, arrivals 126/145. -/
theorem cell0_arrivals :
    iter 126 765010 = 1 ∧ iter 145 6885089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765010 ↔ P 6885089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 765010 ≠ iter k 6885089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 664: u = 1 + 664*4 = 2657, B = 1530514, arrivals 146/119. -/
theorem cell1_arrivals :
    iter 146 1530514 = 1 ∧ iter 119 13774625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1530514 ↔ P 13774625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1530514 ≠ iter k 13774625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 664: u = 7 + 664*8 = 5319, B = 3063826, arrivals 101/147. -/
theorem cell2_arrivals :
    iter 101 3063826 = 1 ∧ iter 147 27574433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3063826 ↔ P 27574433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 3063826 = iter 146 27574433 := by
  decide +kernel
/-- Cell 3 at j = 664: u = 11 + 664*16 = 10635, B = 6125842, arrivals 121/232. -/
theorem cell3_arrivals :
    iter 121 6125842 = 1 ∧ iter 232 55132577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6125842 ↔ P 55132577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6125842 ≠ iter k 55132577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 664: u = 19 + 664*32 = 21267, B = 12249874, arrivals 73/73. -/
theorem cell4_arrivals :
    iter 73 12249874 = 1 ∧ iter 73 110248865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12249874 ↔ P 110248865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 689834. -/
theorem cell4_meet : iter 20 12249874 = iter 20 110248865 := by
  decide +kernel
/-- Cell 5 at j = 664: u = 3 + 664*64 = 42499, B = 24479506, arrivals 85/85. -/
theorem cell5_arrivals :
    iter 85 24479506 = 1 ∧ iter 85 220315553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24479506 ↔ P 220315553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 310520. -/
theorem cell5_meet : iter 38 24479506 = iter 38 220315553 := by
  decide +kernel
/-- Cell 6 at j = 664: u = 99 + 664*128 = 85091, B = 49012498, arrivals 151/86. -/
theorem cell6_arrivals :
    iter 151 49012498 = 1 ∧ iter 86 441112481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49012498 ↔ P 441112481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 49012498 ≠ iter k 441112481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 664: u = 35 + 664*256 = 170019, B = 97931026, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 97931026 = 1 ∧ iter 160 881379233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97931026 ↔ P 881379233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9804161. -/
theorem cell7_meet : iter 16 97931026 = iter 16 881379233 := by
  decide +kernel
/-- Cell 8 at j = 664: u = 419 + 664*512 = 340387, B = 196062994, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 196062994 = 1 ∧ iter 153 1764566945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196062994 ↔ P 1764566945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 14721329. -/
theorem cell8_meet : iter 18 196062994 = iter 18 1764566945 := by
  decide +kernel
/-- Cell 9 at j = 664: u = 675 + 664*1024 = 680611, B = 392032018, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 392032018 = 1 ∧ iter 135 3528288161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392032018 ↔ P 3528288161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 13970414. -/
theorem cell9_meet : iter 27 392032018 = iter 27 3528288161 := by
  decide +kernel
/-- Cell 10 at j = 664: u = 163 + 664*2048 = 1360035, B = 783380242, arrivals 101/136. -/
theorem cell10_arrivals :
    iter 101 783380242 = 1 ∧ iter 136 7050422177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783380242 ↔ P 7050422177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 783380242 ≠ iter k 7050422177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 664: u = 1187 + 664*4096 = 2720931, B = 1567256338, arrivals 156/148. -/
theorem cell11_arrivals :
    iter 156 1567256338 = 1 ∧ iter 148 14105307041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1567256338 ↔ P 14105307041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 155, value 2. -/
theorem cell11_meet : iter 155 1567256338 = iter 155 14105307041 := by
  decide +kernel
/-- Cell 12 at j = 664: u = 7331 + 664*8192 = 5446819, B = 3137367826, arrivals 92/157. -/
theorem cell12_arrivals :
    iter 92 3137367826 = 1 ∧ iter 157 28236310433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3137367826 ↔ P 28236310433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3137367826 ≠ iter k 28236310433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 664: u = 3235 + 664*16384 = 10882211, B = 6268153618, arrivals 139/185. -/
theorem cell13_arrivals :
    iter 139 6268153618 = 1 ∧ iter 185 56413382561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6268153618 ↔ P 56413382561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 6268153618 = iter 184 56413382561 := by
  decide +kernel
/-- Cell 14 at j = 664: u = 11427 + 664*32768 = 21769379, B = 12539162386, arrivals 159/178. -/
theorem cell14_arrivals :
    iter 159 12539162386 = 1 ∧ iter 178 112852461473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12539162386 ↔ P 112852461473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12539162386 ≠ iter k 112852461473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 664: u = 27811 + 664*131072 = 87059619, B = 50146340626, arrivals 207/142. -/
theorem cell16_arrivals :
    iter 207 50146340626 = 1 ∧ iter 142 451317065633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50146340626 ↔ P 451317065633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 50146340626 ≠ iter k 451317065633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 664: u = 224419 + 664*262144 = 174288035, B = 100389908242, arrivals 108/143. -/
theorem cell17_arrivals :
    iter 108 100389908242 = 1 ∧ iter 143 903509174177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100389908242 ↔ P 903509174177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 100389908242 ≠ iter k 903509174177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 664: u = 93347 + 664*524288 = 348220579, B = 200575053586, arrivals 109/98. -/
theorem cell18_arrivals :
    iter 109 200575053586 = 1 ∧ iter 98 1805175482273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200575053586 ↔ P 1805175482273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 200575053586 ≠ iter k 1805175482273 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 664: u = 409824419 + 664*452984832 = 301191752867, B = 173486449651474, arrivals 168/298. -/
theorem cell28_arrivals :
    iter 168 173486449651474 = 1 ∧ iter 298 1561378046863265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173486449651474 ↔ P 1561378046863265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 297, value 2. -/
theorem cell28_meet : iter 297 173486449651474 = iter 297 1561378046863265 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 664: [0, 1, 3, 6, 10, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 765010 ≠ iter k 6885089 ∧
    iter k 1530514 ≠ iter k 13774625 ∧
    iter k 6125842 ≠ iter k 55132577 ∧
    iter k 49012498 ≠ iter k 441112481 ∧
    iter k 783380242 ≠ iter k 7050422177 ∧
    iter k 3137367826 ≠ iter k 28236310433 ∧
    iter k 12539162386 ≠ iter k 112852461473 ∧
    iter k 50146340626 ≠ iter k 451317065633 ∧
    iter k 100389908242 ≠ iter k 903509174177 ∧
    iter k 200575053586 ≠ iter k 1805175482273 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ664
