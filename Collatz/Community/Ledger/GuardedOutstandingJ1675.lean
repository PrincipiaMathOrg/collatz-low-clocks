set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1675.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1675, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1675 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1675.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1675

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










/-- Cell 0 at j = 1675: u = 0 + 1675*2 = 3350, B = 1929682, arrivals 51/216. -/
theorem cell0_arrivals :
    iter 51 1929682 = 1 ∧ iter 216 17367137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1929682 ↔ P 17367137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1929682 ≠ iter k 17367137 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1675: u = 1 + 1675*4 = 6701, B = 3859858, arrivals 84/84. -/
theorem cell1_arrivals :
    iter 84 3859858 = 1 ∧ iter 84 34738721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3859858 ↔ P 34738721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 62, value 173. -/
theorem cell1_meet : iter 62 3859858 = iter 62 34738721 := by
  decide +kernel
/-- Cell 2 at j = 1675: u = 7 + 1675*8 = 13407, B = 7722514, arrivals 77/207. -/
theorem cell2_arrivals :
    iter 77 7722514 = 1 ∧ iter 207 69502625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7722514 ↔ P 69502625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 206, value 2. -/
theorem cell2_meet : iter 206 7722514 = iter 206 69502625 := by
  decide +kernel
/-- Cell 3 at j = 1675: u = 11 + 1675*16 = 26811, B = 15443218, arrivals 124/227. -/
theorem cell3_arrivals :
    iter 124 15443218 = 1 ∧ iter 227 138988961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15443218 ↔ P 138988961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15443218 ≠ iter k 138988961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1675: u = 19 + 1675*32 = 53619, B = 30884626, arrivals 125/155. -/
theorem cell4_arrivals :
    iter 125 30884626 = 1 ∧ iter 155 277961633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30884626 ↔ P 277961633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 30884626 = iter 154 277961633 := by
  decide +kernel
/-- Cell 5 at j = 1675: u = 3 + 1675*64 = 107203, B = 61749010, arrivals 110/110. -/
theorem cell5_arrivals :
    iter 110 61749010 = 1 ∧ iter 110 555741089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61749010 ↔ P 555741089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 8354954. -/
theorem cell5_meet : iter 33 61749010 = iter 33 555741089 := by
  decide +kernel
/-- Cell 6 at j = 1675: u = 99 + 1675*128 = 214499, B = 123551506, arrivals 127/165. -/
theorem cell6_arrivals :
    iter 127 123551506 = 1 ∧ iter 165 1111963553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123551506 ↔ P 1111963553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 123551506 = iter 164 1111963553 := by
  decide +kernel
/-- Cell 7 at j = 1675: u = 35 + 1675*256 = 428835, B = 247009042, arrivals 128/58. -/
theorem cell7_arrivals :
    iter 128 247009042 = 1 ∧ iter 58 2223081377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247009042 ↔ P 2223081377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 127, value 2. -/
theorem cell7_meet : iter 127 247009042 = iter 127 2223081377 := by
  decide +kernel
/-- Cell 8 at j = 1675: u = 419 + 1675*512 = 858019, B = 494219026, arrivals 159/83. -/
theorem cell8_arrivals :
    iter 159 494219026 = 1 ∧ iter 83 4447971233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494219026 ↔ P 4447971233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 158, value 2. -/
theorem cell8_meet : iter 158 494219026 = iter 158 4447971233 := by
  decide +kernel
/-- Cell 9 at j = 1675: u = 675 + 1675*1024 = 1715875, B = 988344082, arrivals 130/187. -/
theorem cell9_arrivals :
    iter 130 988344082 = 1 ∧ iter 187 8895096737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988344082 ↔ P 8895096737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 988344082 ≠ iter k 8895096737 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1675: u = 163 + 1675*2048 = 3430563, B = 1976004370, arrivals 131/177. -/
theorem cell10_arrivals :
    iter 131 1976004370 = 1 ∧ iter 177 17784039329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1976004370 ↔ P 17784039329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 1976004370 = iter 176 17784039329 := by
  decide +kernel
/-- Cell 11 at j = 1675: u = 1187 + 1675*4096 = 6861987, B = 3952504594, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 3952504594 = 1 ∧ iter 116 35572541345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3952504594 ↔ P 35572541345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 132347. -/
theorem cell11_meet : iter 64 3952504594 = iter 64 35572541345 := by
  decide +kernel
/-- Cell 12 at j = 1675: u = 7331 + 1675*8192 = 13728931, B = 7907864338, arrivals 190/133. -/
theorem cell12_arrivals :
    iter 190 7907864338 = 1 ∧ iter 133 71170779041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7907864338 ↔ P 71170779041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7907864338 ≠ iter k 71170779041 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1675: u = 3235 + 1675*16384 = 27446435, B = 15809146642, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 15809146642 = 1 ∧ iter 134 142282319777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15809146642 ↔ P 142282319777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 119, value 38. -/
theorem cell13_meet : iter 119 15809146642 = iter 119 142282319777 := by
  decide +kernel
/-- Cell 14 at j = 1675: u = 11427 + 1675*32768 = 54897827, B = 31621148434, arrivals 154/135. -/
theorem cell14_arrivals :
    iter 154 31621148434 = 1 ∧ iter 135 284590335905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31621148434 ↔ P 284590335905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31621148434 ≠ iter k 284590335905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1675: u = 27811 + 1675*131072 = 219573411, B = 126474284818, arrivals 137/286. -/
theorem cell16_arrivals :
    iter 137 126474284818 = 1 ∧ iter 286 1138268563361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126474284818 ↔ P 1138268563361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126474284818 ≠ iter k 1138268563361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1675: u = 224419 + 1675*262144 = 439315619, B = 253045796626, arrivals 138/241. -/
theorem cell17_arrivals :
    iter 138 253045796626 = 1 ∧ iter 241 2277412169633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253045796626 ↔ P 2277412169633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 253045796626 ≠ iter k 2277412169633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1675: u = 93347 + 1675*524288 = 878275747, B = 505886830354, arrivals 139/223. -/
theorem cell18_arrivals :
    iter 139 505886830354 = 1 ∧ iter 223 4552981473185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505886830354 ↔ P 4552981473185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 505886830354 = iter 222 4552981473185 := by
  decide +kernel
/-- Cell 28 at j = 1675: u = 409824419 + 1675*452984832 = 759159418019, B = 437275824779026, arrivals 247/285. -/
theorem cell28_arrivals :
    iter 247 437275824779026 = 1 ∧ iter 285 3935482423011233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437275824779026 ↔ P 3935482423011233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 284, value 2. -/
theorem cell28_meet : iter 284 437275824779026 = iter 284 3935482423011233 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1675: [0, 3, 9, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1929682 ≠ iter k 17367137 ∧
    iter k 15443218 ≠ iter k 138988961 ∧
    iter k 988344082 ≠ iter k 8895096737 ∧
    iter k 7907864338 ≠ iter k 71170779041 ∧
    iter k 31621148434 ≠ iter k 284590335905 ∧
    iter k 126474284818 ≠ iter k 1138268563361 ∧
    iter k 253045796626 ≠ iter k 2277412169633 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1675
