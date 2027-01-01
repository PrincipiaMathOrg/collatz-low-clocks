set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3019.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3019, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3019 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3019.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3019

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










/-- Cell 0 at j = 3019: u = 0 + 3019*2 = 6038, B = 3477970, arrivals 209/106. -/
theorem cell0_arrivals :
    iter 209 3477970 = 1 ∧ iter 106 31301729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3477970 ↔ P 31301729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3477970 ≠ iter k 31301729 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3019: u = 1 + 3019*4 = 12077, B = 6956434, arrivals 118/156. -/
theorem cell1_arrivals :
    iter 118 6956434 = 1 ∧ iter 156 62607905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6956434 ↔ P 62607905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6956434 = iter 155 62607905 := by
  decide +kernel
/-- Cell 2 at j = 3019: u = 7 + 3019*8 = 24159, B = 13915666, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 13915666 = 1 ∧ iter 108 125240993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13915666 ↔ P 125240993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 30, value 557885. -/
theorem cell2_meet : iter 30 13915666 = iter 30 125240993 := by
  decide +kernel
/-- Cell 3 at j = 3019: u = 11 + 3019*16 = 48315, B = 27829522, arrivals 166/109. -/
theorem cell3_arrivals :
    iter 166 27829522 = 1 ∧ iter 109 250465697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27829522 ↔ P 250465697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27829522 ≠ iter k 250465697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3019: u = 19 + 3019*32 = 96627, B = 55657234, arrivals 167/194. -/
theorem cell4_arrivals :
    iter 167 55657234 = 1 ∧ iter 194 500915105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55657234 ↔ P 500915105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55657234 ≠ iter k 500915105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3019: u = 3 + 3019*64 = 193219, B = 111294226, arrivals 122/157. -/
theorem cell5_arrivals :
    iter 122 111294226 = 1 ∧ iter 157 1001648033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111294226 ↔ P 1001648033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 111294226 ≠ iter k 1001648033 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3019: u = 99 + 3019*128 = 386531, B = 222641938, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 222641938 = 1 ∧ iter 169 2003777441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222641938 ↔ P 2003777441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 1196. -/
theorem cell6_meet : iter 92 222641938 = iter 92 2003777441 := by
  decide +kernel
/-- Cell 7 at j = 3019: u = 35 + 3019*256 = 772899, B = 445189906, arrivals 113/151. -/
theorem cell7_arrivals :
    iter 113 445189906 = 1 ∧ iter 151 4006709153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445189906 ↔ P 4006709153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 445189906 = iter 150 4006709153 := by
  decide +kernel
/-- Cell 8 at j = 3019: u = 419 + 3019*512 = 1546147, B = 890580754, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 890580754 = 1 ∧ iter 141 8015226785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890580754 ↔ P 8015226785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 6354497. -/
theorem cell8_meet : iter 42 890580754 = iter 42 8015226785 := by
  decide +kernel
/-- Cell 9 at j = 3019: u = 675 + 3019*1024 = 3092131, B = 1781067538, arrivals 218/172. -/
theorem cell9_arrivals :
    iter 218 1781067538 = 1 ∧ iter 172 16029607841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1781067538 ↔ P 16029607841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1781067538 = iter 217 16029607841 := by
  decide +kernel
/-- Cell 10 at j = 3019: u = 163 + 3019*2048 = 6183075, B = 3561451282, arrivals 219/219. -/
theorem cell10_arrivals :
    iter 219 3561451282 = 1 ∧ iter 219 32053061537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3561451282 ↔ P 32053061537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 941177. -/
theorem cell10_meet : iter 42 3561451282 = iter 42 32053061537 := by
  decide +kernel
/-- Cell 11 at j = 3019: u = 1187 + 3019*4096 = 12367011, B = 7123398418, arrivals 117/166. -/
theorem cell11_arrivals :
    iter 117 7123398418 = 1 ∧ iter 166 64110585761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7123398418 ↔ P 64110585761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7123398418 ≠ iter k 64110585761 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3019: u = 7331 + 3019*8192 = 24738979, B = 14249651986, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 14249651986 = 1 ∧ iter 118 128246867873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14249651986 ↔ P 128246867873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 794333. -/
theorem cell12_meet : iter 49 14249651986 = iter 49 128246867873 := by
  decide +kernel
/-- Cell 13 at j = 3019: u = 3235 + 3019*16384 = 49466531, B = 28492721938, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 28492721938 = 1 ∧ iter 119 256434497441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28492721938 ↔ P 256434497441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 77, value 9434. -/
theorem cell13_meet : iter 77 28492721938 = iter 77 256434497441 := by
  decide +kernel
/-- Cell 14 at j = 3019: u = 11427 + 3019*32768 = 98938019, B = 56988299026, arrivals 120/166. -/
theorem cell14_arrivals :
    iter 120 56988299026 = 1 ∧ iter 166 512894691233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56988299026 ↔ P 512894691233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 56988299026 = iter 165 512894691233 := by
  decide +kernel
/-- Cell 16 at j = 3019: u = 27811 + 3019*131072 = 395734179, B = 227942887186, arrivals 171/122. -/
theorem cell16_arrivals :
    iter 171 227942887186 = 1 ∧ iter 122 2051485984673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227942887186 ↔ P 2051485984673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 227942887186 ≠ iter k 2051485984673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3019: u = 224419 + 3019*262144 = 791637155, B = 455983001362, arrivals 123/180. -/
theorem cell17_arrivals :
    iter 123 455983001362 = 1 ∧ iter 180 4103847012257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455983001362 ↔ P 4103847012257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 455983001362 ≠ iter k 4103847012257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3019: u = 93347 + 3019*524288 = 1582918819, B = 911761239826, arrivals 162/208. -/
theorem cell18_arrivals :
    iter 162 911761239826 = 1 ∧ iter 208 8205851158433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911761239826 ↔ P 8205851158433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 911761239826 = iter 207 8205851158433 := by
  decide +kernel
/-- Cell 28 at j = 3019: u = 409824419 + 3019*452984832 = 1367971032227, B = 787951314562834, arrivals 148/270. -/
theorem cell28_arrivals :
    iter 148 787951314562834 = 1 ∧ iter 270 7091561831065505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787951314562834 ↔ P 7091561831065505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 787951314562834 = iter 269 7091561831065505 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3019: [0, 3, 4, 5, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3477970 ≠ iter k 31301729 ∧
    iter k 27829522 ≠ iter k 250465697 ∧
    iter k 55657234 ≠ iter k 500915105 ∧
    iter k 111294226 ≠ iter k 1001648033 ∧
    iter k 7123398418 ≠ iter k 64110585761 ∧
    iter k 227942887186 ≠ iter k 2051485984673 ∧
    iter k 455983001362 ≠ iter k 4103847012257 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3019
