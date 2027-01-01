set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1380.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1380, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1380 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1380.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1380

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










/-- Cell 0 at j = 1380: u = 0 + 1380*2 = 2760, B = 1589842, arrivals 116/97. -/
theorem cell0_arrivals :
    iter 116 1589842 = 1 ∧ iter 97 14308577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1589842 ↔ P 14308577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1589842 ≠ iter k 14308577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1380: u = 1 + 1380*4 = 5521, B = 3180178, arrivals 71/174. -/
theorem cell1_arrivals :
    iter 71 3180178 = 1 ∧ iter 174 28621601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3180178 ↔ P 28621601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3180178 ≠ iter k 28621601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1380: u = 7 + 1380*8 = 11047, B = 6363154, arrivals 72/148. -/
theorem cell2_arrivals :
    iter 72 6363154 = 1 ∧ iter 148 57268385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6363154 ↔ P 57268385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 6363154 = iter 147 57268385 := by
  decide +kernel
/-- Cell 3 at j = 1380: u = 11 + 1380*16 = 22091, B = 12724498, arrivals 176/119. -/
theorem cell3_arrivals :
    iter 176 12724498 = 1 ∧ iter 119 114520481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12724498 ↔ P 114520481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12724498 ≠ iter k 114520481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1380: u = 19 + 1380*32 = 44179, B = 25447186, arrivals 242/74. -/
theorem cell4_arrivals :
    iter 242 25447186 = 1 ∧ iter 74 229024673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25447186 ↔ P 229024673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 241, value 2. -/
theorem cell4_meet : iter 241 25447186 = iter 241 229024673 := by
  decide +kernel
/-- Cell 5 at j = 1380: u = 3 + 1380*64 = 88323, B = 50874130, arrivals 121/75. -/
theorem cell5_arrivals :
    iter 121 50874130 = 1 ∧ iter 75 457867169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50874130 ↔ P 457867169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 120, value 2. -/
theorem cell5_meet : iter 120 50874130 = iter 120 457867169 := by
  decide +kernel
/-- Cell 6 at j = 1380: u = 99 + 1380*128 = 176739, B = 101801746, arrivals 152/187. -/
theorem cell6_arrivals :
    iter 152 101801746 = 1 ∧ iter 187 916215713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101801746 ↔ P 916215713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101801746 ≠ iter k 916215713 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1380: u = 35 + 1380*256 = 353315, B = 203509522, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 203509522 = 1 ∧ iter 180 1831585697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203509522 ↔ P 1831585697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20373932. -/
theorem cell7_meet : iter 16 203509522 = iter 16 1831585697 := by
  decide +kernel
/-- Cell 8 at j = 1380: u = 419 + 1380*512 = 706979, B = 407219986, arrivals 135/181. -/
theorem cell8_arrivals :
    iter 135 407219986 = 1 ∧ iter 181 3664979873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407219986 ↔ P 3664979873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 407219986 = iter 180 3664979873 := by
  decide +kernel
/-- Cell 9 at j = 1380: u = 675 + 1380*1024 = 1413795, B = 814346002, arrivals 228/209. -/
theorem cell9_arrivals :
    iter 228 814346002 = 1 ∧ iter 209 7329114017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814346002 ↔ P 7329114017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 814346002 ≠ iter k 7329114017 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1380: u = 163 + 1380*2048 = 2826403, B = 1628008210, arrivals 118/126. -/
theorem cell10_arrivals :
    iter 118 1628008210 = 1 ∧ iter 126 14652073889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1628008210 ↔ P 14652073889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 1628008210 = iter 125 14652073889 := by
  decide +kernel
/-- Cell 11 at j = 1380: u = 1187 + 1380*4096 = 5653667, B = 3256512274, arrivals 249/81. -/
theorem cell11_arrivals :
    iter 249 3256512274 = 1 ∧ iter 81 29308610465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3256512274 ↔ P 29308610465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 3256512274 = iter 248 29308610465 := by
  decide +kernel
/-- Cell 12 at j = 1380: u = 7331 + 1380*8192 = 11312291, B = 6515879698, arrivals 158/139. -/
theorem cell12_arrivals :
    iter 158 6515879698 = 1 ∧ iter 139 58642917281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6515879698 ↔ P 58642917281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6515879698 ≠ iter k 58642917281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1380: u = 3235 + 1380*16384 = 22613155, B = 13025177362, arrivals 224/186. -/
theorem cell13_arrivals :
    iter 224 13025177362 = 1 ∧ iter 186 117226596257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13025177362 ↔ P 117226596257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 13025177362 = iter 223 117226596257 := by
  decide +kernel
/-- Cell 14 at j = 1380: u = 11427 + 1380*32768 = 45231267, B = 26053209874, arrivals 122/122. -/
theorem cell14_arrivals :
    iter 122 26053209874 = 1 ∧ iter 122 234478888865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26053209874 ↔ P 234478888865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 59, value 27915821. -/
theorem cell14_meet : iter 59 26053209874 = iter 59 234478888865 := by
  decide +kernel
/-- Cell 16 at j = 1380: u = 27811 + 1380*131072 = 180907171, B = 104202530578, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 104202530578 = 1 ∧ iter 189 937822775201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104202530578 ↔ P 937822775201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 247836233. -/
theorem cell16_meet : iter 42 104202530578 = iter 42 937822775201 := by
  decide +kernel
/-- Cell 17 at j = 1380: u = 224419 + 1380*262144 = 361983139, B = 208502288146, arrivals 255/190. -/
theorem cell17_arrivals :
    iter 255 208502288146 = 1 ∧ iter 190 1876520593313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208502288146 ↔ P 1876520593313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 208502288146 ≠ iter k 1876520593313 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1380: u = 93347 + 1380*524288 = 723610787, B = 416799813394, arrivals 229/172. -/
theorem cell18_arrivals :
    iter 229 416799813394 = 1 ∧ iter 172 3751198320545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416799813394 ↔ P 3751198320545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 416799813394 ≠ iter k 3751198320545 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1380: u = 409824419 + 1380*452984832 = 625528892579, B = 360304642125586, arrivals 204/215. -/
theorem cell28_arrivals :
    iter 204 360304642125586 = 1 ∧ iter 215 3242741779130273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360304642125586 ↔ P 3242741779130273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 360304642125586 ≠ iter k 3242741779130273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1380: [0, 1, 3, 6, 9, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1589842 ≠ iter k 14308577 ∧
    iter k 3180178 ≠ iter k 28621601 ∧
    iter k 12724498 ≠ iter k 114520481 ∧
    iter k 101801746 ≠ iter k 916215713 ∧
    iter k 814346002 ≠ iter k 7329114017 ∧
    iter k 6515879698 ≠ iter k 58642917281 ∧
    iter k 208502288146 ≠ iter k 1876520593313 ∧
    iter k 416799813394 ≠ iter k 3751198320545 ∧
    iter k 360304642125586 ≠ iter k 3242741779130273 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1380
