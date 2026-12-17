set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 292.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 292, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 292 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 292.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ292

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










/-- Cell 0 at j = 292: u = 0 + 292*2 = 584, B = 336466, arrivals 101/128. -/
theorem cell0_arrivals :
    iter 101 336466 = 1 ∧ iter 128 3028193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336466 ↔ P 3028193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 336466 ≠ iter k 3028193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 292: u = 1 + 292*4 = 1169, B = 673426, arrivals 75/148. -/
theorem cell1_arrivals :
    iter 75 673426 = 1 ∧ iter 148 6060833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673426 ↔ P 6060833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 673426 ≠ iter k 6060833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 292: u = 7 + 292*8 = 2343, B = 1349650, arrivals 144/141. -/
theorem cell2_arrivals :
    iter 144 1349650 = 1 ∧ iter 141 12146849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1349650 ↔ P 12146849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1349650 ≠ iter k 12146849 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 292: u = 11 + 292*16 = 4683, B = 2697490, arrivals 104/169. -/
theorem cell3_arrivals :
    iter 104 2697490 = 1 ∧ iter 169 24277409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2697490 ↔ P 24277409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2697490 ≠ iter k 24277409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 292: u = 19 + 292*32 = 9363, B = 5393170, arrivals 124/124. -/
theorem cell4_arrivals :
    iter 124 5393170 = 1 ∧ iter 124 48538529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5393170 ↔ P 48538529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 455564. -/
theorem cell4_meet : iter 21 5393170 = iter 21 48538529 := by
  decide +kernel
/-- Cell 5 at j = 292: u = 3 + 292*64 = 18691, B = 10766098, arrivals 152/87. -/
theorem cell5_arrivals :
    iter 152 10766098 = 1 ∧ iter 87 96894881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10766098 ↔ P 96894881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 10766098 ≠ iter k 96894881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 292: u = 99 + 292*128 = 37475, B = 21585682, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 21585682 = 1 ∧ iter 96 194271137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21585682 ↔ P 194271137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 344. -/
theorem cell6_meet : iter 73 21585682 = iter 73 194271137 := by
  decide +kernel
/-- Cell 7 at j = 292: u = 35 + 292*256 = 74787, B = 43077394, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 43077394 = 1 ∧ iter 100 387696545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43077394 ↔ P 387696545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4312604. -/
theorem cell7_meet : iter 16 43077394 = iter 16 387696545 := by
  decide +kernel
/-- Cell 8 at j = 292: u = 419 + 292*512 = 149923, B = 86355730, arrivals 147/66. -/
theorem cell8_arrivals :
    iter 147 86355730 = 1 ∧ iter 66 777201569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86355730 ↔ P 777201569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 86355730 ≠ iter k 777201569 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 292: u = 675 + 292*1024 = 299683, B = 172617490, arrivals 110/240. -/
theorem cell9_arrivals :
    iter 110 172617490 = 1 ∧ iter 240 1553557409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172617490 ↔ P 1553557409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 239, value 2. -/
theorem cell9_meet : iter 239 172617490 = iter 239 1553557409 := by
  decide +kernel
/-- Cell 10 at j = 292: u = 163 + 292*2048 = 598179, B = 344551186, arrivals 157/176. -/
theorem cell10_arrivals :
    iter 157 344551186 = 1 ∧ iter 176 3100960673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344551186 ↔ P 3100960673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 344551186 ≠ iter k 3100960673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 292: u = 1187 + 292*4096 = 1197219, B = 689598226, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 689598226 = 1 ∧ iter 196 6206384033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689598226 ↔ P 6206384033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 10921979. -/
theorem cell11_meet : iter 25 689598226 = iter 25 6206384033 := by
  decide +kernel
/-- Cell 12 at j = 292: u = 7331 + 292*8192 = 2399395, B = 1382051602, arrivals 70/308. -/
theorem cell12_arrivals :
    iter 70 1382051602 = 1 ∧ iter 308 12438464417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1382051602 ↔ P 12438464417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 307, value 2. -/
theorem cell12_meet : iter 307 1382051602 = iter 307 12438464417 := by
  decide +kernel
/-- Cell 13 at j = 292: u = 3235 + 292*16384 = 4787363, B = 2757521170, arrivals 179/160. -/
theorem cell13_arrivals :
    iter 179 2757521170 = 1 ∧ iter 160 24817690529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2757521170 ↔ P 24817690529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2757521170 ≠ iter k 24817690529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 292: u = 11427 + 292*32768 = 9579683, B = 5517897490, arrivals 153/180. -/
theorem cell14_arrivals :
    iter 153 5517897490 = 1 ∧ iter 180 49661077409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5517897490 ↔ P 49661077409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5517897490 ≠ iter k 49661077409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 292: u = 27811 + 292*131072 = 38300835, B = 22061281042, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 22061281042 = 1 ∧ iter 182 198551529377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22061281042 ↔ P 198551529377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 116, value 47. -/
theorem cell16_meet : iter 116 22061281042 = iter 116 198551529377 := by
  decide +kernel
/-- Cell 17 at j = 292: u = 224419 + 292*262144 = 76770467, B = 44219789074, arrivals 156/175. -/
theorem cell17_arrivals :
    iter 156 44219789074 = 1 ∧ iter 175 397978101665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44219789074 ↔ P 397978101665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 44219789074 ≠ iter k 397978101665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 292: u = 93347 + 292*524288 = 153185443, B = 88234815250, arrivals 192/230. -/
theorem cell18_arrivals :
    iter 192 88234815250 = 1 ∧ iter 230 794113337249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88234815250 ↔ P 794113337249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 88234815250 = iter 229 794113337249 := by
  decide +kernel
/-- Cell 28 at j = 292: u = 409824419 + 292*452984832 = 132681395363, B = 76424483729170, arrivals 281/165. -/
theorem cell28_arrivals :
    iter 281 76424483729170 = 1 ∧ iter 165 687820353562529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76424483729170 ↔ P 687820353562529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 76424483729170 = iter 280 687820353562529 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 292: [0, 1, 2, 3, 5, 8, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 336466 ≠ iter k 3028193 ∧
    iter k 673426 ≠ iter k 6060833 ∧
    iter k 1349650 ≠ iter k 12146849 ∧
    iter k 2697490 ≠ iter k 24277409 ∧
    iter k 10766098 ≠ iter k 96894881 ∧
    iter k 86355730 ≠ iter k 777201569 ∧
    iter k 344551186 ≠ iter k 3100960673 ∧
    iter k 2757521170 ≠ iter k 24817690529 ∧
    iter k 5517897490 ≠ iter k 49661077409 ∧
    iter k 44219789074 ≠ iter k 397978101665 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ292
