set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 657.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 657, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 657 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 657.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ657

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










/-- Cell 0 at j = 657: u = 0 + 657*2 = 1314, B = 756946, arrivals 118/145. -/
theorem cell0_arrivals :
    iter 118 756946 = 1 ∧ iter 145 6812513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756946 ↔ P 6812513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 756946 ≠ iter k 6812513 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 657: u = 1 + 657*4 = 2629, B = 1514386, arrivals 62/62. -/
theorem cell1_arrivals :
    iter 62 1514386 = 1 ∧ iter 62 13629473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1514386 ↔ P 13629473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 32, value 5060. -/
theorem cell1_meet : iter 32 1514386 = iter 32 13629473 := by
  decide +kernel
/-- Cell 2 at j = 657: u = 7 + 657*8 = 5263, B = 3031570, arrivals 58/82. -/
theorem cell2_arrivals :
    iter 58 3031570 = 1 ∧ iter 82 27284129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3031570 ↔ P 27284129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 81, value 2. -/
theorem cell2_meet : iter 81 3031570 = iter 81 27284129 := by
  decide +kernel
/-- Cell 3 at j = 657: u = 11 + 657*16 = 10523, B = 6061330, arrivals 167/148. -/
theorem cell3_arrivals :
    iter 167 6061330 = 1 ∧ iter 148 54551969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6061330 ↔ P 54551969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6061330 ≠ iter k 54551969 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 657: u = 19 + 657*32 = 21043, B = 12120850, arrivals 92/130. -/
theorem cell4_arrivals :
    iter 92 12120850 = 1 ∧ iter 130 109087649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12120850 ↔ P 109087649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 12120850 = iter 129 109087649 := by
  decide +kernel
/-- Cell 5 at j = 657: u = 3 + 657*64 = 42051, B = 24221458, arrivals 161/150. -/
theorem cell5_arrivals :
    iter 161 24221458 = 1 ∧ iter 150 217993121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24221458 ↔ P 217993121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 24221458 ≠ iter k 217993121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 657: u = 99 + 657*128 = 84195, B = 48496402, arrivals 151/151. -/
theorem cell6_arrivals :
    iter 151 48496402 = 1 ∧ iter 151 436467617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48496402 ↔ P 436467617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 4096505. -/
theorem cell6_meet : iter 21 48496402 = iter 21 436467617 := by
  decide +kernel
/-- Cell 7 at j = 657: u = 35 + 657*256 = 168227, B = 96898834, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 96898834 = 1 ∧ iter 152 872089505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96898834 ↔ P 872089505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 14551238. -/
theorem cell7_meet : iter 17 96898834 = iter 17 872089505 := by
  decide +kernel
/-- Cell 8 at j = 657: u = 419 + 657*512 = 336803, B = 193998610, arrivals 145/96. -/
theorem cell8_arrivals :
    iter 145 193998610 = 1 ∧ iter 96 1745987489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193998610 ↔ P 1745987489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 193998610 ≠ iter k 1745987489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 657: u = 675 + 657*1024 = 673443, B = 387903250, arrivals 173/192. -/
theorem cell9_arrivals :
    iter 173 387903250 = 1 ∧ iter 192 3491129249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387903250 ↔ P 3491129249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 387903250 ≠ iter k 3491129249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 657: u = 163 + 657*2048 = 1345699, B = 775122706, arrivals 98/174. -/
theorem cell10_arrivals :
    iter 98 775122706 = 1 ∧ iter 174 6976104353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775122706 ↔ P 6976104353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 173, value 2. -/
theorem cell10_meet : iter 173 775122706 = iter 173 6976104353 := by
  decide +kernel
/-- Cell 11 at j = 657: u = 1187 + 657*4096 = 2692259, B = 1550741266, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 1550741266 = 1 ∧ iter 156 13956671393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1550741266 ↔ P 13956671393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 27631028. -/
theorem cell11_meet : iter 28 1550741266 = iter 28 13956671393 := by
  decide +kernel
/-- Cell 12 at j = 657: u = 7331 + 657*8192 = 5389475, B = 3104337682, arrivals 130/236. -/
theorem cell12_arrivals :
    iter 130 3104337682 = 1 ∧ iter 236 27939039137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3104337682 ↔ P 27939039137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 235, value 2. -/
theorem cell12_meet : iter 235 3104337682 = iter 235 27939039137 := by
  decide +kernel
/-- Cell 13 at j = 657: u = 3235 + 657*16384 = 10767523, B = 6202093330, arrivals 158/139. -/
theorem cell13_arrivals :
    iter 158 6202093330 = 1 ∧ iter 139 55818839969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6202093330 ↔ P 55818839969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6202093330 ≠ iter k 55818839969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 657: u = 11427 + 657*32768 = 21540003, B = 12407041810, arrivals 154/216. -/
theorem cell14_arrivals :
    iter 154 12407041810 = 1 ∧ iter 216 111663376289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12407041810 ↔ P 111663376289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 215, value 2. -/
theorem cell14_meet : iter 215 12407041810 = iter 215 111663376289 := by
  decide +kernel
/-- Cell 16 at j = 657: u = 27811 + 657*131072 = 86142115, B = 49617858322, arrivals 240/142. -/
theorem cell16_arrivals :
    iter 240 49617858322 = 1 ∧ iter 142 446560724897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49617858322 ↔ P 446560724897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 239, value 2. -/
theorem cell16_meet : iter 239 49617858322 = iter 239 446560724897 := by
  decide +kernel
/-- Cell 17 at j = 657: u = 224419 + 657*262144 = 172453027, B = 99332943634, arrivals 97/246. -/
theorem cell17_arrivals :
    iter 97 99332943634 = 1 ∧ iter 246 893996492705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99332943634 ↔ P 893996492705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 99332943634 ≠ iter k 893996492705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 657: u = 93347 + 657*524288 = 344550563, B = 198461124370, arrivals 144/201. -/
theorem cell18_arrivals :
    iter 144 198461124370 = 1 ∧ iter 201 1786150119329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198461124370 ↔ P 1786150119329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 198461124370 ≠ iter k 1786150119329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 657: u = 409824419 + 657*452984832 = 298020859043, B = 171660014808850, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 171660014808850 = 1 ∧ iter 206 1544940133279649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171660014808850 ↔ P 1544940133279649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 20161862534. -/
theorem cell28_meet : iter 40 171660014808850 = iter 40 1544940133279649 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 657: [0, 3, 5, 8, 9, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 756946 ≠ iter k 6812513 ∧
    iter k 6061330 ≠ iter k 54551969 ∧
    iter k 24221458 ≠ iter k 217993121 ∧
    iter k 193998610 ≠ iter k 1745987489 ∧
    iter k 387903250 ≠ iter k 3491129249 ∧
    iter k 6202093330 ≠ iter k 55818839969 ∧
    iter k 99332943634 ≠ iter k 893996492705 ∧
    iter k 198461124370 ≠ iter k 1786150119329 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ657
