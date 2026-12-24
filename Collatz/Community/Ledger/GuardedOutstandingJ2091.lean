set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2091.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2091, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2091 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2091.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2091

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










/-- Cell 0 at j = 2091: u = 0 + 2091*2 = 4182, B = 2408914, arrivals 164/191. -/
theorem cell0_arrivals :
    iter 164 2408914 = 1 ∧ iter 191 21680225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2408914 ↔ P 21680225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2408914 ≠ iter k 21680225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2091: u = 1 + 2091*4 = 8365, B = 4818322, arrivals 65/65. -/
theorem cell1_arrivals :
    iter 65 4818322 = 1 ∧ iter 65 43364897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4818322 ↔ P 43364897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 17192. -/
theorem cell1_meet : iter 43 4818322 = iter 43 43364897 := by
  decide +kernel
/-- Cell 2 at j = 2091: u = 7 + 2091*8 = 16735, B = 9639442, arrivals 174/98. -/
theorem cell2_arrivals :
    iter 174 9639442 = 1 ∧ iter 98 86754977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9639442 ↔ P 86754977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 173, value 2. -/
theorem cell2_meet : iter 173 9639442 = iter 173 86754977 := by
  decide +kernel
/-- Cell 3 at j = 2091: u = 11 + 2091*16 = 33467, B = 19277074, arrivals 99/156. -/
theorem cell3_arrivals :
    iter 99 19277074 = 1 ∧ iter 156 173493665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19277074 ↔ P 173493665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19277074 ≠ iter k 173493665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2091: u = 19 + 2091*32 = 66931, B = 38552338, arrivals 157/100. -/
theorem cell4_arrivals :
    iter 157 38552338 = 1 ∧ iter 100 346971041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38552338 ↔ P 346971041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 38552338 ≠ iter k 346971041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2091: u = 3 + 2091*64 = 133827, B = 77084434, arrivals 123/196. -/
theorem cell5_arrivals :
    iter 123 77084434 = 1 ∧ iter 196 693759905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77084434 ↔ P 693759905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 77084434 ≠ iter k 693759905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2091: u = 99 + 2091*128 = 267747, B = 154222354, arrivals 140/70. -/
theorem cell6_arrivals :
    iter 140 154222354 = 1 ∧ iter 70 1388001185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154222354 ↔ P 1388001185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 154222354 = iter 139 1388001185 := by
  decide +kernel
/-- Cell 7 at j = 2091: u = 35 + 2091*256 = 535331, B = 308350738, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 308350738 = 1 ∧ iter 160 2775156641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308350738 ↔ P 2775156641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 156278828. -/
theorem cell7_meet : iter 20 308350738 = iter 20 2775156641 := by
  decide +kernel
/-- Cell 8 at j = 2091: u = 419 + 2091*512 = 1071011, B = 616902418, arrivals 169/180. -/
theorem cell8_arrivals :
    iter 169 616902418 = 1 ∧ iter 180 5552121761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 616902418 ↔ P 5552121761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 616902418 ≠ iter k 5552121761 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2091: u = 675 + 2091*1024 = 2141859, B = 1233710866, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1233710866 = 1 ∧ iter 127 11103397793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1233710866 ↔ P 11103397793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 10991099. -/
theorem cell9_meet : iter 29 1233710866 = iter 29 11103397793 := by
  decide +kernel
/-- Cell 10 at j = 2091: u = 163 + 2091*2048 = 4282531, B = 2466737938, arrivals 109/128. -/
theorem cell10_arrivals :
    iter 109 2466737938 = 1 ∧ iter 128 22200641441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2466737938 ↔ P 22200641441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2466737938 ≠ iter k 22200641441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2091: u = 1187 + 2091*4096 = 8565923, B = 4933971730, arrivals 164/172. -/
theorem cell11_arrivals :
    iter 164 4933971730 = 1 ∧ iter 172 44405745569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4933971730 ↔ P 44405745569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 4933971730 = iter 171 44405745569 := by
  decide +kernel
/-- Cell 12 at j = 2091: u = 7331 + 2091*8192 = 17136803, B = 9870798610, arrivals 203/192. -/
theorem cell12_arrivals :
    iter 203 9870798610 = 1 ∧ iter 192 88837187489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9870798610 ↔ P 88837187489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9870798610 ≠ iter k 88837187489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2091: u = 3235 + 2091*16384 = 34262179, B = 19735015186, arrivals 177/174. -/
theorem cell13_arrivals :
    iter 177 19735015186 = 1 ∧ iter 174 177615136673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19735015186 ↔ P 177615136673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19735015186 ≠ iter k 177615136673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2091: u = 11427 + 2091*32768 = 68529315, B = 39472885522, arrivals 175/175. -/
theorem cell14_arrivals :
    iter 175 39472885522 = 1 ∧ iter 175 355255969697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39472885522 ↔ P 355255969697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 2126. -/
theorem cell14_meet : iter 124 39472885522 = iter 124 355255969697 := by
  decide +kernel
/-- Cell 16 at j = 2091: u = 27811 + 2091*131072 = 274099363, B = 157881233170, arrivals 115/80. -/
theorem cell16_arrivals :
    iter 115 157881233170 = 1 ∧ iter 80 1420931098529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157881233170 ↔ P 1420931098529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 157881233170 ≠ iter k 1420931098529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2091: u = 224419 + 2091*262144 = 548367523, B = 315859693330, arrivals 254/292. -/
theorem cell17_arrivals :
    iter 254 315859693330 = 1 ∧ iter 292 2842737239969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315859693330 ↔ P 2842737239969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 291, value 2. -/
theorem cell17_meet : iter 291 315859693330 = iter 291 2842737239969 := by
  decide +kernel
/-- Cell 18 at j = 2091: u = 93347 + 2091*524288 = 1096379555, B = 631514623762, arrivals 82/198. -/
theorem cell18_arrivals :
    iter 82 631514623762 = 1 ∧ iter 198 5683631613857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 631514623762 ↔ P 5683631613857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 197, value 2. -/
theorem cell18_meet : iter 197 631514623762 = iter 197 5683631613857 := by
  decide +kernel
/-- Cell 28 at j = 2091: u = 409824419 + 2091*452984832 = 947601108131, B = 545818238283538, arrivals 428/428. -/
theorem cell28_arrivals :
    iter 428 545818238283538 = 1 ∧ iter 428 4912364144551841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545818238283538 ↔ P 4912364144551841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 192322812638. -/
theorem cell28_meet : iter 40 545818238283538 = iter 40 4912364144551841 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2091: [0, 3, 4, 5, 8, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2408914 ≠ iter k 21680225 ∧
    iter k 19277074 ≠ iter k 173493665 ∧
    iter k 38552338 ≠ iter k 346971041 ∧
    iter k 77084434 ≠ iter k 693759905 ∧
    iter k 616902418 ≠ iter k 5552121761 ∧
    iter k 2466737938 ≠ iter k 22200641441 ∧
    iter k 9870798610 ≠ iter k 88837187489 ∧
    iter k 19735015186 ≠ iter k 177615136673 ∧
    iter k 157881233170 ≠ iter k 1420931098529 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2091
