set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3033.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3033, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3033 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3033.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3033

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










/-- Cell 0 at j = 3033: u = 0 + 3033*2 = 6066, B = 3494098, arrivals 87/247. -/
theorem cell0_arrivals :
    iter 87 3494098 = 1 ∧ iter 247 31446881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3494098 ↔ P 31446881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 246, value 2. -/
theorem cell0_meet : iter 246 3494098 = iter 246 31446881 := by
  decide +kernel
/-- Cell 1 at j = 3033: u = 1 + 3033*4 = 12133, B = 6988690, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 6988690 = 1 ∧ iter 118 62898209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6988690 ↔ P 62898209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 44327. -/
theorem cell1_meet : iter 39 6988690 = iter 39 62898209 := by
  decide +kernel
/-- Cell 2 at j = 3033: u = 7 + 3033*8 = 24271, B = 13980178, arrivals 165/192. -/
theorem cell2_arrivals :
    iter 165 13980178 = 1 ∧ iter 192 125821601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13980178 ↔ P 125821601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13980178 ≠ iter k 125821601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3033: u = 11 + 3033*16 = 48539, B = 27958546, arrivals 120/109. -/
theorem cell3_arrivals :
    iter 120 27958546 = 1 ∧ iter 109 251626913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27958546 ↔ P 251626913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27958546 ≠ iter k 251626913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3033: u = 19 + 3033*32 = 97075, B = 55915282, arrivals 213/194. -/
theorem cell4_arrivals :
    iter 213 55915282 = 1 ∧ iter 194 503237537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55915282 ↔ P 503237537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55915282 ≠ iter k 503237537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3033: u = 3 + 3033*64 = 194115, B = 111810322, arrivals 252/252. -/
theorem cell5_arrivals :
    iter 252 111810322 = 1 ∧ iter 252 1006292897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111810322 ↔ P 1006292897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 29612. -/
theorem cell5_meet : iter 126 111810322 = iter 126 1006292897 := by
  decide +kernel
/-- Cell 6 at j = 3033: u = 99 + 3033*128 = 388323, B = 223674130, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 223674130 = 1 ∧ iter 169 2013067169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223674130 ↔ P 2013067169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 61, value 19973. -/
theorem cell6_meet : iter 61 223674130 = iter 61 2013067169 := by
  decide +kernel
/-- Cell 7 at j = 3033: u = 35 + 3033*256 = 776483, B = 447254290, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 447254290 = 1 ∧ iter 94 4025288609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447254290 ↔ P 4025288609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 67163897. -/
theorem cell7_meet : iter 17 447254290 = iter 17 4025288609 := by
  decide +kernel
/-- Cell 8 at j = 3033: u = 419 + 3033*512 = 1553315, B = 894709522, arrivals 171/125. -/
theorem cell8_arrivals :
    iter 171 894709522 = 1 ∧ iter 125 8052385697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894709522 ↔ P 8052385697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 894709522 = iter 170 8052385697 := by
  decide +kernel
/-- Cell 9 at j = 3033: u = 675 + 3033*1024 = 3106467, B = 1789325074, arrivals 126/96. -/
theorem cell9_arrivals :
    iter 126 1789325074 = 1 ∧ iter 96 16103925665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1789325074 ↔ P 16103925665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1789325074 = iter 125 16103925665 := by
  decide +kernel
/-- Cell 10 at j = 3033: u = 163 + 3033*2048 = 6211747, B = 3577966354, arrivals 173/219. -/
theorem cell10_arrivals :
    iter 173 3577966354 = 1 ∧ iter 219 32201697185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3577966354 ↔ P 32201697185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 218, value 2. -/
theorem cell10_meet : iter 218 3577966354 = iter 218 32201697185 := by
  decide +kernel
/-- Cell 11 at j = 3033: u = 1187 + 3033*4096 = 12424355, B = 7156428562, arrivals 144/136. -/
theorem cell11_arrivals :
    iter 144 7156428562 = 1 ∧ iter 136 64407857057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7156428562 ↔ P 64407857057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7156428562 = iter 143 64407857057 := by
  decide +kernel
/-- Cell 12 at j = 3033: u = 7331 + 3033*8192 = 24853667, B = 14315712274, arrivals 99/202. -/
theorem cell12_arrivals :
    iter 99 14315712274 = 1 ∧ iter 202 128841410465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14315712274 ↔ P 128841410465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14315712274 ≠ iter k 128841410465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3033: u = 3235 + 3033*16384 = 49695907, B = 28624842514, arrivals 130/203. -/
theorem cell13_arrivals :
    iter 130 28624842514 = 1 ∧ iter 203 257623582625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28624842514 ↔ P 257623582625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28624842514 ≠ iter k 257623582625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3033: u = 11427 + 3033*32768 = 99396771, B = 57252540178, arrivals 185/185. -/
theorem cell14_arrivals :
    iter 185 57252540178 = 1 ∧ iter 185 515272861601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57252540178 ↔ P 515272861601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 99, value 15757751. -/
theorem cell14_meet : iter 99 57252540178 = iter 99 515272861601 := by
  decide +kernel
/-- Cell 16 at j = 3033: u = 27811 + 3033*131072 = 397569187, B = 228999851794, arrivals 133/133. -/
theorem cell16_arrivals :
    iter 133 228999851794 = 1 ∧ iter 133 2060998666145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228999851794 ↔ P 2060998666145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 31556. -/
theorem cell16_meet : iter 64 228999851794 = iter 64 2060998666145 := by
  decide +kernel
/-- Cell 17 at j = 3033: u = 224419 + 3033*262144 = 795307171, B = 458096930578, arrivals 150/234. -/
theorem cell17_arrivals :
    iter 150 458096930578 = 1 ∧ iter 234 4122872375201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458096930578 ↔ P 4122872375201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 458096930578 = iter 233 4122872375201 := by
  decide +kernel
/-- Cell 18 at j = 3033: u = 93347 + 3033*524288 = 1590258851, B = 915989098258, arrivals 135/189. -/
theorem cell18_arrivals :
    iter 135 915989098258 = 1 ∧ iter 189 8243901884321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915989098258 ↔ P 8243901884321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 915989098258 = iter 188 8243901884321 := by
  decide +kernel
/-- Cell 28 at j = 3033: u = 409824419 + 3033*452984832 = 1374312819875, B = 791604184248082, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 791604184248082 = 1 ∧ iter 156 7124437658232737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791604184248082 ↔ P 7124437658232737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 165290182058. -/
theorem cell28_meet : iter 36 791604184248082 = iter 36 7124437658232737 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3033: [2, 3, 4, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13980178 ≠ iter k 125821601 ∧
    iter k 27958546 ≠ iter k 251626913 ∧
    iter k 55915282 ≠ iter k 503237537 ∧
    iter k 14315712274 ≠ iter k 128841410465 ∧
    iter k 28624842514 ≠ iter k 257623582625 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3033
