set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2811.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2811, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2811 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2811.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2811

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










/-- Cell 0 at j = 2811: u = 0 + 2811*2 = 5622, B = 3238354, arrivals 71/109. -/
theorem cell0_arrivals :
    iter 71 3238354 = 1 ∧ iter 109 29145185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3238354 ↔ P 29145185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3238354 = iter 108 29145185 := by
  decide +kernel
/-- Cell 1 at j = 2811: u = 1 + 2811*4 = 11245, B = 6477202, arrivals 64/83. -/
theorem cell1_arrivals :
    iter 64 6477202 = 1 ∧ iter 83 58294817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6477202 ↔ P 58294817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6477202 ≠ iter k 58294817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2811: u = 7 + 2811*8 = 22495, B = 12957202, arrivals 157/176. -/
theorem cell2_arrivals :
    iter 157 12957202 = 1 ∧ iter 176 116614817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12957202 ↔ P 116614817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12957202 ≠ iter k 116614817 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2811: u = 11 + 2811*16 = 44987, B = 25912594, arrivals 131/131. -/
theorem cell3_arrivals :
    iter 131 25912594 = 1 ∧ iter 131 233213345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25912594 ↔ P 233213345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 52, value 394883. -/
theorem cell3_meet : iter 52 25912594 = iter 52 233213345 := by
  decide +kernel
/-- Cell 4 at j = 2811: u = 19 + 2811*32 = 89971, B = 51823378, arrivals 178/178. -/
theorem cell4_arrivals :
    iter 178 51823378 = 1 ∧ iter 178 466410401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51823378 ↔ P 466410401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 93, value 1253. -/
theorem cell4_meet : iter 93 51823378 = iter 93 466410401 := by
  decide +kernel
/-- Cell 5 at j = 2811: u = 3 + 2811*64 = 179907, B = 103626514, arrivals 179/206. -/
theorem cell5_arrivals :
    iter 179 103626514 = 1 ∧ iter 206 932638625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103626514 ↔ P 932638625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103626514 ≠ iter k 932638625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2811: u = 99 + 2811*128 = 359907, B = 207306514, arrivals 180/134. -/
theorem cell6_arrivals :
    iter 180 207306514 = 1 ∧ iter 134 1865758625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207306514 ↔ P 1865758625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 207306514 = iter 179 1865758625 := by
  decide +kernel
/-- Cell 7 at j = 2811: u = 35 + 2811*256 = 719651, B = 414519058, arrivals 138/138. -/
theorem cell7_arrivals :
    iter 138 414519058 = 1 ∧ iter 138 3730671521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414519058 ↔ P 3730671521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 315130844. -/
theorem cell7_meet : iter 21 414519058 = iter 21 3730671521 := by
  decide +kernel
/-- Cell 8 at j = 2811: u = 419 + 2811*512 = 1439651, B = 829239058, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 829239058 = 1 ∧ iter 136 7463151521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829239058 ↔ P 7463151521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 61, value 8228. -/
theorem cell8_meet : iter 61 829239058 = iter 61 7463151521 := by
  decide +kernel
/-- Cell 9 at j = 2811: u = 675 + 2811*1024 = 2879139, B = 1658384146, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1658384146 = 1 ∧ iter 91 14925457313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1658384146 ↔ P 14925457313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 66, value 4628. -/
theorem cell9_meet : iter 66 1658384146 = iter 66 14925457313 := by
  decide +kernel
/-- Cell 10 at j = 2811: u = 163 + 2811*2048 = 5757091, B = 3316084498, arrivals 146/157. -/
theorem cell10_arrivals :
    iter 146 3316084498 = 1 ∧ iter 157 29844760481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3316084498 ↔ P 29844760481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3316084498 ≠ iter k 29844760481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2811: u = 1187 + 2811*4096 = 11515043, B = 6632664850, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6632664850 = 1 ∧ iter 128 59693983649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6632664850 ↔ P 59693983649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 11230580. -/
theorem cell11_meet : iter 52 6632664850 = iter 52 59693983649 := by
  decide +kernel
/-- Cell 12 at j = 2811: u = 7331 + 2811*8192 = 23035043, B = 13268184850, arrivals 159/232. -/
theorem cell12_arrivals :
    iter 159 13268184850 = 1 ∧ iter 232 119413663649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13268184850 ↔ P 119413663649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13268184850 ≠ iter k 119413663649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2811: u = 3235 + 2811*16384 = 46058659, B = 26529787666, arrivals 160/187. -/
theorem cell13_arrivals :
    iter 160 26529787666 = 1 ∧ iter 187 238768088993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26529787666 ↔ P 238768088993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26529787666 ≠ iter k 238768088993 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2811: u = 11427 + 2811*32768 = 92122275, B = 53062430482, arrivals 234/234. -/
theorem cell14_arrivals :
    iter 234 53062430482 = 1 ∧ iter 234 477561874337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53062430482 ↔ P 477561874337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 118, value 6770. -/
theorem cell14_meet : iter 118 53062430482 = iter 118 477561874337 := by
  decide +kernel
/-- Cell 16 at j = 2811: u = 27811 + 2811*131072 = 368471203, B = 212239413010, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 212239413010 = 1 ∧ iter 171 1910154717089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212239413010 ↔ P 1910154717089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 420185648. -/
theorem cell16_meet : iter 28 212239413010 = iter 28 1910154717089 := by
  decide +kernel
/-- Cell 17 at j = 2811: u = 224419 + 2811*262144 = 737111203, B = 424576053010, arrivals 191/172. -/
theorem cell17_arrivals :
    iter 191 424576053010 = 1 ∧ iter 172 3821184477089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 424576053010 ↔ P 3821184477089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 424576053010 ≠ iter k 3821184477089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2811: u = 93347 + 2811*524288 = 1473866915, B = 848947343122, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 848947343122 = 1 ∧ iter 192 7640526088097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848947343122 ↔ P 7640526088097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 25013. -/
theorem cell18_meet : iter 90 848947343122 = iter 90 7640526088097 := by
  decide +kernel
/-- Cell 28 at j = 2811: u = 409824419 + 2811*452984832 = 1273750187171, B = 733680107810578, arrivals 154/243. -/
theorem cell28_arrivals :
    iter 154 733680107810578 = 1 ∧ iter 243 6603120970295201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733680107810578 ↔ P 6603120970295201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 733680107810578 ≠ iter k 6603120970295201 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2811: [1, 2, 5, 10, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6477202 ≠ iter k 58294817 ∧
    iter k 12957202 ≠ iter k 116614817 ∧
    iter k 103626514 ≠ iter k 932638625 ∧
    iter k 3316084498 ≠ iter k 29844760481 ∧
    iter k 13268184850 ≠ iter k 119413663649 ∧
    iter k 26529787666 ≠ iter k 238768088993 ∧
    iter k 424576053010 ≠ iter k 3821184477089 ∧
    iter k 733680107810578 ≠ iter k 6603120970295201 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2811
