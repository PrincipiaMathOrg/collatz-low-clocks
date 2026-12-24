set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1547.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1547, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1547 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1547.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1547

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










/-- Cell 0 at j = 1547: u = 0 + 1547*2 = 3094, B = 1782226, arrivals 67/113. -/
theorem cell0_arrivals :
    iter 67 1782226 = 1 ∧ iter 113 16040033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1782226 ↔ P 16040033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1782226 = iter 112 16040033 := by
  decide +kernel
/-- Cell 1 at j = 1547: u = 1 + 1547*4 = 6189, B = 3564946, arrivals 68/98. -/
theorem cell1_arrivals :
    iter 68 3564946 = 1 ∧ iter 98 32084513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3564946 ↔ P 32084513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 3564946 = iter 97 32084513 := by
  decide +kernel
/-- Cell 2 at j = 1547: u = 7 + 1547*8 = 12383, B = 7132690, arrivals 107/126. -/
theorem cell2_arrivals :
    iter 107 7132690 = 1 ∧ iter 126 64194209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7132690 ↔ P 64194209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7132690 ≠ iter k 64194209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1547: u = 11 + 1547*16 = 24763, B = 14263570, arrivals 108/100. -/
theorem cell3_arrivals :
    iter 108 14263570 = 1 ∧ iter 100 128372129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14263570 ↔ P 128372129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 107, value 2. -/
theorem cell3_meet : iter 107 14263570 = iter 107 128372129 := by
  decide +kernel
/-- Cell 4 at j = 1547: u = 19 + 1547*32 = 49523, B = 28525330, arrivals 117/155. -/
theorem cell4_arrivals :
    iter 117 28525330 = 1 ∧ iter 155 256727969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28525330 ↔ P 256727969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 2. -/
theorem cell4_meet : iter 154 28525330 = iter 154 256727969 := by
  decide +kernel
/-- Cell 5 at j = 1547: u = 3 + 1547*64 = 99011, B = 57030418, arrivals 175/202. -/
theorem cell5_arrivals :
    iter 175 57030418 = 1 ∧ iter 202 513273761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57030418 ↔ P 513273761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 57030418 ≠ iter k 513273761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1547: u = 99 + 1547*128 = 198115, B = 114114322, arrivals 87/111. -/
theorem cell6_arrivals :
    iter 87 114114322 = 1 ∧ iter 111 1027028897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114114322 ↔ P 1027028897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 110, value 2. -/
theorem cell6_meet : iter 110 114114322 = iter 110 1027028897 := by
  decide +kernel
/-- Cell 7 at j = 1547: u = 35 + 1547*256 = 396067, B = 228134674, arrivals 88/131. -/
theorem cell7_arrivals :
    iter 88 228134674 = 1 ∧ iter 131 2053212065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228134674 ↔ P 2053212065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 228134674 ≠ iter k 2053212065 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1547: u = 419 + 1547*512 = 792483, B = 456470290, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 456470290 = 1 ∧ iter 113 4108232609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456470290 ↔ P 4108232609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 38, value 1930088. -/
theorem cell8_meet : iter 38 456470290 = iter 38 4108232609 := by
  decide +kernel
/-- Cell 9 at j = 1547: u = 675 + 1547*1024 = 1584803, B = 912846610, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 912846610 = 1 ∧ iter 122 8215619489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912846610 ↔ P 8215619489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 1937. -/
theorem cell9_meet : iter 87 912846610 = iter 87 8215619489 := by
  decide +kernel
/-- Cell 10 at j = 1547: u = 163 + 1547*2048 = 3168419, B = 1825009426, arrivals 107/218. -/
theorem cell10_arrivals :
    iter 107 1825009426 = 1 ∧ iter 218 16425084833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1825009426 ↔ P 16425084833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1825009426 ≠ iter k 16425084833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1547: u = 1187 + 1547*4096 = 6337699, B = 3650514706, arrivals 92/108. -/
theorem cell11_arrivals :
    iter 92 3650514706 = 1 ∧ iter 108 32854632353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3650514706 ↔ P 32854632353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 3650514706 = iter 107 32854632353 := by
  decide +kernel
/-- Cell 12 at j = 1547: u = 7331 + 1547*8192 = 12680355, B = 7303884562, arrivals 182/182. -/
theorem cell12_arrivals :
    iter 182 7303884562 = 1 ∧ iter 182 65734961057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7303884562 ↔ P 65734961057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 2350478. -/
theorem cell12_meet : iter 75 7303884562 = iter 75 65734961057 := by
  decide +kernel
/-- Cell 13 at j = 1547: u = 3235 + 1547*16384 = 25349283, B = 14601187090, arrivals 126/202. -/
theorem cell13_arrivals :
    iter 126 14601187090 = 1 ∧ iter 202 131410683809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14601187090 ↔ P 131410683809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 14601187090 = iter 201 131410683809 := by
  decide +kernel
/-- Cell 14 at j = 1547: u = 11427 + 1547*32768 = 50703523, B = 29205229330, arrivals 165/195. -/
theorem cell14_arrivals :
    iter 165 29205229330 = 1 ∧ iter 195 262847063969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29205229330 ↔ P 262847063969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 29205229330 = iter 194 262847063969 := by
  decide +kernel
/-- Cell 16 at j = 1547: u = 27811 + 1547*131072 = 202796195, B = 116810608402, arrivals 113/197. -/
theorem cell16_arrivals :
    iter 113 116810608402 = 1 ∧ iter 197 1051295475617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116810608402 ↔ P 1051295475617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 116810608402 = iter 196 1051295475617 := by
  decide +kernel
/-- Cell 17 at j = 1547: u = 224419 + 1547*262144 = 405761187, B = 233718443794, arrivals 122/263. -/
theorem cell17_arrivals :
    iter 122 233718443794 = 1 ∧ iter 263 2103465994145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233718443794 ↔ P 2103465994145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 233718443794 ≠ iter k 2103465994145 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1547: u = 93347 + 1547*524288 = 811166883, B = 467232124690, arrivals 99/134. -/
theorem cell18_arrivals :
    iter 99 467232124690 = 1 ∧ iter 134 4205089122209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467232124690 ↔ P 4205089122209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 467232124690 ≠ iter k 4205089122209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1547: u = 409824419 + 1547*452984832 = 701177359523, B = 403878159085330, arrivals 277/220. -/
theorem cell28_arrivals :
    iter 277 403878159085330 = 1 ∧ iter 220 3634903431767969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403878159085330 ↔ P 3634903431767969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 403878159085330 ≠ iter k 3634903431767969 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1547: [2, 5, 7, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7132690 ≠ iter k 64194209 ∧
    iter k 57030418 ≠ iter k 513273761 ∧
    iter k 228134674 ≠ iter k 2053212065 ∧
    iter k 1825009426 ≠ iter k 16425084833 ∧
    iter k 233718443794 ≠ iter k 2103465994145 ∧
    iter k 467232124690 ≠ iter k 4205089122209 ∧
    iter k 403878159085330 ≠ iter k 3634903431767969 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1547
