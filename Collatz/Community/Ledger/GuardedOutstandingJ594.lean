set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 594.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 594, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 594 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 594.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ594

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










/-- Cell 0 at j = 594: u = 0 + 594*2 = 1188, B = 684370, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 684370 = 1 ∧ iter 91 6159329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684370 ↔ P 6159329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 164621. -/
theorem cell0_meet : iter 29 684370 = iter 29 6159329 := by
  decide +kernel
/-- Cell 1 at j = 594: u = 1 + 594*4 = 2377, B = 1369234, arrivals 111/130. -/
theorem cell1_arrivals :
    iter 111 1369234 = 1 ∧ iter 130 12323105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1369234 ↔ P 12323105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1369234 ≠ iter k 12323105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 594: u = 7 + 594*8 = 4759, B = 2741266, arrivals 66/142. -/
theorem cell2_arrivals :
    iter 66 2741266 = 1 ∧ iter 142 24671393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2741266 ↔ P 24671393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 2741266 = iter 141 24671393 := by
  decide +kernel
/-- Cell 3 at j = 594: u = 11 + 594*16 = 9515, B = 5480722, arrivals 143/78. -/
theorem cell3_arrivals :
    iter 143 5480722 = 1 ∧ iter 78 49326497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5480722 ↔ P 49326497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5480722 ≠ iter k 49326497 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 594: u = 19 + 594*32 = 19027, B = 10959634, arrivals 76/144. -/
theorem cell4_arrivals :
    iter 76 10959634 = 1 ∧ iter 144 98636705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10959634 ↔ P 98636705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 10959634 = iter 143 98636705 := by
  decide +kernel
/-- Cell 5 at j = 594: u = 3 + 594*64 = 38019, B = 21899026, arrivals 237/80. -/
theorem cell5_arrivals :
    iter 237 21899026 = 1 ∧ iter 80 197091233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21899026 ↔ P 197091233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 21899026 ≠ iter k 197091233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 594: u = 99 + 594*128 = 76131, B = 43851538, arrivals 219/97. -/
theorem cell6_arrivals :
    iter 219 43851538 = 1 ∧ iter 97 394663841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43851538 ↔ P 394663841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 43851538 = iter 218 394663841 := by
  decide +kernel
/-- Cell 7 at j = 594: u = 35 + 594*256 = 152099, B = 87609106, arrivals 117/98. -/
theorem cell7_arrivals :
    iter 117 87609106 = 1 ∧ iter 98 788481953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87609106 ↔ P 788481953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 87609106 ≠ iter k 788481953 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 594: u = 419 + 594*512 = 304547, B = 175419154, arrivals 232/232. -/
theorem cell8_arrivals :
    iter 232 175419154 = 1 ∧ iter 232 1578772385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175419154 ↔ P 1578772385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 29635409. -/
theorem cell8_meet : iter 20 175419154 = iter 20 1578772385 := by
  decide +kernel
/-- Cell 9 at j = 594: u = 675 + 594*1024 = 608931, B = 350744338, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 350744338 = 1 ∧ iter 119 3156699041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350744338 ↔ P 3156699041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 37497269. -/
theorem cell9_meet : iter 27 350744338 = iter 27 3156699041 := by
  decide +kernel
/-- Cell 10 at j = 594: u = 163 + 594*2048 = 1216675, B = 700804882, arrivals 223/223. -/
theorem cell10_arrivals :
    iter 223 700804882 = 1 ∧ iter 223 6307243937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700804882 ↔ P 6307243937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 776. -/
theorem cell10_meet : iter 145 700804882 = iter 145 6307243937 := by
  decide +kernel
/-- Cell 11 at j = 594: u = 1187 + 594*4096 = 2434211, B = 1402105618, arrivals 83/186. -/
theorem cell11_arrivals :
    iter 83 1402105618 = 1 ∧ iter 186 12618950561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1402105618 ↔ P 12618950561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1402105618 ≠ iter k 12618950561 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 594: u = 7331 + 594*8192 = 4873379, B = 2807066386, arrivals 152/168. -/
theorem cell12_arrivals :
    iter 152 2807066386 = 1 ∧ iter 168 25263597473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2807066386 ↔ P 25263597473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 2807066386 = iter 167 25263597473 := by
  decide +kernel
/-- Cell 13 at j = 594: u = 3235 + 594*16384 = 9735331, B = 5607550738, arrivals 123/188. -/
theorem cell13_arrivals :
    iter 123 5607550738 = 1 ∧ iter 188 50467956641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5607550738 ↔ P 50467956641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5607550738 ≠ iter k 50467956641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 594: u = 11427 + 594*32768 = 19475619, B = 11217956626, arrivals 138/162. -/
theorem cell14_arrivals :
    iter 138 11217956626 = 1 ∧ iter 162 100961609633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11217956626 ↔ P 100961609633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 161, value 2. -/
theorem cell14_meet : iter 161 11217956626 = iter 161 100961609633 := by
  decide +kernel
/-- Cell 16 at j = 594: u = 27811 + 594*131072 = 77884579, B = 44861517586, arrivals 107/107. -/
theorem cell16_arrivals :
    iter 107 44861517586 = 1 ∧ iter 107 403753658273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44861517586 ↔ P 403753658273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 37469072. -/
theorem cell16_meet : iter 34 44861517586 = iter 34 403753658273 := by
  decide +kernel
/-- Cell 17 at j = 594: u = 224419 + 594*262144 = 155937955, B = 89820262162, arrivals 165/184. -/
theorem cell17_arrivals :
    iter 165 89820262162 = 1 ∧ iter 184 808382359457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89820262162 ↔ P 808382359457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 89820262162 ≠ iter k 808382359457 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 594: u = 93347 + 594*524288 = 311520419, B = 179435761426, arrivals 231/231. -/
theorem cell18_arrivals :
    iter 231 179435761426 = 1 ∧ iter 231 1614921852833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179435761426 ↔ P 1614921852833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 80, value 16240601. -/
theorem cell18_meet : iter 80 179435761426 = iter 80 1614921852833 := by
  decide +kernel
/-- Cell 28 at j = 594: u = 409824419 + 594*452984832 = 269482814627, B = 155222101225234, arrivals 133/247. -/
theorem cell28_arrivals :
    iter 133 155222101225234 = 1 ∧ iter 247 1396998911027105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155222101225234 ↔ P 1396998911027105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 155222101225234 = iter 246 1396998911027105 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 594: [1, 3, 5, 7, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1369234 ≠ iter k 12323105 ∧
    iter k 5480722 ≠ iter k 49326497 ∧
    iter k 21899026 ≠ iter k 197091233 ∧
    iter k 87609106 ≠ iter k 788481953 ∧
    iter k 1402105618 ≠ iter k 12618950561 ∧
    iter k 5607550738 ≠ iter k 50467956641 ∧
    iter k 89820262162 ≠ iter k 808382359457 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ594
