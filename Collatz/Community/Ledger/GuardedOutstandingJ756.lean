set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 756.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 756, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 756 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 756.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ756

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










/-- Cell 0 at j = 756: u = 0 + 756*2 = 1512, B = 870994, arrivals 96/104. -/
theorem cell0_arrivals :
    iter 96 870994 = 1 ∧ iter 104 7838945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870994 ↔ P 7838945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 870994 = iter 103 7838945 := by
  decide +kernel
/-- Cell 1 at j = 756: u = 1 + 756*4 = 3025, B = 1742482, arrivals 67/67. -/
theorem cell1_arrivals :
    iter 67 1742482 = 1 ∧ iter 67 15682337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1742482 ↔ P 15682337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 73595. -/
theorem cell1_meet : iter 22 1742482 = iter 22 15682337 := by
  decide +kernel
/-- Cell 2 at j = 756: u = 7 + 756*8 = 6055, B = 3487762, arrivals 68/106. -/
theorem cell2_arrivals :
    iter 68 3487762 = 1 ∧ iter 106 31389857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3487762 ↔ P 31389857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 105, value 2. -/
theorem cell2_meet : iter 105 3487762 = iter 105 31389857 := by
  decide +kernel
/-- Cell 3 at j = 756: u = 11 + 756*16 = 12107, B = 6973714, arrivals 107/126. -/
theorem cell3_arrivals :
    iter 107 6973714 = 1 ∧ iter 126 62763425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6973714 ↔ P 62763425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6973714 ≠ iter k 62763425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 756: u = 19 + 756*32 = 24211, B = 13945618, arrivals 127/108. -/
theorem cell4_arrivals :
    iter 127 13945618 = 1 ∧ iter 108 125510561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13945618 ↔ P 125510561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13945618 ≠ iter k 125510561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 756: u = 3 + 756*64 = 48387, B = 27870994, arrivals 220/101. -/
theorem cell5_arrivals :
    iter 220 27870994 = 1 ∧ iter 101 250838945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27870994 ↔ P 250838945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 27870994 ≠ iter k 250838945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 756: u = 99 + 756*128 = 96867, B = 55795474, arrivals 137/175. -/
theorem cell6_arrivals :
    iter 137 55795474 = 1 ∧ iter 175 502159265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55795474 ↔ P 502159265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 55795474 = iter 174 502159265 := by
  decide +kernel
/-- Cell 7 at j = 756: u = 35 + 756*256 = 193571, B = 111496978, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 111496978 = 1 ∧ iter 73 1003472801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111496978 ↔ P 1003472801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11162288. -/
theorem cell7_meet : iter 16 111496978 = iter 16 1003472801 := by
  decide +kernel
/-- Cell 8 at j = 756: u = 419 + 756*512 = 387491, B = 223194898, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 223194898 = 1 ∧ iter 131 2008754081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223194898 ↔ P 2008754081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 1577. -/
theorem cell8_meet : iter 71 223194898 = iter 71 2008754081 := by
  decide +kernel
/-- Cell 9 at j = 756: u = 675 + 756*1024 = 774819, B = 446295826, arrivals 113/189. -/
theorem cell9_arrivals :
    iter 113 446295826 = 1 ∧ iter 189 4016662433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446295826 ↔ P 4016662433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 446295826 = iter 188 4016662433 := by
  decide +kernel
/-- Cell 10 at j = 756: u = 163 + 756*2048 = 1548451, B = 891907858, arrivals 117/225. -/
theorem cell10_arrivals :
    iter 117 891907858 = 1 ∧ iter 225 8027170721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891907858 ↔ P 8027170721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 224, value 2. -/
theorem cell10_meet : iter 224 891907858 = iter 224 8027170721 := by
  decide +kernel
/-- Cell 11 at j = 756: u = 1187 + 756*4096 = 3097763, B = 1784311570, arrivals 115/115. -/
theorem cell11_arrivals :
    iter 115 1784311570 = 1 ∧ iter 115 16058804129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1784311570 ↔ P 16058804129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 18840161. -/
theorem cell11_meet : iter 24 1784311570 = iter 24 16058804129 := by
  decide +kernel
/-- Cell 12 at j = 756: u = 7331 + 756*8192 = 6200483, B = 3571478290, arrivals 78/211. -/
theorem cell12_arrivals :
    iter 78 3571478290 = 1 ∧ iter 211 32143304609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3571478290 ↔ P 32143304609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3571478290 ≠ iter k 32143304609 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 756: u = 3235 + 756*16384 = 12389539, B = 7136374546, arrivals 174/117. -/
theorem cell13_arrivals :
    iter 174 7136374546 = 1 ∧ iter 117 64227370913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7136374546 ↔ P 64227370913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7136374546 ≠ iter k 64227370913 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 756: u = 11427 + 756*32768 = 24784035, B = 14275604242, arrivals 156/202. -/
theorem cell14_arrivals :
    iter 156 14275604242 = 1 ∧ iter 202 128480438177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14275604242 ↔ P 128480438177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 14275604242 = iter 201 128480438177 := by
  decide +kernel
/-- Cell 16 at j = 756: u = 27811 + 756*131072 = 99118243, B = 57092108050, arrivals 101/101. -/
theorem cell16_arrivals :
    iter 101 57092108050 = 1 ∧ iter 101 513828972449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57092108050 ↔ P 513828972449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 120700784. -/
theorem cell16_meet : iter 39 57092108050 = iter 39 513828972449 := by
  decide +kernel
/-- Cell 17 at j = 756: u = 224419 + 756*262144 = 198405283, B = 114281443090, arrivals 121/121. -/
theorem cell17_arrivals :
    iter 121 114281443090 = 1 ∧ iter 121 1028532987809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114281443090 ↔ P 1028532987809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 3368. -/
theorem cell17_meet : iter 90 114281443090 = iter 90 1028532987809 := by
  decide +kernel
/-- Cell 18 at j = 756: u = 93347 + 756*524288 = 396455075, B = 228358123282, arrivals 225/160. -/
theorem cell18_arrivals :
    iter 225 228358123282 = 1 ∧ iter 160 2055223109537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228358123282 ↔ P 2055223109537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 228358123282 ≠ iter k 2055223109537 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 756: u = 409824419 + 756*452984832 = 342866357411, B = 197491021868818, arrivals 295/295. -/
theorem cell28_arrivals :
    iter 295 197491021868818 = 1 ∧ iter 295 1777419196819361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197491021868818 ↔ P 1777419196819361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 3422. -/
theorem cell28_meet : iter 199 197491021868818 = iter 199 1777419196819361 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 756: [3, 4, 5, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6973714 ≠ iter k 62763425 ∧
    iter k 13945618 ≠ iter k 125510561 ∧
    iter k 27870994 ≠ iter k 250838945 ∧
    iter k 3571478290 ≠ iter k 32143304609 ∧
    iter k 7136374546 ≠ iter k 64227370913 ∧
    iter k 228358123282 ≠ iter k 2055223109537 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ756
