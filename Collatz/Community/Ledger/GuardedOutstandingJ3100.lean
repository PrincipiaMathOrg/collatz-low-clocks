set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3100.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3100, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3100 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3100.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3100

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










/-- Cell 0 at j = 3100: u = 0 + 3100*2 = 6200, B = 3571282, arrivals 171/152. -/
theorem cell0_arrivals :
    iter 171 3571282 = 1 ∧ iter 152 32141537 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3571282 ↔ P 32141537 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3571282 ≠ iter k 32141537 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3100: u = 1 + 3100*4 = 12401, B = 7143058, arrivals 107/172. -/
theorem cell1_arrivals :
    iter 107 7143058 = 1 ∧ iter 172 64287521 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7143058 ↔ P 64287521 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7143058 ≠ iter k 64287521 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3100: u = 7 + 3100*8 = 24807, B = 14288914, arrivals 116/100. -/
theorem cell2_arrivals :
    iter 116 14288914 = 1 ∧ iter 100 128600225 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14288914 ↔ P 128600225 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14288914 = iter 115 128600225 := by
  decide +kernel
/-- Cell 3 at j = 3100: u = 11 + 3100*16 = 49611, B = 28576018, arrivals 117/117. -/
theorem cell3_arrivals :
    iter 117 28576018 = 1 ∧ iter 117 257184161 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28576018 ↔ P 257184161 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 57, value 40826. -/
theorem cell3_meet : iter 57 28576018 = iter 57 257184161 := by
  decide +kernel
/-- Cell 4 at j = 3100: u = 19 + 3100*32 = 99219, B = 57150226, arrivals 175/175. -/
theorem cell4_arrivals :
    iter 175 57150226 = 1 ∧ iter 175 514352033 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57150226 ↔ P 514352033 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2072. -/
theorem cell4_meet : iter 94 57150226 = iter 94 514352033 := by
  decide +kernel
/-- Cell 5 at j = 3100: u = 3 + 3100*64 = 198403, B = 114280210, arrivals 157/103. -/
theorem cell5_arrivals :
    iter 157 114280210 = 1 ∧ iter 103 1028521889 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114280210 ↔ P 1028521889 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 114280210 = iter 156 1028521889 := by
  decide +kernel
/-- Cell 6 at j = 3100: u = 99 + 3100*128 = 396899, B = 228613906, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 228613906 = 1 ∧ iter 177 2057525153 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228613906 ↔ P 2057525153 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 389. -/
theorem cell6_meet : iter 100 228613906 = iter 100 2057525153 := by
  decide +kernel
/-- Cell 7 at j = 3100: u = 35 + 3100*256 = 793635, B = 457133842, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 457133842 = 1 ∧ iter 178 4114204577 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457133842 ↔ P 4114204577 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45765002. -/
theorem cell7_meet : iter 16 457133842 = iter 16 4114204577 := by
  decide +kernel
/-- Cell 8 at j = 3100: u = 419 + 3100*512 = 1587619, B = 914468626, arrivals 122/106. -/
theorem cell8_arrivals :
    iter 122 914468626 = 1 ∧ iter 106 8230217633 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 914468626 ↔ P 8230217633 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 2. -/
theorem cell8_meet : iter 121 914468626 = iter 121 8230217633 := by
  decide +kernel
/-- Cell 9 at j = 3100: u = 675 + 3100*1024 = 3175075, B = 1828843282, arrivals 237/237. -/
theorem cell9_arrivals :
    iter 237 1828843282 = 1 ∧ iter 237 16459589537 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1828843282 ↔ P 16459589537 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 21724157. -/
theorem cell9_meet : iter 27 1828843282 = iter 27 16459589537 := by
  decide +kernel
/-- Cell 10 at j = 3100: u = 163 + 3100*2048 = 6348963, B = 3657002770, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3657002770 = 1 ∧ iter 162 32913024929 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3657002770 ↔ P 32913024929 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 82, value 60323474. -/
theorem cell10_meet : iter 82 3657002770 = iter 82 32913024929 := by
  decide +kernel
/-- Cell 11 at j = 3100: u = 1187 + 3100*4096 = 12698787, B = 7314501394, arrivals 182/125. -/
theorem cell11_arrivals :
    iter 182 7314501394 = 1 ∧ iter 125 65830512545 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7314501394 ↔ P 65830512545 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7314501394 ≠ iter k 65830512545 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3100: u = 7331 + 3100*8192 = 25402531, B = 14631857938, arrivals 167/164. -/
theorem cell12_arrivals :
    iter 167 14631857938 = 1 ∧ iter 164 131686721441 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14631857938 ↔ P 131686721441 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14631857938 ≠ iter k 131686721441 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3100: u = 3235 + 3100*16384 = 50793635, B = 29257133842, arrivals 222/222. -/
theorem cell13_arrivals :
    iter 222 29257133842 = 1 ∧ iter 222 263314204577 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29257133842 ↔ P 263314204577 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 128, value 23915. -/
theorem cell13_meet : iter 128 29257133842 = iter 128 263314204577 := by
  decide +kernel
/-- Cell 14 at j = 3100: u = 11427 + 3100*32768 = 101592227, B = 58517122834, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 58517122834 = 1 ∧ iter 147 526654105505 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58517122834 ↔ P 526654105505 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 6192659. -/
theorem cell14_meet : iter 56 58517122834 = iter 56 526654105505 := by
  decide +kernel
/-- Cell 16 at j = 3100: u = 27811 + 3100*131072 = 406351011, B = 234058182418, arrivals 225/225. -/
theorem cell16_arrivals :
    iter 225 234058182418 = 1 ∧ iter 225 2106523641761 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234058182418 ↔ P 2106523641761 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 390978425. -/
theorem cell16_meet : iter 33 234058182418 = iter 33 2106523641761 := by
  decide +kernel
/-- Cell 17 at j = 3100: u = 224419 + 3100*262144 = 812870819, B = 468213591826, arrivals 161/150. -/
theorem cell17_arrivals :
    iter 161 468213591826 = 1 ∧ iter 150 4213922326433 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468213591826 ↔ P 4213922326433 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 468213591826 ≠ iter k 4213922326433 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3100: u = 93347 + 3100*524288 = 1625386147, B = 936222420754, arrivals 170/170. -/
theorem cell18_arrivals :
    iter 170 936222420754 = 1 ∧ iter 170 8426001786785 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936222420754 ↔ P 8426001786785 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 70534361. -/
theorem cell18_meet : iter 66 936222420754 = iter 66 8426001786785 := by
  decide +kernel
/-- Cell 28 at j = 3100: u = 409824419 + 3100*452984832 = 1404662803619, B = 809085774884626, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 809085774884626 = 1 ∧ iter 213 7281771973961633 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809085774884626 ↔ P 7281771973961633 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 821. -/
theorem cell28_meet : iter 192 809085774884626 = iter 192 7281771973961633 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3100: [0, 1, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3571282 ≠ iter k 32141537 ∧
    iter k 7143058 ≠ iter k 64287521 ∧
    iter k 7314501394 ≠ iter k 65830512545 ∧
    iter k 14631857938 ≠ iter k 131686721441 ∧
    iter k 468213591826 ≠ iter k 4213922326433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3100
