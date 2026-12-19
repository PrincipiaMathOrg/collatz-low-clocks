set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 531.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 531, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 531 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 531.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ531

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










/-- Cell 0 at j = 531: u = 0 + 531*2 = 1062, B = 611794, arrivals 124/94. -/
theorem cell0_arrivals :
    iter 124 611794 = 1 ∧ iter 94 5506145 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611794 ↔ P 5506145 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 611794 = iter 123 5506145 := by
  decide +kernel
/-- Cell 1 at j = 531: u = 1 + 531*4 = 2125, B = 1224082, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 1224082 = 1 ∧ iter 133 11016737 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1224082 ↔ P 11016737 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 18407. -/
theorem cell1_meet : iter 33 1224082 = iter 33 11016737 := by
  decide +kernel
/-- Cell 2 at j = 531: u = 7 + 531*8 = 4255, B = 2450962, arrivals 115/115. -/
theorem cell2_arrivals :
    iter 115 2450962 = 1 ∧ iter 115 22058657 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2450962 ↔ P 22058657 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 66401. -/
theorem cell2_meet : iter 48 2450962 = iter 48 22058657 := by
  decide +kernel
/-- Cell 3 at j = 531: u = 11 + 531*16 = 8507, B = 4900114, arrivals 143/70. -/
theorem cell3_arrivals :
    iter 143 4900114 = 1 ∧ iter 70 44101025 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4900114 ↔ P 44101025 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4900114 ≠ iter k 44101025 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 531: u = 19 + 531*32 = 17011, B = 9798418, arrivals 117/117. -/
theorem cell4_arrivals :
    iter 117 9798418 = 1 ∧ iter 117 88185761 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9798418 ↔ P 88185761 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 1491500. -/
theorem cell4_meet : iter 36 9798418 = iter 36 88185761 := by
  decide +kernel
/-- Cell 5 at j = 531: u = 3 + 531*64 = 33987, B = 19576594, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 19576594 = 1 ∧ iter 99 176189345 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19576594 ↔ P 176189345 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 73, value 2801. -/
theorem cell5_meet : iter 73 19576594 = iter 73 176189345 := by
  decide +kernel
/-- Cell 6 at j = 531: u = 99 + 531*128 = 68067, B = 39206674, arrivals 119/138. -/
theorem cell6_arrivals :
    iter 119 39206674 = 1 ∧ iter 138 352860065 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39206674 ↔ P 352860065 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 39206674 ≠ iter k 352860065 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 531: u = 35 + 531*256 = 135971, B = 78319378, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 78319378 = 1 ∧ iter 131 704874401 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78319378 ↔ P 704874401 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 26462639. -/
theorem cell7_meet : iter 19 78319378 = iter 19 704874401 := by
  decide +kernel
/-- Cell 8 at j = 531: u = 419 + 531*512 = 272291, B = 156839698, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 156839698 = 1 ∧ iter 178 1411557281 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156839698 ↔ P 1411557281 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 96, value 12791. -/
theorem cell8_meet : iter 96 156839698 = iter 96 1411557281 := by
  decide +kernel
/-- Cell 9 at j = 531: u = 675 + 531*1024 = 544419, B = 313585426, arrivals 141/225. -/
theorem cell9_arrivals :
    iter 141 313585426 = 1 ∧ iter 225 2822268833 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313585426 ↔ P 2822268833 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 224, value 2. -/
theorem cell9_meet : iter 224 313585426 = iter 224 2822268833 := by
  decide +kernel
/-- Cell 10 at j = 531: u = 163 + 531*2048 = 1087651, B = 626487058, arrivals 134/134. -/
theorem cell10_arrivals :
    iter 134 626487058 = 1 ∧ iter 134 5638383521 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626487058 ↔ P 5638383521 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 2354636. -/
theorem cell10_meet : iter 35 626487058 = iter 35 5638383521 := by
  decide +kernel
/-- Cell 11 at j = 531: u = 1187 + 531*4096 = 2176163, B = 1253469970, arrivals 124/200. -/
theorem cell11_arrivals :
    iter 124 1253469970 = 1 ∧ iter 200 11281229729 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1253469970 ↔ P 11281229729 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 199, value 2. -/
theorem cell11_meet : iter 199 1253469970 = iter 199 11281229729 := by
  decide +kernel
/-- Cell 12 at j = 531: u = 7331 + 531*8192 = 4357283, B = 2509795090, arrivals 163/144. -/
theorem cell12_arrivals :
    iter 163 2509795090 = 1 ∧ iter 144 22588155809 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2509795090 ↔ P 22588155809 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2509795090 ≠ iter k 22588155809 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 531: u = 3235 + 531*16384 = 8703139, B = 5013008146, arrivals 164/137. -/
theorem cell13_arrivals :
    iter 164 5013008146 = 1 ∧ iter 137 45117073313 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5013008146 ↔ P 45117073313 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5013008146 ≠ iter k 45117073313 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 531: u = 11427 + 531*32768 = 17411235, B = 10028871442, arrivals 89/230. -/
theorem cell14_arrivals :
    iter 89 10028871442 = 1 ∧ iter 230 90259842977 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10028871442 ↔ P 90259842977 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10028871442 ≠ iter k 90259842977 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 531: u = 27811 + 531*131072 = 69627043, B = 40105176850, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 40105176850 = 1 ∧ iter 129 360946591649 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40105176850 ↔ P 360946591649 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 71, value 31475. -/
theorem cell16_meet : iter 71 40105176850 = iter 71 360946591649 := by
  decide +kernel
/-- Cell 17 at j = 531: u = 224419 + 531*262144 = 139422883, B = 80307580690, arrivals 187/187. -/
theorem cell17_arrivals :
    iter 187 80307580690 = 1 ∧ iter 187 722768226209 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80307580690 ↔ P 722768226209 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 117, value 184403. -/
theorem cell17_meet : iter 117 80307580690 = iter 117 722768226209 := by
  decide +kernel
/-- Cell 18 at j = 531: u = 93347 + 531*524288 = 278490275, B = 160410398482, arrivals 85/188. -/
theorem cell18_arrivals :
    iter 85 160410398482 = 1 ∧ iter 188 1443693586337 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160410398482 ↔ P 1443693586337 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 160410398482 ≠ iter k 1443693586337 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 531: u = 409824419 + 531*452984832 = 240944770211, B = 138784187641618, arrivals 239/296. -/
theorem cell28_arrivals :
    iter 239 138784187641618 = 1 ∧ iter 296 1249057688774561 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138784187641618 ↔ P 1249057688774561 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 138784187641618 ≠ iter k 1249057688774561 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 531: [3, 6, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4900114 ≠ iter k 44101025 ∧
    iter k 39206674 ≠ iter k 352860065 ∧
    iter k 2509795090 ≠ iter k 22588155809 ∧
    iter k 5013008146 ≠ iter k 45117073313 ∧
    iter k 10028871442 ≠ iter k 90259842977 ∧
    iter k 160410398482 ≠ iter k 1443693586337 ∧
    iter k 138784187641618 ≠ iter k 1249057688774561 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ531
