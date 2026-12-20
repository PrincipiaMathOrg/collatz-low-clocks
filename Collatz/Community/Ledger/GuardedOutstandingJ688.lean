set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 688.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 688, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 688 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 688.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ688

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










/-- Cell 0 at j = 688: u = 0 + 688*2 = 1376, B = 792658, arrivals 69/99. -/
theorem cell0_arrivals :
    iter 69 792658 = 1 ∧ iter 99 7133921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792658 ↔ P 7133921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 792658 = iter 98 7133921 := by
  decide +kernel
/-- Cell 1 at j = 688: u = 1 + 688*4 = 2753, B = 1585810, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 1585810 = 1 ∧ iter 70 14272289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1585810 ↔ P 14272289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 1415. -/
theorem cell1_meet : iter 45 1585810 = iter 45 14272289 := by
  decide +kernel
/-- Cell 2 at j = 688: u = 7 + 688*8 = 5511, B = 3174418, arrivals 128/117. -/
theorem cell2_arrivals :
    iter 128 3174418 = 1 ∧ iter 117 28569761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3174418 ↔ P 28569761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3174418 ≠ iter k 28569761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 688: u = 11 + 688*16 = 11019, B = 6347026, arrivals 156/156. -/
theorem cell3_arrivals :
    iter 156 6347026 = 1 ∧ iter 156 57123233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6347026 ↔ P 57123233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 533. -/
theorem cell3_meet : iter 134 6347026 = iter 134 57123233 := by
  decide +kernel
/-- Cell 4 at j = 688: u = 19 + 688*32 = 22035, B = 12692242, arrivals 195/195. -/
theorem cell4_arrivals :
    iter 195 12692242 = 1 ∧ iter 195 114230177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12692242 ↔ P 114230177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 33, value 572447. -/
theorem cell4_meet : iter 33 12692242 = iter 33 114230177 := by
  decide +kernel
/-- Cell 5 at j = 688: u = 3 + 688*64 = 44035, B = 25364242, arrivals 158/196. -/
theorem cell5_arrivals :
    iter 158 25364242 = 1 ∧ iter 196 228278177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25364242 ↔ P 228278177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 25364242 = iter 195 228278177 := by
  decide +kernel
/-- Cell 6 at j = 688: u = 99 + 688*128 = 88163, B = 50781970, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 50781970 = 1 ∧ iter 121 457037729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50781970 ↔ P 457037729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 24430430. -/
theorem cell6_meet : iter 28 50781970 = iter 28 457037729 := by
  decide +kernel
/-- Cell 7 at j = 688: u = 35 + 688*256 = 176163, B = 101469970, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 101469970 = 1 ∧ iter 160 913229729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101469970 ↔ P 913229729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10158455. -/
theorem cell7_meet : iter 16 101469970 = iter 16 913229729 := by
  decide +kernel
/-- Cell 8 at j = 688: u = 419 + 688*512 = 352675, B = 203140882, arrivals 91/91. -/
theorem cell8_arrivals :
    iter 91 203140882 = 1 ∧ iter 91 1828267937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203140882 ↔ P 1828267937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 15252770. -/
theorem cell8_meet : iter 18 203140882 = iter 18 1828267937 := by
  decide +kernel
/-- Cell 9 at j = 688: u = 675 + 688*1024 = 705187, B = 406187794, arrivals 143/143. -/
theorem cell9_arrivals :
    iter 143 406187794 = 1 ∧ iter 143 3655690145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406187794 ↔ P 3655690145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 54, value 515828. -/
theorem cell9_meet : iter 54 406187794 = iter 54 3655690145 := by
  decide +kernel
/-- Cell 10 at j = 688: u = 163 + 688*2048 = 1409187, B = 811691794, arrivals 125/117. -/
theorem cell10_arrivals :
    iter 125 811691794 = 1 ∧ iter 117 7305226145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811691794 ↔ P 7305226145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 2. -/
theorem cell10_meet : iter 124 811691794 = iter 124 7305226145 := by
  decide +kernel
/-- Cell 11 at j = 688: u = 1187 + 688*4096 = 2819235, B = 1623879442, arrivals 80/191. -/
theorem cell11_arrivals :
    iter 80 1623879442 = 1 ∧ iter 191 14614914977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1623879442 ↔ P 14614914977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1623879442 ≠ iter k 14614914977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 688: u = 7331 + 688*8192 = 5643427, B = 3250614034, arrivals 127/184. -/
theorem cell12_arrivals :
    iter 127 3250614034 = 1 ∧ iter 184 29255526305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3250614034 ↔ P 29255526305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3250614034 ≠ iter k 29255526305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 688: u = 3235 + 688*16384 = 11275427, B = 6494646034, arrivals 204/204. -/
theorem cell13_arrivals :
    iter 204 6494646034 = 1 ∧ iter 204 58451814305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6494646034 ↔ P 58451814305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 13730600. -/
theorem cell13_meet : iter 39 6494646034 = iter 39 58451814305 := by
  decide +kernel
/-- Cell 14 at j = 688: u = 11427 + 688*32768 = 22555811, B = 12992147218, arrivals 186/186. -/
theorem cell14_arrivals :
    iter 186 12992147218 = 1 ∧ iter 186 116929324961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12992147218 ↔ P 116929324961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 31, value 28936676. -/
theorem cell14_meet : iter 31 12992147218 = iter 31 116929324961 := by
  decide +kernel
/-- Cell 16 at j = 688: u = 27811 + 688*131072 = 90205347, B = 51958279954, arrivals 169/291. -/
theorem cell16_arrivals :
    iter 169 51958279954 = 1 ∧ iter 291 467624519585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51958279954 ↔ P 467624519585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 290, value 2. -/
theorem cell16_meet : iter 290 51958279954 = iter 290 467624519585 := by
  decide +kernel
/-- Cell 17 at j = 688: u = 224419 + 688*262144 = 180579491, B = 104013786898, arrivals 189/170. -/
theorem cell17_arrivals :
    iter 189 104013786898 = 1 ∧ iter 170 936124082081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104013786898 ↔ P 936124082081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 104013786898 ≠ iter k 936124082081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 688: u = 93347 + 688*524288 = 360803491, B = 207822810898, arrivals 209/133. -/
theorem cell18_arrivals :
    iter 209 207822810898 = 1 ∧ iter 133 1870405298081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207822810898 ↔ P 1870405298081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 208, value 2. -/
theorem cell18_meet : iter 208 207822810898 = iter 208 1870405298081 := by
  decide +kernel
/-- Cell 28 at j = 688: u = 409824419 + 688*452984832 = 312063388835, B = 179748511969042, arrivals 233/176. -/
theorem cell28_arrivals :
    iter 233 179748511969042 = 1 ∧ iter 176 1617736607721377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179748511969042 ↔ P 1617736607721377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 179748511969042 ≠ iter k 1617736607721377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 688: [2, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3174418 ≠ iter k 28569761 ∧
    iter k 1623879442 ≠ iter k 14614914977 ∧
    iter k 3250614034 ≠ iter k 29255526305 ∧
    iter k 104013786898 ≠ iter k 936124082081 ∧
    iter k 179748511969042 ≠ iter k 1617736607721377 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ688
