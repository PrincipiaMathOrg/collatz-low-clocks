set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 724.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 724, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 724 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 724.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ724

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










/-- Cell 0 at j = 724: u = 0 + 724*2 = 1448, B = 834130, arrivals 91/77. -/
theorem cell0_arrivals :
    iter 91 834130 = 1 ∧ iter 77 7507169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834130 ↔ P 7507169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 2. -/
theorem cell0_meet : iter 90 834130 = iter 90 7507169 := by
  decide +kernel
/-- Cell 1 at j = 724: u = 1 + 724*4 = 2897, B = 1668754, arrivals 89/92. -/
theorem cell1_arrivals :
    iter 89 1668754 = 1 ∧ iter 92 15018785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1668754 ↔ P 15018785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1668754 ≠ iter k 15018785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 724: u = 7 + 724*8 = 5799, B = 3340306, arrivals 125/117. -/
theorem cell2_arrivals :
    iter 125 3340306 = 1 ∧ iter 117 30062753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3340306 ↔ P 30062753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 3340306 = iter 124 30062753 := by
  decide +kernel
/-- Cell 3 at j = 724: u = 11 + 724*16 = 11595, B = 6678802, arrivals 94/137. -/
theorem cell3_arrivals :
    iter 94 6678802 = 1 ∧ iter 137 60109217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6678802 ↔ P 60109217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6678802 ≠ iter k 60109217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 724: u = 19 + 724*32 = 23187, B = 13355794, arrivals 46/127. -/
theorem cell4_arrivals :
    iter 46 13355794 = 1 ∧ iter 127 120202145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13355794 ↔ P 120202145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13355794 ≠ iter k 120202145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 724: u = 3 + 724*64 = 46339, B = 26691346, arrivals 204/128. -/
theorem cell5_arrivals :
    iter 204 26691346 = 1 ∧ iter 128 240222113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26691346 ↔ P 240222113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 203, value 2. -/
theorem cell5_meet : iter 203 26691346 = iter 203 240222113 := by
  decide +kernel
/-- Cell 6 at j = 724: u = 99 + 724*128 = 92771, B = 53436178, arrivals 64/140. -/
theorem cell6_arrivals :
    iter 64 53436178 = 1 ∧ iter 140 480925601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53436178 ↔ P 480925601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 139, value 2. -/
theorem cell6_meet : iter 139 53436178 = iter 139 480925601 := by
  decide +kernel
/-- Cell 7 at j = 724: u = 35 + 724*256 = 185379, B = 106778386, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 106778386 = 1 ∧ iter 114 961005473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106778386 ↔ P 961005473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 10689896. -/
theorem cell7_meet : iter 16 106778386 = iter 16 961005473 := by
  decide +kernel
/-- Cell 8 at j = 724: u = 419 + 724*512 = 371107, B = 213757714, arrivals 123/99. -/
theorem cell8_arrivals :
    iter 123 213757714 = 1 ∧ iter 99 1923819425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213757714 ↔ P 1923819425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 2. -/
theorem cell8_meet : iter 122 213757714 = iter 122 1923819425 := by
  decide +kernel
/-- Cell 9 at j = 724: u = 675 + 724*1024 = 742051, B = 427421458, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 427421458 = 1 ∧ iter 154 3846793121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427421458 ↔ P 3846793121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 3049751. -/
theorem cell9_meet : iter 42 427421458 = iter 42 3846793121 := by
  decide +kernel
/-- Cell 10 at j = 724: u = 163 + 724*2048 = 1482915, B = 854159122, arrivals 101/217. -/
theorem cell10_arrivals :
    iter 101 854159122 = 1 ∧ iter 217 7687432097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854159122 ↔ P 7687432097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 854159122 = iter 216 7687432097 := by
  decide +kernel
/-- Cell 11 at j = 724: u = 1187 + 724*4096 = 2966691, B = 1708814098, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 1708814098 = 1 ∧ iter 102 15379326881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1708814098 ↔ P 15379326881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 95, value 128. -/
theorem cell11_meet : iter 95 1708814098 = iter 95 15379326881 := by
  decide +kernel
/-- Cell 12 at j = 724: u = 7331 + 724*8192 = 5938339, B = 3420483346, arrivals 135/184. -/
theorem cell12_arrivals :
    iter 135 3420483346 = 1 ∧ iter 184 30784350113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3420483346 ↔ P 30784350113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3420483346 ≠ iter k 30784350113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 724: u = 3235 + 724*16384 = 11865251, B = 6834384658, arrivals 109/212. -/
theorem cell13_arrivals :
    iter 109 6834384658 = 1 ∧ iter 212 61509461921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6834384658 ↔ P 61509461921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6834384658 ≠ iter k 61509461921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 724: u = 11427 + 724*32768 = 23735459, B = 13671624466, arrivals 213/175. -/
theorem cell14_arrivals :
    iter 213 13671624466 = 1 ∧ iter 175 123044620193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13671624466 ↔ P 123044620193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 13671624466 = iter 212 123044620193 := by
  decide +kernel
/-- Cell 16 at j = 724: u = 27811 + 724*131072 = 94923939, B = 54676188946, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 54676188946 = 1 ∧ iter 123 492085700513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54676188946 ↔ P 492085700513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 68499668. -/
theorem cell16_meet : iter 35 54676188946 = iter 35 492085700513 := by
  decide +kernel
/-- Cell 17 at j = 724: u = 224419 + 724*262144 = 190016675, B = 109449604882, arrivals 124/235. -/
theorem cell17_arrivals :
    iter 124 109449604882 = 1 ∧ iter 235 985046443937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109449604882 ↔ P 985046443937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 109449604882 ≠ iter k 985046443937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 724: u = 93347 + 724*524288 = 379677859, B = 218694446866, arrivals 125/206. -/
theorem cell18_arrivals :
    iter 125 218694446866 = 1 ∧ iter 206 1968250021793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218694446866 ↔ P 1968250021793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 218694446866 ≠ iter k 1968250021793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 724: u = 409824419 + 724*452984832 = 328370842787, B = 189141605445394, arrivals 214/184. -/
theorem cell28_arrivals :
    iter 214 189141605445394 = 1 ∧ iter 184 1702274449008545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189141605445394 ↔ P 1702274449008545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 189141605445394 = iter 213 1702274449008545 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 724: [1, 3, 4, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1668754 ≠ iter k 15018785 ∧
    iter k 6678802 ≠ iter k 60109217 ∧
    iter k 13355794 ≠ iter k 120202145 ∧
    iter k 3420483346 ≠ iter k 30784350113 ∧
    iter k 6834384658 ≠ iter k 61509461921 ∧
    iter k 109449604882 ≠ iter k 985046443937 ∧
    iter k 218694446866 ≠ iter k 1968250021793 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ724
