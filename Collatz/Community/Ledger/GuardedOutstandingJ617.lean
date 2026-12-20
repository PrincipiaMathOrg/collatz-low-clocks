set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 617.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 617, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 617 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 617.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ617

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










/-- Cell 0 at j = 617: u = 0 + 617*2 = 1234, B = 710866, arrivals 67/102. -/
theorem cell0_arrivals :
    iter 67 710866 = 1 ∧ iter 102 6397793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710866 ↔ P 6397793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 710866 ≠ iter k 6397793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 617: u = 1 + 617*4 = 2469, B = 1422226, arrivals 130/152. -/
theorem cell1_arrivals :
    iter 130 1422226 = 1 ∧ iter 152 12800033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1422226 ↔ P 12800033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 151, value 2. -/
theorem cell1_meet : iter 151 1422226 = iter 151 12800033 := by
  decide +kernel
/-- Cell 2 at j = 617: u = 7 + 617*8 = 4943, B = 2847250, arrivals 101/139. -/
theorem cell2_arrivals :
    iter 101 2847250 = 1 ∧ iter 139 25625249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2847250 ↔ P 25625249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 2847250 = iter 138 25625249 := by
  decide +kernel
/-- Cell 3 at j = 617: u = 11 + 617*16 = 9883, B = 5692690, arrivals 178/178. -/
theorem cell3_arrivals :
    iter 178 5692690 = 1 ∧ iter 178 51234209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5692690 ↔ P 51234209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 1155377. -/
theorem cell3_meet : iter 34 5692690 = iter 34 51234209 := by
  decide +kernel
/-- Cell 4 at j = 617: u = 19 + 617*32 = 19763, B = 11383570, arrivals 71/141. -/
theorem cell4_arrivals :
    iter 71 11383570 = 1 ∧ iter 141 102452129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11383570 ↔ P 102452129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 11383570 = iter 140 102452129 := by
  decide +kernel
/-- Cell 5 at j = 617: u = 3 + 617*64 = 39491, B = 22746898, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 22746898 = 1 ∧ iter 123 204722081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22746898 ↔ P 204722081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 45, value 182594. -/
theorem cell5_meet : iter 45 22746898 = iter 45 204722081 := by
  decide +kernel
/-- Cell 6 at j = 617: u = 99 + 617*128 = 79075, B = 45547282, arrivals 173/200. -/
theorem cell6_arrivals :
    iter 173 45547282 = 1 ∧ iter 200 409925537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45547282 ↔ P 409925537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45547282 ≠ iter k 409925537 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 617: u = 35 + 617*256 = 157987, B = 91000594, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 91000594 = 1 ∧ iter 90 819005345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91000594 ↔ P 819005345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 13665503. -/
theorem cell7_meet : iter 17 91000594 = iter 17 819005345 := by
  decide +kernel
/-- Cell 8 at j = 617: u = 419 + 617*512 = 316323, B = 182202130, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 182202130 = 1 ∧ iter 145 1639819169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182202130 ↔ P 1639819169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 10260443. -/
theorem cell8_meet : iter 20 182202130 = iter 20 1639819169 := by
  decide +kernel
/-- Cell 9 at j = 617: u = 675 + 617*1024 = 632483, B = 364310290, arrivals 184/184. -/
theorem cell9_arrivals :
    iter 184 364310290 = 1 ∧ iter 184 3278792609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364310290 ↔ P 3278792609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 10257797. -/
theorem cell9_meet : iter 21 364310290 = iter 21 3278792609 := by
  decide +kernel
/-- Cell 10 at j = 617: u = 163 + 617*2048 = 1263779, B = 727936786, arrivals 128/109. -/
theorem cell10_arrivals :
    iter 128 727936786 = 1 ∧ iter 109 6551431073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727936786 ↔ P 6551431073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 727936786 ≠ iter k 6551431073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 617: u = 1187 + 617*4096 = 2528419, B = 1456369426, arrivals 178/162. -/
theorem cell11_arrivals :
    iter 178 1456369426 = 1 ∧ iter 162 13107324833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1456369426 ↔ P 13107324833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 1456369426 = iter 177 13107324833 := by
  decide +kernel
/-- Cell 12 at j = 617: u = 7331 + 617*8192 = 5061795, B = 2915594002, arrivals 168/214. -/
theorem cell12_arrivals :
    iter 168 2915594002 = 1 ∧ iter 214 26240346017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2915594002 ↔ P 26240346017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 2915594002 = iter 213 26240346017 := by
  decide +kernel
/-- Cell 13 at j = 617: u = 3235 + 617*16384 = 10112163, B = 5824605970, arrivals 80/153. -/
theorem cell13_arrivals :
    iter 80 5824605970 = 1 ∧ iter 153 52421453729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5824605970 ↔ P 52421453729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5824605970 ≠ iter k 52421453729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 617: u = 11427 + 617*32768 = 20229283, B = 11652067090, arrivals 97/97. -/
theorem cell14_arrivals :
    iter 97 11652067090 = 1 ∧ iter 97 104868603809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11652067090 ↔ P 104868603809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 79, value 965. -/
theorem cell14_meet : iter 79 11652067090 = iter 79 104868603809 := by
  decide +kernel
/-- Cell 16 at j = 617: u = 27811 + 617*131072 = 80899235, B = 46597959442, arrivals 145/294. -/
theorem cell16_arrivals :
    iter 145 46597959442 = 1 ∧ iter 294 419381634977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46597959442 ↔ P 419381634977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 46597959442 ≠ iter k 419381634977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 617: u = 224419 + 617*262144 = 161967267, B = 93293145874, arrivals 173/168. -/
theorem cell17_arrivals :
    iter 173 93293145874 = 1 ∧ iter 168 839638312865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93293145874 ↔ P 839638312865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 93293145874 ≠ iter k 839638312865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 617: u = 93347 + 617*524288 = 323579043, B = 186381528850, arrivals 258/185. -/
theorem cell18_arrivals :
    iter 258 186381528850 = 1 ∧ iter 185 1677433759649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186381528850 ↔ P 1677433759649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 186381528850 ≠ iter k 1677433759649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 617: u = 409824419 + 617*452984832 = 279901465763, B = 161223244279570, arrivals 160/206. -/
theorem cell28_arrivals :
    iter 160 161223244279570 = 1 ∧ iter 206 1451009198516129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161223244279570 ↔ P 1451009198516129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 205, value 2. -/
theorem cell28_meet : iter 205 161223244279570 = iter 205 1451009198516129 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 617: [0, 6, 10, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 710866 ≠ iter k 6397793 ∧
    iter k 45547282 ≠ iter k 409925537 ∧
    iter k 727936786 ≠ iter k 6551431073 ∧
    iter k 5824605970 ≠ iter k 52421453729 ∧
    iter k 46597959442 ≠ iter k 419381634977 ∧
    iter k 93293145874 ≠ iter k 839638312865 ∧
    iter k 186381528850 ≠ iter k 1677433759649 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ617
