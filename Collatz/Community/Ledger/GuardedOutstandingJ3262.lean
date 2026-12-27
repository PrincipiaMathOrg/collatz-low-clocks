set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3262.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3262, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3262 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3262.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3262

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










/-- Cell 0 at j = 3262: u = 0 + 3262*2 = 6524, B = 3757906, arrivals 106/60. -/
theorem cell0_arrivals :
    iter 106 3757906 = 1 ∧ iter 60 33821153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3757906 ↔ P 33821153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3757906 = iter 105 33821153 := by
  decide +kernel
/-- Cell 1 at j = 3262: u = 1 + 3262*4 = 13049, B = 7516306, arrivals 283/61. -/
theorem cell1_arrivals :
    iter 283 7516306 = 1 ∧ iter 61 67646753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7516306 ↔ P 67646753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 282, value 2. -/
theorem cell1_meet : iter 282 7516306 = iter 282 67646753 := by
  decide +kernel
/-- Cell 2 at j = 3262: u = 7 + 3262*8 = 26103, B = 15035410, arrivals 124/162. -/
theorem cell2_arrivals :
    iter 124 15035410 = 1 ∧ iter 162 135318689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15035410 ↔ P 135318689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15035410 = iter 161 135318689 := by
  decide +kernel
/-- Cell 3 at j = 3262: u = 11 + 3262*16 = 52203, B = 30069010, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 30069010 = 1 ∧ iter 125 270621089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30069010 ↔ P 270621089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 101, value 692. -/
theorem cell3_meet : iter 101 30069010 = iter 101 270621089 := by
  decide +kernel
/-- Cell 4 at j = 3262: u = 19 + 3262*32 = 104403, B = 60136210, arrivals 80/118. -/
theorem cell4_arrivals :
    iter 80 60136210 = 1 ∧ iter 118 541225889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60136210 ↔ P 541225889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 60136210 = iter 117 541225889 := by
  decide +kernel
/-- Cell 5 at j = 3262: u = 3 + 3262*64 = 208771, B = 120252178, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 120252178 = 1 ∧ iter 119 1082269601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120252178 ↔ P 1082269601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 429014. -/
theorem cell5_meet : iter 43 120252178 = iter 43 1082269601 := by
  decide +kernel
/-- Cell 6 at j = 3262: u = 99 + 3262*128 = 417635, B = 240557842, arrivals 128/185. -/
theorem cell6_arrivals :
    iter 128 240557842 = 1 ∧ iter 185 2165020577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240557842 ↔ P 2165020577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 240557842 ≠ iter k 2165020577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3262: u = 35 + 3262*256 = 835107, B = 481021714, arrivals 113/129. -/
theorem cell7_arrivals :
    iter 113 481021714 = 1 ∧ iter 129 4329195425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481021714 ↔ P 4329195425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 481021714 = iter 128 4329195425 := by
  decide +kernel
/-- Cell 8 at j = 3262: u = 419 + 3262*512 = 1670563, B = 962244370, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 962244370 = 1 ∧ iter 84 8660199329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962244370 ↔ P 8660199329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 108374726. -/
theorem cell8_meet : iter 19 962244370 = iter 19 8660199329 := by
  decide +kernel
/-- Cell 9 at j = 3262: u = 675 + 3262*1024 = 3340963, B = 1924394770, arrivals 131/188. -/
theorem cell9_arrivals :
    iter 131 1924394770 = 1 ∧ iter 188 17319552929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1924394770 ↔ P 17319552929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1924394770 ≠ iter k 17319552929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3262: u = 163 + 3262*2048 = 6680739, B = 3848105746, arrivals 116/143. -/
theorem cell10_arrivals :
    iter 116 3848105746 = 1 ∧ iter 143 34632951713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3848105746 ↔ P 34632951713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3848105746 ≠ iter k 34632951713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3262: u = 1187 + 3262*4096 = 13362339, B = 7696707346, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 7696707346 = 1 ∧ iter 133 69270366113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7696707346 ↔ P 69270366113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 869798. -/
theorem cell11_meet : iter 67 7696707346 = iter 67 69270366113 := by
  decide +kernel
/-- Cell 12 at j = 3262: u = 7331 + 3262*8192 = 26729635, B = 15396269842, arrivals 118/172. -/
theorem cell12_arrivals :
    iter 118 15396269842 = 1 ∧ iter 172 138566428577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15396269842 ↔ P 138566428577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15396269842 = iter 171 138566428577 := by
  decide +kernel
/-- Cell 13 at j = 3262: u = 3235 + 3262*16384 = 53447843, B = 30785957650, arrivals 119/211. -/
theorem cell13_arrivals :
    iter 119 30785957650 = 1 ∧ iter 211 277073618849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30785957650 ↔ P 277073618849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 210, value 2. -/
theorem cell13_meet : iter 210 30785957650 = iter 210 277073618849 := by
  decide +kernel
/-- Cell 14 at j = 3262: u = 11427 + 3262*32768 = 106900643, B = 61574770450, arrivals 120/120. -/
theorem cell14_arrivals :
    iter 120 61574770450 = 1 ∧ iter 120 554172934049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61574770450 ↔ P 554172934049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 229088. -/
theorem cell14_meet : iter 64 61574770450 = iter 64 554172934049 := by
  decide +kernel
/-- Cell 16 at j = 3262: u = 27811 + 3262*131072 = 427584675, B = 246288772882, arrivals 214/122. -/
theorem cell16_arrivals :
    iter 214 246288772882 = 1 ∧ iter 122 2216598955937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246288772882 ↔ P 2216598955937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 246288772882 = iter 213 2216598955937 := by
  decide +kernel
/-- Cell 17 at j = 3262: u = 224419 + 3262*262144 = 855338147, B = 492674772754, arrivals 120/123. -/
theorem cell17_arrivals :
    iter 120 492674772754 = 1 ∧ iter 123 4434072954785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492674772754 ↔ P 4434072954785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 492674772754 ≠ iter k 4434072954785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3262: u = 93347 + 3262*524288 = 1710320803, B = 985144782610, arrivals 124/132. -/
theorem cell18_arrivals :
    iter 124 985144782610 = 1 ∧ iter 132 8866303043489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985144782610 ↔ P 8866303043489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 131, value 2. -/
theorem cell18_meet : iter 131 985144782610 = iter 131 8866303043489 := by
  decide +kernel
/-- Cell 28 at j = 3262: u = 409824419 + 3262*452984832 = 1478046346403, B = 851354695528210, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 851354695528210 = 1 ∧ iter 213 7662192259753889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851354695528210 ↔ P 7662192259753889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 74, value 6764816594. -/
theorem cell28_meet : iter 74 851354695528210 = iter 74 7662192259753889 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3262: [6, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 240557842 ≠ iter k 2165020577 ∧
    iter k 1924394770 ≠ iter k 17319552929 ∧
    iter k 3848105746 ≠ iter k 34632951713 ∧
    iter k 492674772754 ≠ iter k 4434072954785 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3262
