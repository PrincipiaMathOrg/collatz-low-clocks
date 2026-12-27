set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 149.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 149, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 149 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 149.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ149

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










/-- Cell 0 at j = 149: u = 0 + 149*2 = 298, B = 171730, arrivals 38/108. -/
theorem cell0_arrivals :
    iter 38 171730 = 1 ∧ iter 108 1545569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171730 ↔ P 1545569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 171730 = iter 107 1545569 := by
  decide +kernel
/-- Cell 1 at j = 149: u = 1 + 149*4 = 597, B = 343954, arrivals 39/109. -/
theorem cell1_arrivals :
    iter 39 343954 = 1 ∧ iter 109 3095585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343954 ↔ P 3095585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 343954 = iter 108 3095585 := by
  decide +kernel
/-- Cell 2 at j = 149: u = 7 + 149*8 = 1199, B = 690706, arrivals 91/83. -/
theorem cell2_arrivals :
    iter 91 690706 = 1 ∧ iter 83 6216353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 690706 ↔ P 6216353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 90, value 2. -/
theorem cell2_meet : iter 90 690706 = iter 90 6216353 := by
  decide +kernel
/-- Cell 3 at j = 149: u = 11 + 149*16 = 2395, B = 1379602, arrivals 65/65. -/
theorem cell3_arrivals :
    iter 65 1379602 = 1 ∧ iter 65 12416417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379602 ↔ P 12416417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 36875. -/
theorem cell3_meet : iter 29 1379602 = iter 29 12416417 := by
  decide +kernel
/-- Cell 4 at j = 149: u = 19 + 149*32 = 4787, B = 2757394, arrivals 150/77. -/
theorem cell4_arrivals :
    iter 150 2757394 = 1 ∧ iter 77 24816545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2757394 ↔ P 24816545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2757394 ≠ iter k 24816545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 149: u = 3 + 149*64 = 9539, B = 5494546, arrivals 113/140. -/
theorem cell5_arrivals :
    iter 113 5494546 = 1 ∧ iter 140 49450913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5494546 ↔ P 49450913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 5494546 ≠ iter k 49450913 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 149: u = 99 + 149*128 = 19171, B = 11042578, arrivals 144/68. -/
theorem cell6_arrivals :
    iter 144 11042578 = 1 ∧ iter 68 99383201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11042578 ↔ P 99383201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 11042578 = iter 143 99383201 := by
  decide +kernel
/-- Cell 7 at j = 149: u = 35 + 149*256 = 38179, B = 21991186, arrivals 153/69. -/
theorem cell7_arrivals :
    iter 153 21991186 = 1 ∧ iter 69 197920673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21991186 ↔ P 197920673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 152, value 2. -/
theorem cell7_meet : iter 152 21991186 = iter 152 197920673 := by
  decide +kernel
/-- Cell 8 at j = 149: u = 419 + 149*512 = 76707, B = 44183314, arrivals 181/181. -/
theorem cell8_arrivals :
    iter 181 44183314 = 1 ∧ iter 181 397649825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44183314 ↔ P 397649825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 1866089. -/
theorem cell8_meet : iter 22 44183314 = iter 22 397649825 := by
  decide +kernel
/-- Cell 9 at j = 149: u = 675 + 149*1024 = 153251, B = 88272658, arrivals 82/174. -/
theorem cell9_arrivals :
    iter 82 88272658 = 1 ∧ iter 174 794453921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88272658 ↔ P 794453921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 173, value 2. -/
theorem cell9_meet : iter 173 88272658 = iter 173 794453921 := by
  decide +kernel
/-- Cell 10 at j = 149: u = 163 + 149*2048 = 305315, B = 175861522, arrivals 137/175. -/
theorem cell10_arrivals :
    iter 137 175861522 = 1 ∧ iter 175 1582753697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175861522 ↔ P 1582753697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 175861522 = iter 174 1582753697 := by
  decide +kernel
/-- Cell 11 at j = 149: u = 1187 + 149*4096 = 611491, B = 352218898, arrivals 138/157. -/
theorem cell11_arrivals :
    iter 138 352218898 = 1 ∧ iter 157 3169970081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352218898 ↔ P 3169970081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 352218898 ≠ iter k 3169970081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 149: u = 7331 + 149*8192 = 1227939, B = 707292946, arrivals 185/93. -/
theorem cell12_arrivals :
    iter 185 707292946 = 1 ∧ iter 93 6365636513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707292946 ↔ P 6365636513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 707292946 = iter 184 6365636513 := by
  decide +kernel
/-- Cell 13 at j = 149: u = 3235 + 149*16384 = 2444451, B = 1408003858, arrivals 178/121. -/
theorem cell13_arrivals :
    iter 178 1408003858 = 1 ∧ iter 121 12672034721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408003858 ↔ P 12672034721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1408003858 ≠ iter k 12672034721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 149: u = 11427 + 149*32768 = 4893859, B = 2818862866, arrivals 133/125. -/
theorem cell14_arrivals :
    iter 133 2818862866 = 1 ∧ iter 125 25369765793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2818862866 ↔ P 25369765793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 132, value 2. -/
theorem cell14_meet : iter 132 2818862866 = iter 132 25369765793 := by
  decide +kernel
/-- Cell 16 at j = 149: u = 27811 + 149*131072 = 19557539, B = 11265142546, arrivals 124/181. -/
theorem cell16_arrivals :
    iter 124 11265142546 = 1 ∧ iter 181 101386282913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11265142546 ↔ P 101386282913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 11265142546 ≠ iter k 101386282913 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 149: u = 224419 + 149*262144 = 39283875, B = 22627512082, arrivals 247/182. -/
theorem cell17_arrivals :
    iter 247 22627512082 = 1 ∧ iter 182 203647608737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22627512082 ↔ P 203647608737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 22627512082 ≠ iter k 203647608737 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 149: u = 93347 + 149*524288 = 78212259, B = 45050261266, arrivals 153/229. -/
theorem cell18_arrivals :
    iter 153 45050261266 = 1 ∧ iter 229 405452351393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45050261266 ↔ P 405452351393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 228, value 2. -/
theorem cell18_meet : iter 228 45050261266 = iter 228 405452351393 := by
  decide +kernel
/-- Cell 28 at j = 149: u = 409824419 + 149*452984832 = 67904564387, B = 39113029086994, arrivals 210/226. -/
theorem cell28_arrivals :
    iter 210 39113029086994 = 1 ∧ iter 226 352017261782945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39113029086994 ↔ P 352017261782945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 39113029086994 = iter 225 352017261782945 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 149: [4, 5, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2757394 ≠ iter k 24816545 ∧
    iter k 5494546 ≠ iter k 49450913 ∧
    iter k 352218898 ≠ iter k 3169970081 ∧
    iter k 1408003858 ≠ iter k 12672034721 ∧
    iter k 11265142546 ≠ iter k 101386282913 ∧
    iter k 22627512082 ≠ iter k 203647608737 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ149
