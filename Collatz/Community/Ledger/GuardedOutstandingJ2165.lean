set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2165.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2165, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2165 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2165.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2165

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










/-- Cell 0 at j = 2165: u = 0 + 2165*2 = 4330, B = 2494162, arrivals 115/91. -/
theorem cell0_arrivals :
    iter 115 2494162 = 1 ∧ iter 91 22447457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2494162 ↔ P 22447457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2494162 = iter 114 22447457 := by
  decide +kernel
/-- Cell 1 at j = 2165: u = 1 + 2165*4 = 8661, B = 4988818, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4988818 = 1 ∧ iter 92 44899361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4988818 ↔ P 44899361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 38, value 189848. -/
theorem cell1_meet : iter 38 4988818 = iter 38 44899361 := by
  decide +kernel
/-- Cell 2 at j = 2165: u = 7 + 2165*8 = 17327, B = 9980434, arrivals 93/93. -/
theorem cell2_arrivals :
    iter 93 9980434 = 1 ∧ iter 93 89823905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9980434 ↔ P 89823905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 632288. -/
theorem cell2_meet : iter 23 9980434 = iter 23 89823905 := by
  decide +kernel
/-- Cell 3 at j = 2165: u = 11 + 2165*16 = 34651, B = 19959058, arrivals 129/94. -/
theorem cell3_arrivals :
    iter 129 19959058 = 1 ∧ iter 94 179631521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19959058 ↔ P 179631521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19959058 ≠ iter k 179631521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2165: u = 19 + 2165*32 = 69299, B = 39916306, arrivals 111/146. -/
theorem cell4_arrivals :
    iter 111 39916306 = 1 ∧ iter 146 359246753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39916306 ↔ P 359246753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 39916306 ≠ iter k 359246753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2165: u = 3 + 2165*64 = 138563, B = 79812370, arrivals 139/120. -/
theorem cell5_arrivals :
    iter 139 79812370 = 1 ∧ iter 120 718311329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79812370 ↔ P 718311329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 79812370 ≠ iter k 718311329 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2165: u = 99 + 2165*128 = 277219, B = 159678226, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 159678226 = 1 ∧ iter 167 1437104033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159678226 ↔ P 1437104033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 109, value 10430. -/
theorem cell6_meet : iter 109 159678226 = iter 109 1437104033 := by
  decide +kernel
/-- Cell 7 at j = 2165: u = 35 + 2165*256 = 554275, B = 319262482, arrivals 130/122. -/
theorem cell7_arrivals :
    iter 130 319262482 = 1 ∧ iter 122 2873362337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319262482 ↔ P 2873362337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 129, value 2. -/
theorem cell7_meet : iter 129 319262482 = iter 129 2873362337 := by
  decide +kernel
/-- Cell 8 at j = 2165: u = 419 + 2165*512 = 1108899, B = 638725906, arrivals 169/169. -/
theorem cell8_arrivals :
    iter 169 638725906 = 1 ∧ iter 169 5748533153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638725906 ↔ P 5748533153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 2400635. -/
theorem cell8_meet : iter 35 638725906 = iter 35 5748533153 := by
  decide +kernel
/-- Cell 9 at j = 2165: u = 675 + 2165*1024 = 2217635, B = 1277357842, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1277357842 = 1 ∧ iter 135 11496220577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277357842 ↔ P 11496220577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 136559378. -/
theorem cell9_meet : iter 27 1277357842 = iter 27 11496220577 := by
  decide +kernel
/-- Cell 10 at j = 2165: u = 163 + 2165*2048 = 4434083, B = 2554031890, arrivals 171/101. -/
theorem cell10_arrivals :
    iter 171 2554031890 = 1 ∧ iter 101 22986287009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2554031890 ↔ P 22986287009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2554031890 = iter 170 22986287009 := by
  decide +kernel
/-- Cell 11 at j = 2165: u = 1187 + 2165*4096 = 8869027, B = 5108559634, arrivals 164/210. -/
theorem cell11_arrivals :
    iter 164 5108559634 = 1 ∧ iter 210 45977036705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5108559634 ↔ P 45977036705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 209, value 2. -/
theorem cell11_meet : iter 209 5108559634 = iter 209 45977036705 := by
  decide +kernel
/-- Cell 12 at j = 2165: u = 7331 + 2165*8192 = 17743011, B = 10219974418, arrivals 230/211. -/
theorem cell12_arrivals :
    iter 230 10219974418 = 1 ∧ iter 211 91979769761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10219974418 ↔ P 91979769761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10219974418 ≠ iter k 91979769761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2165: u = 3235 + 2165*16384 = 35474595, B = 20433366802, arrivals 128/128. -/
theorem cell13_arrivals :
    iter 128 20433366802 = 1 ∧ iter 128 183900301217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20433366802 ↔ P 183900301217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 79, value 45665. -/
theorem cell13_meet : iter 79 20433366802 = iter 79 183900301217 := by
  decide +kernel
/-- Cell 14 at j = 2165: u = 11427 + 2165*32768 = 70954147, B = 40869588754, arrivals 167/189. -/
theorem cell14_arrivals :
    iter 167 40869588754 = 1 ∧ iter 189 367826298785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40869588754 ↔ P 367826298785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 40869588754 = iter 188 367826298785 := by
  decide +kernel
/-- Cell 16 at j = 2165: u = 27811 + 2165*131072 = 283798691, B = 163468046098, arrivals 196/207. -/
theorem cell16_arrivals :
    iter 196 163468046098 = 1 ∧ iter 207 1471212414881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163468046098 ↔ P 1471212414881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 163468046098 ≠ iter k 1471212414881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2165: u = 224419 + 2165*262144 = 567766179, B = 327033319186, arrivals 108/159. -/
theorem cell17_arrivals :
    iter 108 327033319186 = 1 ∧ iter 159 2943299872673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327033319186 ↔ P 2943299872673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 327033319186 ≠ iter k 2943299872673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2165: u = 93347 + 2165*524288 = 1135176867, B = 653861875474, arrivals 217/217. -/
theorem cell18_arrivals :
    iter 217 653861875474 = 1 ∧ iter 217 5884756879265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653861875474 ↔ P 5884756879265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 69437. -/
theorem cell18_meet : iter 104 653861875474 = iter 104 5884756879265 := by
  decide +kernel
/-- Cell 28 at j = 2165: u = 409824419 + 2165*452984832 = 981121985699, B = 565126263762706, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 565126263762706 = 1 ∧ iter 184 5086136373864353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565126263762706 ↔ P 5086136373864353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 4106504. -/
theorem cell28_meet : iter 73 565126263762706 = iter 73 5086136373864353 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2165: [3, 4, 5, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19959058 ≠ iter k 179631521 ∧
    iter k 39916306 ≠ iter k 359246753 ∧
    iter k 79812370 ≠ iter k 718311329 ∧
    iter k 10219974418 ≠ iter k 91979769761 ∧
    iter k 163468046098 ≠ iter k 1471212414881 ∧
    iter k 327033319186 ≠ iter k 2943299872673 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2165
