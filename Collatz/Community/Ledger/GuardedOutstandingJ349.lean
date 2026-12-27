set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 349.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 349, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 349 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 349.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ349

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










/-- Cell 0 at j = 349: u = 0 + 349*2 = 698, B = 402130, arrivals 79/95. -/
theorem cell0_arrivals :
    iter 79 402130 = 1 ∧ iter 95 3619169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402130 ↔ P 3619169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 2. -/
theorem cell0_meet : iter 94 402130 = iter 94 3619169 := by
  decide +kernel
/-- Cell 1 at j = 349: u = 1 + 349*4 = 1397, B = 804754, arrivals 153/96. -/
theorem cell1_arrivals :
    iter 153 804754 = 1 ∧ iter 96 7242785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804754 ↔ P 7242785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 804754 ≠ iter k 7242785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 349: u = 7 + 349*8 = 2799, B = 1612306, arrivals 127/192. -/
theorem cell2_arrivals :
    iter 127 1612306 = 1 ∧ iter 192 14510753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1612306 ↔ P 14510753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1612306 ≠ iter k 14510753 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 349: u = 11 + 349*16 = 5595, B = 3222802, arrivals 98/101. -/
theorem cell3_arrivals :
    iter 98 3222802 = 1 ∧ iter 101 29005217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3222802 ↔ P 29005217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3222802 ≠ iter k 29005217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 349: u = 19 + 349*32 = 11187, B = 6443794, arrivals 99/240. -/
theorem cell4_arrivals :
    iter 99 6443794 = 1 ∧ iter 240 57994145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6443794 ↔ P 57994145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6443794 ≠ iter k 57994145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 349: u = 3 + 349*64 = 22339, B = 12867346, arrivals 138/100. -/
theorem cell5_arrivals :
    iter 138 12867346 = 1 ∧ iter 100 115806113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12867346 ↔ P 115806113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 12867346 = iter 137 115806113 := by
  decide +kernel
/-- Cell 6 at j = 349: u = 99 + 349*128 = 44771, B = 25788178, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 25788178 = 1 ∧ iter 158 232093601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25788178 ↔ P 232093601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 581546. -/
theorem cell6_meet : iter 34 25788178 = iter 34 232093601 := by
  decide +kernel
/-- Cell 7 at j = 349: u = 35 + 349*256 = 89379, B = 51482386, arrivals 159/102. -/
theorem cell7_arrivals :
    iter 159 51482386 = 1 ∧ iter 102 463341473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51482386 ↔ P 463341473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 51482386 ≠ iter k 463341473 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 349: u = 419 + 349*512 = 179107, B = 103165714, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 103165714 = 1 ∧ iter 160 928491425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103165714 ↔ P 928491425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 43, value 368057. -/
theorem cell8_meet : iter 43 103165714 = iter 43 928491425 := by
  decide +kernel
/-- Cell 9 at j = 349: u = 675 + 349*1024 = 358051, B = 206237458, arrivals 104/107. -/
theorem cell9_arrivals :
    iter 104 206237458 = 1 ∧ iter 107 1856137121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206237458 ↔ P 1856137121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 206237458 ≠ iter k 1856137121 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 349: u = 163 + 349*2048 = 714915, B = 411791122, arrivals 105/162. -/
theorem cell10_arrivals :
    iter 105 411791122 = 1 ∧ iter 162 3706120097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411791122 ↔ P 3706120097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 411791122 ≠ iter k 3706120097 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 349: u = 1187 + 349*4096 = 1430691, B = 824078098, arrivals 209/125. -/
theorem cell11_arrivals :
    iter 209 824078098 = 1 ∧ iter 125 7416702881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824078098 ↔ P 7416702881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 824078098 = iter 208 7416702881 := by
  decide +kernel
/-- Cell 12 at j = 349: u = 7331 + 349*8192 = 2866339, B = 1651011346, arrivals 164/183. -/
theorem cell12_arrivals :
    iter 164 1651011346 = 1 ∧ iter 183 14859102113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1651011346 ↔ P 14859102113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1651011346 ≠ iter k 14859102113 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 349: u = 3235 + 349*16384 = 5721251, B = 3295440658, arrivals 184/222. -/
theorem cell13_arrivals :
    iter 184 3295440658 = 1 ∧ iter 222 29658965921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3295440658 ↔ P 29658965921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 3295440658 = iter 221 29658965921 := by
  decide +kernel
/-- Cell 14 at j = 349: u = 11427 + 349*32768 = 11447459, B = 6593736466, arrivals 223/147. -/
theorem cell14_arrivals :
    iter 223 6593736466 = 1 ∧ iter 147 59343628193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6593736466 ↔ P 59343628193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 6593736466 = iter 222 59343628193 := by
  decide +kernel
/-- Cell 16 at j = 349: u = 27811 + 349*131072 = 45771939, B = 26364636946, arrivals 225/168. -/
theorem cell16_arrivals :
    iter 225 26364636946 = 1 ∧ iter 168 237281732513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26364636946 ↔ P 237281732513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26364636946 ≠ iter k 237281732513 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 349: u = 224419 + 349*262144 = 91712675, B = 52826500882, arrivals 169/234. -/
theorem cell17_arrivals :
    iter 169 52826500882 = 1 ∧ iter 234 475438507937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52826500882 ↔ P 475438507937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 52826500882 ≠ iter k 475438507937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 349: u = 93347 + 349*524288 = 183069859, B = 105448238866, arrivals 170/208. -/
theorem cell18_arrivals :
    iter 170 105448238866 = 1 ∧ iter 208 949034149793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105448238866 ↔ P 949034149793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 105448238866 = iter 207 949034149793 := by
  decide +kernel
/-- Cell 28 at j = 349: u = 409824419 + 349*452984832 = 158501530787, B = 91296881733394, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 91296881733394 = 1 ∧ iter 251 821671935600545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91296881733394 ↔ P 821671935600545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 17234471. -/
theorem cell28_meet : iter 100 91296881733394 = iter 100 821671935600545 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 349: [1, 2, 3, 4, 7, 9, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 804754 ≠ iter k 7242785 ∧
    iter k 1612306 ≠ iter k 14510753 ∧
    iter k 3222802 ≠ iter k 29005217 ∧
    iter k 6443794 ≠ iter k 57994145 ∧
    iter k 51482386 ≠ iter k 463341473 ∧
    iter k 206237458 ≠ iter k 1856137121 ∧
    iter k 411791122 ≠ iter k 3706120097 ∧
    iter k 1651011346 ≠ iter k 14859102113 ∧
    iter k 26364636946 ≠ iter k 237281732513 ∧
    iter k 52826500882 ≠ iter k 475438507937 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ349
