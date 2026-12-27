set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3105.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3105, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3105 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3105.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3105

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










/-- Cell 0 at j = 3105: u = 0 + 3105*2 = 6210, B = 3577042, arrivals 95/114. -/
theorem cell0_arrivals :
    iter 95 3577042 = 1 ∧ iter 114 32193377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3577042 ↔ P 32193377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3577042 ≠ iter k 32193377 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3105: u = 1 + 3105*4 = 12421, B = 7154578, arrivals 126/172. -/
theorem cell1_arrivals :
    iter 126 7154578 = 1 ∧ iter 172 64391201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7154578 ↔ P 64391201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7154578 = iter 171 64391201 := by
  decide +kernel
/-- Cell 2 at j = 3105: u = 7 + 3105*8 = 24847, B = 14311954, arrivals 173/154. -/
theorem cell2_arrivals :
    iter 173 14311954 = 1 ∧ iter 154 128807585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14311954 ↔ P 128807585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14311954 ≠ iter k 128807585 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3105: u = 11 + 3105*16 = 49691, B = 28622098, arrivals 174/109. -/
theorem cell3_arrivals :
    iter 174 28622098 = 1 ∧ iter 109 257598881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28622098 ↔ P 257598881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28622098 ≠ iter k 257598881 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3105: u = 19 + 3105*32 = 99379, B = 57242386, arrivals 102/72. -/
theorem cell4_arrivals :
    iter 102 57242386 = 1 ∧ iter 72 515181473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57242386 ↔ P 515181473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 57242386 = iter 101 515181473 := by
  decide +kernel
/-- Cell 5 at j = 3105: u = 3 + 3105*64 = 198723, B = 114464530, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 114464530 = 1 ∧ iter 157 1030180769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114464530 ↔ P 1030180769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 78, value 13814. -/
theorem cell5_meet : iter 78 114464530 = iter 78 1030180769 := by
  decide +kernel
/-- Cell 6 at j = 3105: u = 99 + 3105*128 = 397539, B = 228982546, arrivals 112/123. -/
theorem cell6_arrivals :
    iter 112 228982546 = 1 ∧ iter 123 2060842913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228982546 ↔ P 2060842913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 228982546 ≠ iter k 2060842913 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3105: u = 35 + 3105*256 = 794915, B = 457871122, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 457871122 = 1 ∧ iter 121 4120840097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457871122 ↔ P 4120840097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68758220. -/
theorem cell7_meet : iter 17 457871122 = iter 17 4120840097 := by
  decide +kernel
/-- Cell 8 at j = 3105: u = 419 + 3105*512 = 1590179, B = 915943186, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 915943186 = 1 ∧ iter 125 8243488673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915943186 ↔ P 8243488673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 116054957. -/
theorem cell8_meet : iter 22 915943186 = iter 22 8243488673 := by
  decide +kernel
/-- Cell 9 at j = 3105: u = 675 + 3105*1024 = 3180195, B = 1831792402, arrivals 161/161. -/
theorem cell9_arrivals :
    iter 161 1831792402 = 1 ∧ iter 161 16486131617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1831792402 ↔ P 16486131617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 49626128. -/
theorem cell9_meet : iter 48 1831792402 = iter 48 16486131617 := by
  decide +kernel
/-- Cell 10 at j = 3105: u = 163 + 3105*2048 = 6359203, B = 3662901010, arrivals 105/124. -/
theorem cell10_arrivals :
    iter 105 3662901010 = 1 ∧ iter 124 32966109089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3662901010 ↔ P 32966109089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3662901010 ≠ iter k 32966109089 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3105: u = 1187 + 3105*4096 = 12719267, B = 7326297874, arrivals 220/220. -/
theorem cell11_arrivals :
    iter 220 7326297874 = 1 ∧ iter 220 65936680865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7326297874 ↔ P 65936680865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 176427443. -/
theorem cell11_meet : iter 45 7326297874 = iter 45 65936680865 := by
  decide +kernel
/-- Cell 12 at j = 3105: u = 7331 + 3105*8192 = 25443491, B = 14655450898, arrivals 80/164. -/
theorem cell12_arrivals :
    iter 80 14655450898 = 1 ∧ iter 164 131899058081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14655450898 ↔ P 131899058081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14655450898 = iter 163 131899058081 := by
  decide +kernel
/-- Cell 13 at j = 3105: u = 3235 + 3105*16384 = 50875555, B = 29304319762, arrivals 165/127. -/
theorem cell13_arrivals :
    iter 165 29304319762 = 1 ∧ iter 127 263738877857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29304319762 ↔ P 263738877857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 29304319762 = iter 164 263738877857 := by
  decide +kernel
/-- Cell 14 at j = 3105: u = 11427 + 3105*32768 = 101756067, B = 58611494674, arrivals 166/166. -/
theorem cell14_arrivals :
    iter 166 58611494674 = 1 ∧ iter 166 527503452065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58611494674 ↔ P 527503452065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 110144873. -/
theorem cell14_meet : iter 36 58611494674 = iter 36 527503452065 := by
  decide +kernel
/-- Cell 16 at j = 3105: u = 27811 + 3105*131072 = 407006371, B = 234435669778, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 234435669778 = 1 ∧ iter 168 2109921028001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234435669778 ↔ P 2109921028001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 18356672. -/
theorem cell16_meet : iter 39 234435669778 = iter 39 2109921028001 := by
  decide +kernel
/-- Cell 17 at j = 3105: u = 224419 + 3105*262144 = 814181539, B = 468968566546, arrivals 169/131. -/
theorem cell17_arrivals :
    iter 169 468968566546 = 1 ∧ iter 131 4220717098913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468968566546 ↔ P 4220717098913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 468968566546 = iter 168 4220717098913 := by
  decide +kernel
/-- Cell 18 at j = 3105: u = 93347 + 3105*524288 = 1628007587, B = 937732370194, arrivals 132/170. -/
theorem cell18_arrivals :
    iter 132 937732370194 = 1 ∧ iter 170 8439591331745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937732370194 ↔ P 8439591331745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 937732370194 = iter 169 8439591331745 := by
  decide +kernel
/-- Cell 28 at j = 3105: u = 409824419 + 3105*452984832 = 1406927727779, B = 810390371200786, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 810390371200786 = 1 ∧ iter 175 7293513340807073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810390371200786 ↔ P 7293513340807073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 119. -/
theorem cell28_meet : iter 152 810390371200786 = iter 152 7293513340807073 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3105: [0, 2, 3, 6, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3577042 ≠ iter k 32193377 ∧
    iter k 14311954 ≠ iter k 128807585 ∧
    iter k 28622098 ≠ iter k 257598881 ∧
    iter k 228982546 ≠ iter k 2060842913 ∧
    iter k 3662901010 ≠ iter k 32966109089 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3105
