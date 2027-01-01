set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3859.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3859, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3859 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3859.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3859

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










/-- Cell 0 at j = 3859: u = 0 + 3859*2 = 7718, B = 4445650, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 4445650 = 1 ∧ iter 95 40010849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4445650 ↔ P 40010849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 227. -/
theorem cell0_meet : iter 84 4445650 = iter 84 40010849 := by
  decide +kernel
/-- Cell 1 at j = 3859: u = 1 + 3859*4 = 15437, B = 8891794, arrivals 147/185. -/
theorem cell1_arrivals :
    iter 147 8891794 = 1 ∧ iter 185 80026145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8891794 ↔ P 80026145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 8891794 = iter 184 80026145 := by
  decide +kernel
/-- Cell 2 at j = 3859: u = 7 + 3859*8 = 30879, B = 17786386, arrivals 232/186. -/
theorem cell2_arrivals :
    iter 232 17786386 = 1 ∧ iter 186 160077473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17786386 ↔ P 160077473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 231, value 2. -/
theorem cell2_meet : iter 231 17786386 = iter 231 160077473 := by
  decide +kernel
/-- Cell 3 at j = 3859: u = 11 + 3859*16 = 61755, B = 35570962, arrivals 98/114. -/
theorem cell3_arrivals :
    iter 98 35570962 = 1 ∧ iter 114 320138657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35570962 ↔ P 320138657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 35570962 = iter 113 320138657 := by
  decide +kernel
/-- Cell 4 at j = 3859: u = 19 + 3859*32 = 123507, B = 71140114, arrivals 188/99. -/
theorem cell4_arrivals :
    iter 188 71140114 = 1 ∧ iter 99 640261025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71140114 ↔ P 640261025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71140114 ≠ iter k 640261025 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3859: u = 3 + 3859*64 = 246979, B = 142259986, arrivals 143/151. -/
theorem cell5_arrivals :
    iter 143 142259986 = 1 ∧ iter 151 1280339873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142259986 ↔ P 1280339873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 142259986 = iter 150 1280339873 := by
  decide +kernel
/-- Cell 6 at j = 3859: u = 99 + 3859*128 = 494051, B = 284573458, arrivals 171/155. -/
theorem cell6_arrivals :
    iter 171 284573458 = 1 ∧ iter 155 2561161121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284573458 ↔ P 2561161121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 170, value 2. -/
theorem cell6_meet : iter 170 284573458 = iter 170 2561161121 := by
  decide +kernel
/-- Cell 7 at j = 3859: u = 35 + 3859*256 = 987939, B = 569052946, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 569052946 = 1 ∧ iter 126 5121476513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569052946 ↔ P 5121476513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 192272231. -/
theorem cell7_meet : iter 19 569052946 = iter 19 5121476513 := by
  decide +kernel
/-- Cell 8 at j = 3859: u = 419 + 3859*512 = 1976227, B = 1138306834, arrivals 103/157. -/
theorem cell8_arrivals :
    iter 103 1138306834 = 1 ∧ iter 157 10244761505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138306834 ↔ P 10244761505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1138306834 = iter 156 10244761505 := by
  decide +kernel
/-- Cell 9 at j = 3859: u = 675 + 3859*1024 = 3952291, B = 2276519698, arrivals 90/104. -/
theorem cell9_arrivals :
    iter 90 2276519698 = 1 ∧ iter 104 20488677281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2276519698 ↔ P 20488677281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 103, value 2. -/
theorem cell9_meet : iter 103 2276519698 = iter 103 20488677281 := by
  decide +kernel
/-- Cell 10 at j = 3859: u = 163 + 3859*2048 = 7903395, B = 4552355602, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 4552355602 = 1 ∧ iter 105 40971200417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4552355602 ↔ P 40971200417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 488333. -/
theorem cell10_meet : iter 75 4552355602 = iter 75 40971200417 := by
  decide +kernel
/-- Cell 11 at j = 3859: u = 1187 + 3859*4096 = 15807651, B = 9105207058, arrivals 195/157. -/
theorem cell11_arrivals :
    iter 195 9105207058 = 1 ∧ iter 157 81946863521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9105207058 ↔ P 81946863521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 9105207058 = iter 194 81946863521 := by
  decide +kernel
/-- Cell 12 at j = 3859: u = 7331 + 3859*8192 = 31620259, B = 18213269266, arrivals 96/242. -/
theorem cell12_arrivals :
    iter 96 18213269266 = 1 ∧ iter 242 163919423393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18213269266 ↔ P 163919423393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18213269266 = iter 241 163919423393 := by
  decide +kernel
/-- Cell 13 at j = 3859: u = 3235 + 3859*16384 = 63229091, B = 36419956498, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36419956498 = 1 ∧ iter 178 327779608481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36419956498 ↔ P 327779608481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 91, value 1173359. -/
theorem cell13_meet : iter 91 36419956498 = iter 91 327779608481 := by
  decide +kernel
/-- Cell 14 at j = 3859: u = 11427 + 3859*32768 = 126463139, B = 72842768146, arrivals 125/179. -/
theorem cell14_arrivals :
    iter 125 72842768146 = 1 ∧ iter 179 655584913313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72842768146 ↔ P 655584913313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 72842768146 = iter 178 655584913313 := by
  decide +kernel
/-- Cell 16 at j = 3859: u = 27811 + 3859*131072 = 505834659, B = 291360763666, arrivals 200/162. -/
theorem cell16_arrivals :
    iter 200 291360763666 = 1 ∧ iter 162 2622246872993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291360763666 ↔ P 2622246872993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 291360763666 = iter 199 2622246872993 := by
  decide +kernel
/-- Cell 17 at j = 3859: u = 224419 + 3859*262144 = 1011838115, B = 582818754322, arrivals 201/182. -/
theorem cell17_arrivals :
    iter 201 582818754322 = 1 ∧ iter 182 5245368788897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582818754322 ↔ P 5245368788897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 582818754322 ≠ iter k 5245368788897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3859: u = 93347 + 3859*524288 = 2023320739, B = 1165432745746, arrivals 137/137. -/
theorem cell18_arrivals :
    iter 137 1165432745746 = 1 ∧ iter 137 10488894711713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165432745746 ↔ P 10488894711713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 206021. -/
theorem cell18_meet : iter 89 1165432745746 = iter 89 10488894711713 := by
  decide +kernel
/-- Cell 28 at j = 3859: u = 409824419 + 3859*452984832 = 1748478291107, B = 1007123495677714, arrivals 207/188. -/
theorem cell28_arrivals :
    iter 207 1007123495677714 = 1 ∧ iter 188 9064111461099425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007123495677714 ↔ P 9064111461099425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1007123495677714 ≠ iter k 9064111461099425 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 3859: [4, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 71140114 ≠ iter k 640261025 ∧
    iter k 582818754322 ≠ iter k 5245368788897 ∧
    iter k 1007123495677714 ≠ iter k 9064111461099425 :=
  ⟨cell4_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3859
