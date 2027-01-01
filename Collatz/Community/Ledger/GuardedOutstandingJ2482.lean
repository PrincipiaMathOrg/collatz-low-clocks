set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2482.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2482, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2482 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2482.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2482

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










/-- Cell 0 at j = 2482: u = 0 + 2482*2 = 4964, B = 2859346, arrivals 158/74. -/
theorem cell0_arrivals :
    iter 158 2859346 = 1 ∧ iter 74 25734113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2859346 ↔ P 25734113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 157, value 2. -/
theorem cell0_meet : iter 157 2859346 = iter 157 25734113 := by
  decide +kernel
/-- Cell 1 at j = 2482: u = 1 + 2482*4 = 9929, B = 5719186, arrivals 102/102. -/
theorem cell1_arrivals :
    iter 102 5719186 = 1 ∧ iter 102 51472673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5719186 ↔ P 51472673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 78, value 692. -/
theorem cell1_meet : iter 78 5719186 = iter 78 51472673 := by
  decide +kernel
/-- Cell 2 at j = 2482: u = 7 + 2482*8 = 19863, B = 11441170, arrivals 160/103. -/
theorem cell2_arrivals :
    iter 160 11441170 = 1 ∧ iter 103 102970529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11441170 ↔ P 102970529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11441170 ≠ iter k 102970529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2482: u = 11 + 2482*16 = 39723, B = 22880530, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22880530 = 1 ∧ iter 161 205924769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22880530 ↔ P 205924769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 1306064. -/
theorem cell3_meet : iter 39 22880530 = iter 39 205924769 := by
  decide +kernel
/-- Cell 4 at j = 2482: u = 19 + 2482*32 = 79443, B = 45759250, arrivals 105/143. -/
theorem cell4_arrivals :
    iter 105 45759250 = 1 ∧ iter 143 411833249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45759250 ↔ P 411833249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 45759250 = iter 142 411833249 := by
  decide +kernel
/-- Cell 5 at j = 2482: u = 3 + 2482*64 = 158851, B = 91498258, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 91498258 = 1 ∧ iter 125 823484321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91498258 ↔ P 823484321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 4126727. -/
theorem cell5_meet : iter 33 91498258 = iter 33 823484321 := by
  decide +kernel
/-- Cell 6 at j = 2482: u = 99 + 2482*128 = 317795, B = 183050002, arrivals 164/99. -/
theorem cell6_arrivals :
    iter 164 183050002 = 1 ∧ iter 99 1647450017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183050002 ↔ P 1647450017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 183050002 ≠ iter k 1647450017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2482: u = 35 + 2482*256 = 635427, B = 366006034, arrivals 81/165. -/
theorem cell7_arrivals :
    iter 81 366006034 = 1 ∧ iter 165 3294054305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366006034 ↔ P 3294054305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 366006034 = iter 164 3294054305 := by
  decide +kernel
/-- Cell 8 at j = 2482: u = 419 + 2482*512 = 1271203, B = 732213010, arrivals 109/109. -/
theorem cell8_arrivals :
    iter 109 732213010 = 1 ∧ iter 109 6589917089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732213010 ↔ P 6589917089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 123700466. -/
theorem cell8_meet : iter 20 732213010 = iter 20 6589917089 := by
  decide +kernel
/-- Cell 9 at j = 2482: u = 675 + 2482*1024 = 2542243, B = 1464332050, arrivals 148/194. -/
theorem cell9_arrivals :
    iter 148 1464332050 = 1 ∧ iter 194 13178988449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464332050 ↔ P 13178988449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1464332050 = iter 193 13178988449 := by
  decide +kernel
/-- Cell 10 at j = 2482: u = 163 + 2482*2048 = 5083299, B = 2927980306, arrivals 84/111. -/
theorem cell10_arrivals :
    iter 84 2927980306 = 1 ∧ iter 111 26351822753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2927980306 ↔ P 26351822753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2927980306 ≠ iter k 26351822753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2482: u = 1187 + 2482*4096 = 10167459, B = 5856456466, arrivals 169/199. -/
theorem cell11_arrivals :
    iter 169 5856456466 = 1 ∧ iter 199 52708108193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5856456466 ↔ P 52708108193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5856456466 = iter 198 52708108193 := by
  decide +kernel
/-- Cell 12 at j = 2482: u = 7331 + 2482*8192 = 20339875, B = 11715768082, arrivals 113/151. -/
theorem cell12_arrivals :
    iter 113 11715768082 = 1 ∧ iter 151 105441912737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11715768082 ↔ P 105441912737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 150, value 2. -/
theorem cell12_meet : iter 150 11715768082 = iter 150 105441912737 := by
  decide +kernel
/-- Cell 13 at j = 2482: u = 3235 + 2482*16384 = 40668323, B = 23424954130, arrivals 114/114. -/
theorem cell13_arrivals :
    iter 114 23424954130 = 1 ∧ iter 114 210824587169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23424954130 ↔ P 210824587169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 90, value 692. -/
theorem cell13_meet : iter 90 23424954130 = iter 90 210824587169 := by
  decide +kernel
/-- Cell 14 at j = 2482: u = 11427 + 2482*32768 = 81341603, B = 46852763410, arrivals 153/115. -/
theorem cell14_arrivals :
    iter 153 46852763410 = 1 ∧ iter 115 421674870689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46852763410 ↔ P 421674870689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 2. -/
theorem cell14_meet : iter 152 46852763410 = iter 152 421674870689 := by
  decide +kernel
/-- Cell 16 at j = 2482: u = 27811 + 2482*131072 = 325348515, B = 187400744722, arrivals 174/239. -/
theorem cell16_arrivals :
    iter 174 187400744722 = 1 ∧ iter 239 1686606702497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187400744722 ↔ P 1686606702497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 187400744722 ≠ iter k 1686606702497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2482: u = 224419 + 2482*262144 = 650865827, B = 374898716434, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 374898716434 = 1 ∧ iter 213 3374088447905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374898716434 ↔ P 3374088447905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 9578. -/
theorem cell17_meet : iter 133 374898716434 = iter 133 3374088447905 := by
  decide +kernel
/-- Cell 18 at j = 2482: u = 93347 + 2482*524288 = 1301376163, B = 749592669970, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 749592669970 = 1 ∧ iter 157 6746334029729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749592669970 ↔ P 6746334029729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 135, value 533. -/
theorem cell18_meet : iter 135 749592669970 = iter 135 6746334029729 := by
  decide +kernel
/-- Cell 28 at j = 2482: u = 409824419 + 2482*452984832 = 1124718177443, B = 647837670207250, arrivals 200/325. -/
theorem cell28_arrivals :
    iter 200 647837670207250 = 1 ∧ iter 325 5830539031865249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647837670207250 ↔ P 5830539031865249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 647837670207250 ≠ iter k 5830539031865249 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2482: [2, 6, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11441170 ≠ iter k 102970529 ∧
    iter k 183050002 ≠ iter k 1647450017 ∧
    iter k 2927980306 ≠ iter k 26351822753 ∧
    iter k 187400744722 ≠ iter k 1686606702497 ∧
    iter k 647837670207250 ≠ iter k 5830539031865249 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2482
