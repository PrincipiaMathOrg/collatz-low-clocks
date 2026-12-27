set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2553.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2553, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2553 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2553.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2553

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










/-- Cell 0 at j = 2553: u = 0 + 2553*2 = 5106, B = 2941138, arrivals 55/82. -/
theorem cell0_arrivals :
    iter 55 2941138 = 1 ∧ iter 82 26470241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2941138 ↔ P 26470241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2941138 ≠ iter k 26470241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2553: u = 1 + 2553*4 = 10213, B = 5882770, arrivals 121/140. -/
theorem cell1_arrivals :
    iter 121 5882770 = 1 ∧ iter 140 52944929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5882770 ↔ P 52944929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5882770 ≠ iter k 52944929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2553: u = 7 + 2553*8 = 20431, B = 11768338, arrivals 122/103. -/
theorem cell2_arrivals :
    iter 122 11768338 = 1 ∧ iter 103 105915041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11768338 ↔ P 105915041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11768338 ≠ iter k 105915041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2553: u = 11 + 2553*16 = 40859, B = 23534866, arrivals 169/169. -/
theorem cell3_arrivals :
    iter 169 23534866 = 1 ∧ iter 169 211813793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23534866 ↔ P 211813793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 78, value 230060. -/
theorem cell3_meet : iter 78 23534866 = iter 78 211813793 := by
  decide +kernel
/-- Cell 4 at j = 2553: u = 19 + 2553*32 = 81715, B = 47067922, arrivals 105/105. -/
theorem cell4_arrivals :
    iter 105 47067922 = 1 ∧ iter 105 423611297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47067922 ↔ P 423611297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 10063847. -/
theorem cell4_meet : iter 26 47067922 = iter 26 423611297 := by
  decide +kernel
/-- Cell 5 at j = 2553: u = 3 + 2553*64 = 163395, B = 94115602, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 94115602 = 1 ∧ iter 106 847040417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94115602 ↔ P 847040417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2515421. -/
theorem cell5_meet : iter 29 94115602 = iter 29 847040417 := by
  decide +kernel
/-- Cell 6 at j = 2553: u = 99 + 2553*128 = 326883, B = 188284690, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 188284690 = 1 ∧ iter 72 1694562209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188284690 ↔ P 1694562209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 21205946. -/
theorem cell6_meet : iter 19 188284690 = iter 19 1694562209 := by
  decide +kernel
/-- Cell 7 at j = 2553: u = 35 + 2553*256 = 653603, B = 376475410, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 376475410 = 1 ∧ iter 73 3388278689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376475410 ↔ P 3388278689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 56535077. -/
theorem cell7_meet : iter 17 376475410 = iter 17 3388278689 := by
  decide +kernel
/-- Cell 8 at j = 2553: u = 419 + 2553*512 = 1307555, B = 753151762, arrivals 334/136. -/
theorem cell8_arrivals :
    iter 334 753151762 = 1 ∧ iter 136 6778365857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753151762 ↔ P 6778365857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 333, value 2. -/
theorem cell8_meet : iter 333 753151762 = iter 333 6778365857 := by
  decide +kernel
/-- Cell 9 at j = 2553: u = 675 + 2553*1024 = 2614947, B = 1506209554, arrivals 175/110. -/
theorem cell9_arrivals :
    iter 175 1506209554 = 1 ∧ iter 110 13555885985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1506209554 ↔ P 13555885985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1506209554 ≠ iter k 13555885985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2553: u = 163 + 2553*2048 = 5228707, B = 3011735314, arrivals 111/214. -/
theorem cell10_arrivals :
    iter 111 3011735314 = 1 ∧ iter 214 27105617825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3011735314 ↔ P 27105617825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3011735314 ≠ iter k 27105617825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2553: u = 1187 + 2553*4096 = 10458275, B = 6023966482, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 6023966482 = 1 ∧ iter 112 54215698337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6023966482 ↔ P 54215698337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 95408642. -/
theorem cell11_meet : iter 25 6023966482 = iter 25 54215698337 := by
  decide +kernel
/-- Cell 12 at j = 2553: u = 7331 + 2553*8192 = 20921507, B = 12050788114, arrivals 140/208. -/
theorem cell12_arrivals :
    iter 140 12050788114 = 1 ∧ iter 208 108457093025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12050788114 ↔ P 108457093025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 12050788114 = iter 207 108457093025 := by
  decide +kernel
/-- Cell 13 at j = 2553: u = 3235 + 2553*16384 = 41831587, B = 24094994194, arrivals 114/217. -/
theorem cell13_arrivals :
    iter 114 24094994194 = 1 ∧ iter 217 216854947745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24094994194 ↔ P 216854947745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24094994194 ≠ iter k 216854947745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2553: u = 11427 + 2553*32768 = 83668131, B = 48192843538, arrivals 180/218. -/
theorem cell14_arrivals :
    iter 180 48192843538 = 1 ∧ iter 218 433735591841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48192843538 ↔ P 433735591841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 48192843538 = iter 217 433735591841 := by
  decide +kernel
/-- Cell 16 at j = 2553: u = 27811 + 2553*131072 = 334654627, B = 192761065234, arrivals 117/182. -/
theorem cell16_arrivals :
    iter 117 192761065234 = 1 ∧ iter 182 1734849587105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192761065234 ↔ P 1734849587105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 192761065234 ≠ iter k 1734849587105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2553: u = 224419 + 2553*262144 = 669478051, B = 385619357458, arrivals 145/183. -/
theorem cell17_arrivals :
    iter 145 385619357458 = 1 ∧ iter 183 3470574217121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385619357458 ↔ P 3470574217121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 385619357458 = iter 182 3470574217121 := by
  decide +kernel
/-- Cell 18 at j = 2553: u = 93347 + 2553*524288 = 1338600611, B = 771033952018, arrivals 119/184. -/
theorem cell18_arrivals :
    iter 119 771033952018 = 1 ∧ iter 184 6939305568161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771033952018 ↔ P 6939305568161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 771033952018 ≠ iter k 6939305568161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2553: u = 409824419 + 2553*452984832 = 1156880100515, B = 666362937896722, arrivals 127/162. -/
theorem cell28_arrivals :
    iter 127 666362937896722 = 1 ∧ iter 162 5997266441070497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 666362937896722 ↔ P 5997266441070497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 666362937896722 ≠ iter k 5997266441070497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2553: [0, 1, 2, 9, 10, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2941138 ≠ iter k 26470241 ∧
    iter k 5882770 ≠ iter k 52944929 ∧
    iter k 11768338 ≠ iter k 105915041 ∧
    iter k 1506209554 ≠ iter k 13555885985 ∧
    iter k 3011735314 ≠ iter k 27105617825 ∧
    iter k 24094994194 ≠ iter k 216854947745 ∧
    iter k 192761065234 ≠ iter k 1734849587105 ∧
    iter k 771033952018 ≠ iter k 6939305568161 ∧
    iter k 666362937896722 ≠ iter k 5997266441070497 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2553
