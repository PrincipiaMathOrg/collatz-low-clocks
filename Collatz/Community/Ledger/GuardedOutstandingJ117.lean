set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 117.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 117, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 117 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 117.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ117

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










/-- Cell 0 at j = 117: u = 0 + 117*2 = 234, B = 134866, arrivals 49/76. -/
theorem cell0_arrivals :
    iter 49 134866 = 1 ∧ iter 76 1213793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134866 ↔ P 1213793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 134866 ≠ iter k 1213793 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 117: u = 1 + 117*4 = 469, B = 270226, arrivals 126/80. -/
theorem cell1_arrivals :
    iter 126 270226 = 1 ∧ iter 80 2432033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270226 ↔ P 2432033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 270226 = iter 125 2432033 := by
  decide +kernel
/-- Cell 2 at j = 117: u = 7 + 117*8 = 943, B = 543250, arrivals 46/135. -/
theorem cell2_arrivals :
    iter 46 543250 = 1 ∧ iter 135 4889249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543250 ↔ P 4889249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 543250 ≠ iter k 4889249 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 117: u = 11 + 117*16 = 1883, B = 1084690, arrivals 174/147. -/
theorem cell3_arrivals :
    iter 174 1084690 = 1 ∧ iter 147 9762209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084690 ↔ P 9762209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1084690 ≠ iter k 9762209 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 117: u = 19 + 117*32 = 3763, B = 2167570, arrivals 175/102. -/
theorem cell4_arrivals :
    iter 175 2167570 = 1 ∧ iter 102 19508129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2167570 ↔ P 19508129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2167570 ≠ iter k 19508129 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 117: u = 3 + 117*64 = 7491, B = 4314898, arrivals 176/81. -/
theorem cell5_arrivals :
    iter 176 4314898 = 1 ∧ iter 81 38834081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4314898 ↔ P 38834081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4314898 ≠ iter k 38834081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 117: u = 99 + 117*128 = 15075, B = 8683282, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 8683282 = 1 ∧ iter 104 78149537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8683282 ↔ P 78149537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 37217. -/
theorem cell6_meet : iter 57 8683282 = iter 57 78149537 := by
  decide +kernel
/-- Cell 7 at j = 117: u = 35 + 117*256 = 29987, B = 17272594, arrivals 86/75. -/
theorem cell7_arrivals :
    iter 86 17272594 = 1 ∧ iter 75 155453345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17272594 ↔ P 155453345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 17272594 ≠ iter k 155453345 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 117: u = 419 + 117*512 = 60323, B = 34746130, arrivals 122/152. -/
theorem cell8_arrivals :
    iter 122 34746130 = 1 ∧ iter 152 312715169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34746130 ↔ P 312715169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 34746130 = iter 151 312715169 := by
  decide +kernel
/-- Cell 9 at j = 117: u = 675 + 117*1024 = 120483, B = 69398290, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 69398290 = 1 ∧ iter 104 624584609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69398290 ↔ P 624584609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 7419215. -/
theorem cell9_meet : iter 27 69398290 = iter 27 624584609 := by
  decide +kernel
/-- Cell 10 at j = 117: u = 163 + 117*2048 = 239779, B = 138112786, arrivals 181/154. -/
theorem cell10_arrivals :
    iter 181 138112786 = 1 ∧ iter 154 1243015073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138112786 ↔ P 1243015073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 138112786 ≠ iter k 1243015073 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 117: u = 1187 + 117*4096 = 480419, B = 276721426, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 276721426 = 1 ∧ iter 136 2490492833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276721426 ↔ P 2490492833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 4680227. -/
theorem cell11_meet : iter 36 276721426 = iter 36 2490492833 := by
  decide +kernel
/-- Cell 12 at j = 117: u = 7331 + 117*8192 = 965795, B = 556298002, arrivals 126/137. -/
theorem cell12_arrivals :
    iter 126 556298002 = 1 ∧ iter 137 5006682017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556298002 ↔ P 5006682017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 556298002 ≠ iter k 5006682017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 117: u = 3235 + 117*16384 = 1920163, B = 1106013970, arrivals 89/184. -/
theorem cell13_arrivals :
    iter 89 1106013970 = 1 ∧ iter 184 9954125729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106013970 ↔ P 9954125729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1106013970 ≠ iter k 9954125729 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 117: u = 11427 + 117*32768 = 3845283, B = 2214883090, arrivals 193/193. -/
theorem cell14_arrivals :
    iter 193 2214883090 = 1 ∧ iter 193 19933947809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2214883090 ↔ P 19933947809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 1040573. -/
theorem cell14_meet : iter 38 2214883090 = iter 38 19933947809 := by
  decide +kernel
/-- Cell 16 at j = 117: u = 27811 + 117*131072 = 15363235, B = 8849223442, arrivals 103/144. -/
theorem cell16_arrivals :
    iter 103 8849223442 = 1 ∧ iter 144 79643010977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8849223442 ↔ P 79643010977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8849223442 ≠ iter k 79643010977 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 117: u = 224419 + 117*262144 = 30895267, B = 17795673874, arrivals 169/145. -/
theorem cell17_arrivals :
    iter 169 17795673874 = 1 ∧ iter 145 160161064865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17795673874 ↔ P 160161064865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 17795673874 = iter 168 160161064865 := by
  decide +kernel
/-- Cell 18 at j = 117: u = 93347 + 117*524288 = 61435043, B = 35386584850, arrivals 208/235. -/
theorem cell18_arrivals :
    iter 208 35386584850 = 1 ∧ iter 235 318479263649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35386584850 ↔ P 318479263649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 35386584850 ≠ iter k 318479263649 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 117: u = 409824419 + 117*452984832 = 53409049763, B = 30763612663570, arrivals 164/248. -/
theorem cell28_arrivals :
    iter 164 30763612663570 = 1 ∧ iter 248 276872513972129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30763612663570 ↔ P 276872513972129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 30763612663570 = iter 247 276872513972129 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 117: [0, 2, 3, 4, 5, 7, 10, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 134866 ≠ iter k 1213793 ∧
    iter k 543250 ≠ iter k 4889249 ∧
    iter k 1084690 ≠ iter k 9762209 ∧
    iter k 2167570 ≠ iter k 19508129 ∧
    iter k 4314898 ≠ iter k 38834081 ∧
    iter k 17272594 ≠ iter k 155453345 ∧
    iter k 138112786 ≠ iter k 1243015073 ∧
    iter k 556298002 ≠ iter k 5006682017 ∧
    iter k 1106013970 ≠ iter k 9954125729 ∧
    iter k 8849223442 ≠ iter k 79643010977 ∧
    iter k 35386584850 ≠ iter k 318479263649 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ117
