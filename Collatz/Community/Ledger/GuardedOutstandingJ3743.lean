set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3743.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3743, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3743 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3743.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3743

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










/-- Cell 0 at j = 3743: u = 0 + 3743*2 = 7486, B = 4312018, arrivals 203/149. -/
theorem cell0_arrivals :
    iter 203 4312018 = 1 ∧ iter 149 38808161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4312018 ↔ P 38808161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4312018 = iter 202 38808161 := by
  decide +kernel
/-- Cell 1 at j = 3743: u = 1 + 3743*4 = 14973, B = 8624530, arrivals 139/85. -/
theorem cell1_arrivals :
    iter 139 8624530 = 1 ∧ iter 85 77620769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8624530 ↔ P 77620769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8624530 = iter 138 77620769 := by
  decide +kernel
/-- Cell 2 at j = 3743: u = 7 + 3743*8 = 29951, B = 17251858, arrivals 159/121. -/
theorem cell2_arrivals :
    iter 159 17251858 = 1 ∧ iter 121 155266721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17251858 ↔ P 155266721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17251858 = iter 158 155266721 := by
  decide +kernel
/-- Cell 3 at j = 3743: u = 11 + 3743*16 = 59899, B = 34501906, arrivals 141/84. -/
theorem cell3_arrivals :
    iter 141 34501906 = 1 ∧ iter 84 310517153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34501906 ↔ P 310517153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34501906 ≠ iter k 310517153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3743: u = 19 + 3743*32 = 119795, B = 69002002, arrivals 88/207. -/
theorem cell4_arrivals :
    iter 88 69002002 = 1 ∧ iter 207 621018017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69002002 ↔ P 621018017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69002002 ≠ iter k 621018017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3743: u = 3 + 3743*64 = 239555, B = 137983762, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 137983762 = 1 ∧ iter 162 1241853857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137983762 ↔ P 1241853857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 44, value 82046. -/
theorem cell5_meet : iter 44 137983762 = iter 44 1241853857 := by
  decide +kernel
/-- Cell 6 at j = 3743: u = 99 + 3743*128 = 479203, B = 276021010, arrivals 90/144. -/
theorem cell6_arrivals :
    iter 90 276021010 = 1 ∧ iter 144 2484189089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276021010 ↔ P 2484189089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 276021010 = iter 143 2484189089 := by
  decide +kernel
/-- Cell 7 at j = 3743: u = 35 + 3743*256 = 958243, B = 551948050, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 551948050 = 1 ∧ iter 88 4967532449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551948050 ↔ P 4967532449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 124328540. -/
theorem cell7_meet : iter 18 551948050 = iter 18 4967532449 := by
  decide +kernel
/-- Cell 8 at j = 3743: u = 419 + 3743*512 = 1916835, B = 1104097042, arrivals 203/211. -/
theorem cell8_arrivals :
    iter 203 1104097042 = 1 ∧ iter 211 9936873377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1104097042 ↔ P 9936873377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 1104097042 = iter 210 9936873377 := by
  decide +kernel
/-- Cell 9 at j = 3743: u = 675 + 3743*1024 = 3833507, B = 2208100114, arrivals 93/93. -/
theorem cell9_arrivals :
    iter 93 2208100114 = 1 ∧ iter 93 19872901025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2208100114 ↔ P 19872901025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 2074772. -/
theorem cell9_meet : iter 37 2208100114 = iter 37 19872901025 := by
  decide +kernel
/-- Cell 10 at j = 3743: u = 163 + 3743*2048 = 7665827, B = 4415516434, arrivals 167/143. -/
theorem cell10_arrivals :
    iter 167 4415516434 = 1 ∧ iter 143 39739647905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4415516434 ↔ P 39739647905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4415516434 = iter 166 39739647905 := by
  decide +kernel
/-- Cell 11 at j = 3743: u = 1187 + 3743*4096 = 15332515, B = 8831528722, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 8831528722 = 1 ∧ iter 144 79483758497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8831528722 ↔ P 79483758497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 15157766. -/
theorem cell11_meet : iter 71 8831528722 = iter 71 79483758497 := by
  decide +kernel
/-- Cell 12 at j = 3743: u = 7331 + 3743*8192 = 30669987, B = 17665912594, arrivals 131/145. -/
theorem cell12_arrivals :
    iter 131 17665912594 = 1 ∧ iter 145 158993213345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17665912594 ↔ P 158993213345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 17665912594 = iter 144 158993213345 := by
  decide +kernel
/-- Cell 13 at j = 3743: u = 3235 + 3743*16384 = 61328547, B = 35325243154, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 35325243154 = 1 ∧ iter 132 317927188385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35325243154 ↔ P 317927188385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 7476689. -/
theorem cell13_meet : iter 55 35325243154 = iter 55 317927188385 := by
  decide +kernel
/-- Cell 14 at j = 3743: u = 11427 + 3743*32768 = 122662051, B = 70653341458, arrivals 247/209. -/
theorem cell14_arrivals :
    iter 247 70653341458 = 1 ∧ iter 209 635880073121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70653341458 ↔ P 635880073121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 70653341458 = iter 246 635880073121 := by
  decide +kernel
/-- Cell 16 at j = 3743: u = 27811 + 3743*131072 = 490630307, B = 282603056914, arrivals 173/165. -/
theorem cell16_arrivals :
    iter 173 282603056914 = 1 ∧ iter 165 2543427512225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282603056914 ↔ P 2543427512225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 282603056914 = iter 172 2543427512225 := by
  decide +kernel
/-- Cell 17 at j = 3743: u = 224419 + 3743*262144 = 981429411, B = 565303340818, arrivals 150/212. -/
theorem cell17_arrivals :
    iter 150 565303340818 = 1 ∧ iter 212 5087730067361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565303340818 ↔ P 5087730067361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 211, value 2. -/
theorem cell17_meet : iter 211 565303340818 = iter 211 5087730067361 := by
  decide +kernel
/-- Cell 18 at j = 3743: u = 93347 + 3743*524288 = 1962503331, B = 1130401918738, arrivals 102/167. -/
theorem cell18_arrivals :
    iter 102 1130401918738 = 1 ∧ iter 167 10173617268641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130401918738 ↔ P 10173617268641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1130401918738 ≠ iter k 10173617268641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3743: u = 409824419 + 3743*452984832 = 1695932050595, B = 976856861142802, arrivals 245/240. -/
theorem cell28_arrivals :
    iter 245 976856861142802 = 1 ∧ iter 240 8791711750285217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976856861142802 ↔ P 8791711750285217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 976856861142802 ≠ iter k 8791711750285217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3743: [3, 4, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 34501906 ≠ iter k 310517153 ∧
    iter k 69002002 ≠ iter k 621018017 ∧
    iter k 1130401918738 ≠ iter k 10173617268641 ∧
    iter k 976856861142802 ≠ iter k 8791711750285217 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3743
