set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1913.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1913, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1913 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1913.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1913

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










/-- Cell 0 at j = 1913: u = 0 + 1913*2 = 3826, B = 2203858, arrivals 80/118. -/
theorem cell0_arrivals :
    iter 80 2203858 = 1 ∧ iter 118 19834721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203858 ↔ P 19834721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2203858 = iter 117 19834721 := by
  decide +kernel
/-- Cell 1 at j = 1913: u = 1 + 1913*4 = 7653, B = 4408210, arrivals 81/119. -/
theorem cell1_arrivals :
    iter 81 4408210 = 1 ∧ iter 119 39673889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4408210 ↔ P 39673889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 118, value 2. -/
theorem cell1_meet : iter 118 4408210 = iter 118 39673889 := by
  decide +kernel
/-- Cell 2 at j = 1913: u = 7 + 1913*8 = 15311, B = 8819218, arrivals 82/104. -/
theorem cell2_arrivals :
    iter 82 8819218 = 1 ∧ iter 104 79372961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8819218 ↔ P 79372961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 8819218 = iter 103 79372961 := by
  decide +kernel
/-- Cell 3 at j = 1913: u = 11 + 1913*16 = 30619, B = 17636626, arrivals 178/113. -/
theorem cell3_arrivals :
    iter 178 17636626 = 1 ∧ iter 113 158729633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17636626 ↔ P 158729633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17636626 ≠ iter k 158729633 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1913: u = 19 + 1913*32 = 61235, B = 35271442, arrivals 106/84. -/
theorem cell4_arrivals :
    iter 106 35271442 = 1 ∧ iter 84 317442977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35271442 ↔ P 317442977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 105, value 2. -/
theorem cell4_meet : iter 105 35271442 = iter 105 317442977 := by
  decide +kernel
/-- Cell 5 at j = 1913: u = 3 + 1913*64 = 122435, B = 70522642, arrivals 104/142. -/
theorem cell5_arrivals :
    iter 104 70522642 = 1 ∧ iter 142 634703777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70522642 ↔ P 634703777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 70522642 = iter 141 634703777 := by
  decide +kernel
/-- Cell 6 at j = 1913: u = 99 + 1913*128 = 244963, B = 141098770, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 141098770 = 1 ∧ iter 124 1269888929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141098770 ↔ P 1269888929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 15891536. -/
theorem cell6_meet : iter 19 141098770 = iter 19 1269888929 := by
  decide +kernel
/-- Cell 7 at j = 1913: u = 35 + 1913*256 = 489763, B = 282103570, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 282103570 = 1 ∧ iter 152 2538932129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282103570 ↔ P 2538932129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 42363317. -/
theorem cell7_meet : iter 17 282103570 = iter 17 2538932129 := by
  decide +kernel
/-- Cell 8 at j = 1913: u = 419 + 1913*512 = 979875, B = 564408082, arrivals 110/118. -/
theorem cell8_arrivals :
    iter 110 564408082 = 1 ∧ iter 118 5079672737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564408082 ↔ P 5079672737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 117, value 2. -/
theorem cell8_meet : iter 117 564408082 = iter 117 5079672737 := by
  decide +kernel
/-- Cell 9 at j = 1913: u = 675 + 1913*1024 = 1959587, B = 1128722194, arrivals 184/184. -/
theorem cell9_arrivals :
    iter 184 1128722194 = 1 ∧ iter 184 10158499745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128722194 ↔ P 10158499745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 5027879. -/
theorem cell9_meet : iter 30 1128722194 = iter 30 10158499745 := by
  decide +kernel
/-- Cell 10 at j = 1913: u = 163 + 1913*2048 = 3917987, B = 2256760594, arrivals 139/250. -/
theorem cell10_arrivals :
    iter 139 2256760594 = 1 ∧ iter 250 20310845345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2256760594 ↔ P 20310845345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2256760594 ≠ iter k 20310845345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1913: u = 1187 + 1913*4096 = 7836835, B = 4514017042, arrivals 167/167. -/
theorem cell11_arrivals :
    iter 167 4514017042 = 1 ∧ iter 167 40626153377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4514017042 ↔ P 40626153377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 71493797. -/
theorem cell11_meet : iter 25 4514017042 = iter 25 40626153377 := by
  decide +kernel
/-- Cell 12 at j = 1913: u = 7331 + 1913*8192 = 15678627, B = 9030889234, arrivals 114/214. -/
theorem cell12_arrivals :
    iter 114 9030889234 = 1 ∧ iter 214 81278003105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9030889234 ↔ P 81278003105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 9030889234 = iter 213 81278003105 := by
  decide +kernel
/-- Cell 13 at j = 1913: u = 3235 + 1913*16384 = 31345827, B = 18055196434, arrivals 123/161. -/
theorem cell13_arrivals :
    iter 123 18055196434 = 1 ∧ iter 161 162496767905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18055196434 ↔ P 162496767905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 160, value 2. -/
theorem cell13_meet : iter 160 18055196434 = iter 160 162496767905 := by
  decide +kernel
/-- Cell 14 at j = 1913: u = 11427 + 1913*32768 = 62696611, B = 36113248018, arrivals 113/254. -/
theorem cell14_arrivals :
    iter 113 36113248018 = 1 ∧ iter 254 325019232161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36113248018 ↔ P 325019232161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36113248018 ≠ iter k 325019232161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1913: u = 27811 + 1913*131072 = 250768547, B = 144442683154, arrivals 115/115. -/
theorem cell16_arrivals :
    iter 115 144442683154 = 1 ∧ iter 115 1299984148385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144442683154 ↔ P 1299984148385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 107236343. -/
theorem cell16_meet : iter 31 144442683154 = iter 31 1299984148385 := by
  decide +kernel
/-- Cell 17 at j = 1913: u = 224419 + 1913*262144 = 501705891, B = 288982593298, arrivals 119/181. -/
theorem cell17_arrivals :
    iter 119 288982593298 = 1 ∧ iter 181 2600843339681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288982593298 ↔ P 2600843339681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 288982593298 = iter 180 2600843339681 := by
  decide +kernel
/-- Cell 18 at j = 1913: u = 93347 + 1913*524288 = 1003056291, B = 577760423698, arrivals 228/201. -/
theorem cell18_arrivals :
    iter 228 577760423698 = 1 ∧ iter 201 5199843813281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577760423698 ↔ P 5199843813281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 577760423698 ≠ iter k 5199843813281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1913: u = 409824419 + 1913*452984832 = 866969808035, B = 499374609428242, arrivals 225/187. -/
theorem cell28_arrivals :
    iter 225 499374609428242 = 1 ∧ iter 187 4494371484854177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499374609428242 ↔ P 4494371484854177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 499374609428242 = iter 224 4494371484854177 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1913: [3, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17636626 ≠ iter k 158729633 ∧
    iter k 2256760594 ≠ iter k 20310845345 ∧
    iter k 36113248018 ≠ iter k 325019232161 ∧
    iter k 577760423698 ≠ iter k 5199843813281 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1913
