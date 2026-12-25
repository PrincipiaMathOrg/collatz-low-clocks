set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1303.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1303, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1303 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1303.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1303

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










/-- Cell 0 at j = 1303: u = 0 + 1303*2 = 2606, B = 1501138, arrivals 100/108. -/
theorem cell0_arrivals :
    iter 100 1501138 = 1 ∧ iter 108 13510241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1501138 ↔ P 13510241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 1501138 = iter 107 13510241 := by
  decide +kernel
/-- Cell 1 at j = 1303: u = 1 + 1303*4 = 5213, B = 3002770, arrivals 166/161. -/
theorem cell1_arrivals :
    iter 166 3002770 = 1 ∧ iter 161 27024929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3002770 ↔ P 27024929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3002770 ≠ iter k 27024929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1303: u = 7 + 1303*8 = 10431, B = 6008338, arrivals 167/167. -/
theorem cell2_arrivals :
    iter 167 6008338 = 1 ∧ iter 167 54075041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6008338 ↔ P 54075041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 22, value 2283869. -/
theorem cell2_meet : iter 22 6008338 = iter 22 54075041 := by
  decide +kernel
/-- Cell 3 at j = 1303: u = 11 + 1303*16 = 20859, B = 12014866, arrivals 206/130. -/
theorem cell3_arrivals :
    iter 206 12014866 = 1 ∧ iter 130 108133793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12014866 ↔ P 108133793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 12014866 = iter 205 108133793 := by
  decide +kernel
/-- Cell 4 at j = 1303: u = 19 + 1303*32 = 41715, B = 24027922, arrivals 169/112. -/
theorem cell4_arrivals :
    iter 169 24027922 = 1 ∧ iter 112 216251297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24027922 ↔ P 216251297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24027922 ≠ iter k 216251297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1303: u = 3 + 1303*64 = 83395, B = 48035602, arrivals 197/113. -/
theorem cell5_arrivals :
    iter 197 48035602 = 1 ∧ iter 113 432320417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48035602 ↔ P 432320417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 48035602 = iter 196 432320417 := by
  decide +kernel
/-- Cell 6 at j = 1303: u = 99 + 1303*128 = 166883, B = 96124690, arrivals 152/190. -/
theorem cell6_arrivals :
    iter 152 96124690 = 1 ∧ iter 190 865122209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96124690 ↔ P 865122209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 96124690 = iter 189 865122209 := by
  decide +kernel
/-- Cell 7 at j = 1303: u = 35 + 1303*256 = 333603, B = 192155410, arrivals 199/107. -/
theorem cell7_arrivals :
    iter 199 192155410 = 1 ∧ iter 107 1729398689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192155410 ↔ P 1729398689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 198, value 2. -/
theorem cell7_meet : iter 198 192155410 = iter 198 1729398689 := by
  decide +kernel
/-- Cell 8 at j = 1303: u = 419 + 1303*512 = 667555, B = 384511762, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 384511762 = 1 ∧ iter 116 3460605857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384511762 ↔ P 3460605857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 2569205. -/
theorem cell8_meet : iter 31 384511762 = iter 31 3460605857 := by
  decide +kernel
/-- Cell 9 at j = 1303: u = 675 + 1303*1024 = 1334947, B = 768929554, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 768929554 = 1 ∧ iter 174 6920365985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768929554 ↔ P 6920365985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 1712594. -/
theorem cell9_meet : iter 31 768929554 = iter 31 6920365985 := by
  decide +kernel
/-- Cell 10 at j = 1303: u = 163 + 1303*2048 = 2668707, B = 1537175314, arrivals 75/75. -/
theorem cell10_arrivals :
    iter 75 1537175314 = 1 ∧ iter 75 13834577825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1537175314 ↔ P 13834577825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 203114. -/
theorem cell10_meet : iter 43 1537175314 = iter 43 13834577825 := by
  decide +kernel
/-- Cell 11 at j = 1303: u = 1187 + 1303*4096 = 5338275, B = 3074846482, arrivals 176/171. -/
theorem cell11_arrivals :
    iter 176 3074846482 = 1 ∧ iter 171 27673618337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3074846482 ↔ P 27673618337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3074846482 ≠ iter k 27673618337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1303: u = 7331 + 1303*8192 = 10681507, B = 6152548114, arrivals 204/204. -/
theorem cell12_arrivals :
    iter 204 6152548114 = 1 ∧ iter 204 55372933025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6152548114 ↔ P 55372933025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 3827. -/
theorem cell12_meet : iter 149 6152548114 = iter 149 55372933025 := by
  decide +kernel
/-- Cell 13 at j = 1303: u = 3235 + 1303*16384 = 21351587, B = 12298514194, arrivals 121/189. -/
theorem cell13_arrivals :
    iter 121 12298514194 = 1 ∧ iter 189 110686627745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12298514194 ↔ P 110686627745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 12298514194 = iter 188 110686627745 := by
  decide +kernel
/-- Cell 14 at j = 1303: u = 11427 + 1303*32768 = 42708131, B = 24599883538, arrivals 79/160. -/
theorem cell14_arrivals :
    iter 79 24599883538 = 1 ∧ iter 160 221398951841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24599883538 ↔ P 221398951841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 24599883538 ≠ iter k 221398951841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1303: u = 27811 + 1303*131072 = 170814627, B = 98389225234, arrivals 108/192. -/
theorem cell16_arrivals :
    iter 108 98389225234 = 1 ∧ iter 192 885503027105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98389225234 ↔ P 885503027105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 98389225234 = iter 191 885503027105 := by
  decide +kernel
/-- Cell 17 at j = 1303: u = 224419 + 1303*262144 = 341798051, B = 196875677458, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 196875677458 = 1 ∧ iter 182 1771881097121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196875677458 ↔ P 1771881097121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 776. -/
theorem cell17_meet : iter 104 196875677458 = iter 104 1771881097121 := by
  decide +kernel
/-- Cell 18 at j = 1303: u = 93347 + 1303*524288 = 683240611, B = 393546592018, arrivals 183/221. -/
theorem cell18_arrivals :
    iter 183 393546592018 = 1 ∧ iter 221 3541919328161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393546592018 ↔ P 3541919328161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 393546592018 = iter 220 3541919328161 := by
  decide +kernel
/-- Cell 28 at j = 1303: u = 409824419 + 1303*452984832 = 590649060515, B = 340213858856722, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 340213858856722 = 1 ∧ iter 150 3061924729710497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340213858856722 ↔ P 3061924729710497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 53278530914. -/
theorem cell28_meet : iter 38 340213858856722 = iter 38 3061924729710497 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1303: [1, 4, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3002770 ≠ iter k 27024929 ∧
    iter k 24027922 ≠ iter k 216251297 ∧
    iter k 3074846482 ≠ iter k 27673618337 ∧
    iter k 24599883538 ≠ iter k 221398951841 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1303
