set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3899.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3899, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3899 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3899.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3899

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










/-- Cell 0 at j = 3899: u = 0 + 3899*2 = 7798, B = 4491730, arrivals 146/165. -/
theorem cell0_arrivals :
    iter 146 4491730 = 1 ∧ iter 165 40425569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4491730 ↔ P 40425569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4491730 ≠ iter k 40425569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3899: u = 1 + 3899*4 = 15597, B = 8983954, arrivals 147/93. -/
theorem cell1_arrivals :
    iter 147 8983954 = 1 ∧ iter 93 80855585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8983954 ↔ P 80855585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 8983954 = iter 146 80855585 := by
  decide +kernel
/-- Cell 2 at j = 3899: u = 7 + 3899*8 = 31199, B = 17970706, arrivals 148/110. -/
theorem cell2_arrivals :
    iter 148 17970706 = 1 ∧ iter 110 161736353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17970706 ↔ P 161736353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 17970706 = iter 147 161736353 := by
  decide +kernel
/-- Cell 3 at j = 3899: u = 11 + 3899*16 = 62395, B = 35939602, arrivals 95/149. -/
theorem cell3_arrivals :
    iter 95 35939602 = 1 ∧ iter 149 323456417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35939602 ↔ P 323456417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 35939602 = iter 148 323456417 := by
  decide +kernel
/-- Cell 4 at j = 3899: u = 19 + 3899*32 = 124787, B = 71877394, arrivals 150/169. -/
theorem cell4_arrivals :
    iter 150 71877394 = 1 ∧ iter 169 646896545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71877394 ↔ P 646896545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71877394 ≠ iter k 646896545 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3899: u = 3 + 3899*64 = 249539, B = 143734546, arrivals 105/113. -/
theorem cell5_arrivals :
    iter 105 143734546 = 1 ∧ iter 113 1293610913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143734546 ↔ P 1293610913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 143734546 = iter 112 1293610913 := by
  decide +kernel
/-- Cell 6 at j = 3899: u = 99 + 3899*128 = 499171, B = 287522578, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 287522578 = 1 ∧ iter 98 2587703201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287522578 ↔ P 2587703201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 56, value 7393880. -/
theorem cell6_meet : iter 56 287522578 = iter 56 2587703201 := by
  decide +kernel
/-- Cell 7 at j = 3899: u = 35 + 3899*256 = 998179, B = 574951186, arrivals 172/115. -/
theorem cell7_arrivals :
    iter 172 574951186 = 1 ∧ iter 115 5174560673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574951186 ↔ P 5174560673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 574951186 ≠ iter k 5174560673 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3899: u = 419 + 3899*512 = 1996707, B = 1150103314, arrivals 184/192. -/
theorem cell8_arrivals :
    iter 184 1150103314 = 1 ∧ iter 192 10350929825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150103314 ↔ P 10350929825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 191, value 2. -/
theorem cell8_meet : iter 191 1150103314 = iter 191 10350929825 := by
  decide +kernel
/-- Cell 9 at j = 3899: u = 675 + 3899*1024 = 3993251, B = 2300112658, arrivals 85/85. -/
theorem cell9_arrivals :
    iter 85 2300112658 = 1 ∧ iter 85 20701013921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2300112658 ↔ P 20701013921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 2561456. -/
theorem cell9_meet : iter 32 2300112658 = iter 32 20701013921 := by
  decide +kernel
/-- Cell 10 at j = 3899: u = 163 + 3899*2048 = 7985315, B = 4599541522, arrivals 102/110. -/
theorem cell10_arrivals :
    iter 102 4599541522 = 1 ∧ iter 110 41395873697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4599541522 ↔ P 41395873697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 2. -/
theorem cell10_meet : iter 109 4599541522 = iter 109 41395873697 := by
  decide +kernel
/-- Cell 11 at j = 3899: u = 1187 + 3899*4096 = 15971491, B = 9199578898, arrivals 103/187. -/
theorem cell11_arrivals :
    iter 103 9199578898 = 1 ∧ iter 187 82796210081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9199578898 ↔ P 82796210081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 9199578898 = iter 186 82796210081 := by
  decide +kernel
/-- Cell 12 at j = 3899: u = 7331 + 3899*8192 = 31947939, B = 18402012946, arrivals 104/188. -/
theorem cell12_arrivals :
    iter 104 18402012946 = 1 ∧ iter 188 165618116513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18402012946 ↔ P 165618116513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 187, value 2. -/
theorem cell12_meet : iter 187 18402012946 = iter 187 165618116513 := by
  decide +kernel
/-- Cell 13 at j = 3899: u = 3235 + 3899*16384 = 63884451, B = 36797443858, arrivals 178/189. -/
theorem cell13_arrivals :
    iter 178 36797443858 = 1 ∧ iter 189 331176994721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36797443858 ↔ P 331176994721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36797443858 ≠ iter k 331176994721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3899: u = 11427 + 3899*32768 = 127773859, B = 73597742866, arrivals 179/179. -/
theorem cell14_arrivals :
    iter 179 73597742866 = 1 ∧ iter 179 662379685793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73597742866 ↔ P 662379685793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 85, value 50584079. -/
theorem cell14_meet : iter 85 73597742866 = iter 85 662379685793 := by
  decide +kernel
/-- Cell 16 at j = 3899: u = 27811 + 3899*131072 = 511077539, B = 294380662546, arrivals 227/227. -/
theorem cell16_arrivals :
    iter 227 294380662546 = 1 ∧ iter 227 2649425962913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294380662546 ↔ P 2649425962913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 582806594. -/
theorem cell16_meet : iter 28 294380662546 = iter 28 2649425962913 := by
  decide +kernel
/-- Cell 17 at j = 3899: u = 224419 + 3899*262144 = 1022323875, B = 588858552082, arrivals 201/201. -/
theorem cell17_arrivals :
    iter 201 588858552082 = 1 ∧ iter 201 5299726968737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588858552082 ↔ P 5299726968737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 118, value 25040. -/
theorem cell17_meet : iter 118 588858552082 = iter 118 5299726968737 := by
  decide +kernel
/-- Cell 18 at j = 3899: u = 93347 + 3899*524288 = 2044292259, B = 1177512341266, arrivals 110/240. -/
theorem cell18_arrivals :
    iter 110 1177512341266 = 1 ∧ iter 240 10597611071393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177512341266 ↔ P 10597611071393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 239, value 2. -/
theorem cell18_meet : iter 239 1177512341266 = iter 239 10597611071393 := by
  decide +kernel
/-- Cell 28 at j = 3899: u = 409824419 + 3899*452984832 = 1766597684387, B = 1017560266206994, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1017560266206994 = 1 ∧ iter 188 9158042395862945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017560266206994 ↔ P 9158042395862945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 302521806074. -/
theorem cell28_meet : iter 45 1017560266206994 = iter 45 9158042395862945 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3899: [0, 4, 7, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4491730 ≠ iter k 40425569 ∧
    iter k 71877394 ≠ iter k 646896545 ∧
    iter k 574951186 ≠ iter k 5174560673 ∧
    iter k 36797443858 ≠ iter k 331176994721 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell7_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3899
