set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3754.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3754, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3754 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3754.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3754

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










/-- Cell 0 at j = 3754: u = 0 + 3754*2 = 7508, B = 4324690, arrivals 133/149. -/
theorem cell0_arrivals :
    iter 133 4324690 = 1 ∧ iter 149 38922209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4324690 ↔ P 38922209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4324690 = iter 148 38922209 := by
  decide +kernel
/-- Cell 1 at j = 3754: u = 1 + 3754*4 = 15017, B = 8649874, arrivals 74/223. -/
theorem cell1_arrivals :
    iter 74 8649874 = 1 ∧ iter 223 77848865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8649874 ↔ P 77848865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8649874 ≠ iter k 77848865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3754: u = 7 + 3754*8 = 30039, B = 17302546, arrivals 102/159. -/
theorem cell2_arrivals :
    iter 102 17302546 = 1 ∧ iter 159 155722913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17302546 ↔ P 155722913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17302546 ≠ iter k 155722913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3754: u = 11 + 3754*16 = 60075, B = 34603282, arrivals 141/87. -/
theorem cell3_arrivals :
    iter 141 34603282 = 1 ∧ iter 87 311429537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34603282 ↔ P 311429537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34603282 = iter 140 311429537 := by
  decide +kernel
/-- Cell 4 at j = 3754: u = 19 + 3754*32 = 120147, B = 69204754, arrivals 69/226. -/
theorem cell4_arrivals :
    iter 69 69204754 = 1 ∧ iter 226 622842785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69204754 ↔ P 622842785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69204754 ≠ iter k 622842785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3754: u = 3 + 3754*64 = 240259, B = 138389266, arrivals 86/105. -/
theorem cell5_arrivals :
    iter 86 138389266 = 1 ∧ iter 105 1245503393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138389266 ↔ P 1245503393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 138389266 ≠ iter k 1245503393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3754: u = 99 + 3754*128 = 480611, B = 276832018, arrivals 98/139. -/
theorem cell6_arrivals :
    iter 98 276832018 = 1 ∧ iter 139 2491488161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276832018 ↔ P 2491488161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 276832018 ≠ iter k 2491488161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3754: u = 35 + 3754*256 = 961059, B = 553570066, arrivals 137/164. -/
theorem cell7_arrivals :
    iter 137 553570066 = 1 ∧ iter 164 4982130593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553570066 ↔ P 4982130593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 553570066 ≠ iter k 4982130593 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3754: u = 419 + 3754*512 = 1922467, B = 1107341074, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 1107341074 = 1 ∧ iter 73 9966069665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107341074 ↔ P 9966069665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 280612208. -/
theorem cell8_meet : iter 21 1107341074 = iter 21 9966069665 := by
  decide +kernel
/-- Cell 9 at j = 3754: u = 675 + 3754*1024 = 3844771, B = 2214588178, arrivals 231/158. -/
theorem cell9_arrivals :
    iter 231 2214588178 = 1 ∧ iter 158 19931293601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2214588178 ↔ P 19931293601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2214588178 ≠ iter k 19931293601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3754: u = 163 + 3754*2048 = 7688355, B = 4428492562, arrivals 129/143. -/
theorem cell10_arrivals :
    iter 129 4428492562 = 1 ∧ iter 143 39856433057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4428492562 ↔ P 39856433057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 4428492562 = iter 142 39856433057 := by
  decide +kernel
/-- Cell 11 at j = 3754: u = 1187 + 3754*4096 = 15377571, B = 8857480978, arrivals 233/130. -/
theorem cell11_arrivals :
    iter 233 8857480978 = 1 ∧ iter 130 79717328801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8857480978 ↔ P 79717328801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8857480978 ≠ iter k 79717328801 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3754: u = 7331 + 3754*8192 = 30760099, B = 17717817106, arrivals 169/272. -/
theorem cell12_arrivals :
    iter 169 17717817106 = 1 ∧ iter 272 159460353953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17717817106 ↔ P 159460353953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17717817106 ≠ iter k 159460353953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3754: u = 3235 + 3754*16384 = 61508771, B = 35429052178, arrivals 94/132. -/
theorem cell13_arrivals :
    iter 94 35429052178 = 1 ∧ iter 132 318861469601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35429052178 ↔ P 318861469601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 35429052178 = iter 131 318861469601 := by
  decide +kernel
/-- Cell 14 at j = 3754: u = 11427 + 3754*32768 = 123022499, B = 70860959506, arrivals 136/136. -/
theorem cell14_arrivals :
    iter 136 70860959506 = 1 ∧ iter 136 637748635553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70860959506 ↔ P 637748635553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 109, value 171416. -/
theorem cell14_meet : iter 109 70860959506 = iter 109 637748635553 := by
  decide +kernel
/-- Cell 16 at j = 3754: u = 27811 + 3754*131072 = 492072099, B = 283433529106, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 283433529106 = 1 ∧ iter 165 2550901761953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283433529106 ↔ P 2550901761953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 157818872. -/
theorem cell16_meet : iter 33 283433529106 = iter 33 2550901761953 := by
  decide +kernel
/-- Cell 17 at j = 3754: u = 224419 + 3754*262144 = 984312995, B = 566964285202, arrivals 82/234. -/
theorem cell17_arrivals :
    iter 82 566964285202 = 1 ∧ iter 234 5102678566817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566964285202 ↔ P 5102678566817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 566964285202 = iter 233 5102678566817 := by
  decide +kernel
/-- Cell 18 at j = 3754: u = 93347 + 3754*524288 = 1968270499, B = 1133723807506, arrivals 137/99. -/
theorem cell18_arrivals :
    iter 137 1133723807506 = 1 ∧ iter 99 10203514267553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1133723807506 ↔ P 10203514267553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 136, value 2. -/
theorem cell18_meet : iter 136 1133723807506 = iter 136 10203514267553 := by
  decide +kernel
/-- Cell 28 at j = 3754: u = 409824419 + 3754*452984832 = 1700914883747, B = 979726973038354, arrivals 256/245. -/
theorem cell28_arrivals :
    iter 256 979726973038354 = 1 ∧ iter 245 8817542757345185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979726973038354 ↔ P 8817542757345185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 979726973038354 ≠ iter k 8817542757345185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3754: [1, 2, 4, 5, 6, 7, 9, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8649874 ≠ iter k 77848865 ∧
    iter k 17302546 ≠ iter k 155722913 ∧
    iter k 69204754 ≠ iter k 622842785 ∧
    iter k 138389266 ≠ iter k 1245503393 ∧
    iter k 276832018 ≠ iter k 2491488161 ∧
    iter k 553570066 ≠ iter k 4982130593 ∧
    iter k 2214588178 ≠ iter k 19931293601 ∧
    iter k 8857480978 ≠ iter k 79717328801 ∧
    iter k 17717817106 ≠ iter k 159460353953 ∧
    iter k 979726973038354 ≠ iter k 8817542757345185 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3754
