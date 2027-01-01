set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3199.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3199, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3199 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3199.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3199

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










/-- Cell 0 at j = 3199: u = 0 + 3199*2 = 6398, B = 3685330, arrivals 87/217. -/
theorem cell0_arrivals :
    iter 87 3685330 = 1 ∧ iter 217 33167969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3685330 ↔ P 33167969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3685330 = iter 216 33167969 := by
  decide +kernel
/-- Cell 1 at j = 3199: u = 1 + 3199*4 = 12797, B = 7371154, arrivals 110/110. -/
theorem cell1_arrivals :
    iter 110 7371154 = 1 ∧ iter 110 66340385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7371154 ↔ P 66340385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 65, value 29990. -/
theorem cell1_meet : iter 65 7371154 = iter 65 66340385 := by
  decide +kernel
/-- Cell 2 at j = 3199: u = 7 + 3199*8 = 25599, B = 14745106, arrivals 62/181. -/
theorem cell2_arrivals :
    iter 62 14745106 = 1 ∧ iter 181 132705953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14745106 ↔ P 132705953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14745106 ≠ iter k 132705953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3199: u = 11 + 3199*16 = 51195, B = 29488402, arrivals 90/98. -/
theorem cell3_arrivals :
    iter 90 29488402 = 1 ∧ iter 98 265395617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29488402 ↔ P 265395617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 97, value 2. -/
theorem cell3_meet : iter 97 29488402 = iter 97 265395617 := by
  decide +kernel
/-- Cell 4 at j = 3199: u = 19 + 3199*32 = 102387, B = 58974994, arrivals 64/183. -/
theorem cell4_arrivals :
    iter 64 58974994 = 1 ∧ iter 183 530774945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58974994 ↔ P 530774945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58974994 ≠ iter k 530774945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3199: u = 3 + 3199*64 = 204739, B = 117929746, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 117929746 = 1 ∧ iter 114 1061367713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117929746 ↔ P 1061367713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 5318831. -/
theorem cell5_meet : iter 33 117929746 = iter 33 1061367713 := by
  decide +kernel
/-- Cell 6 at j = 3199: u = 99 + 3199*128 = 409571, B = 235912978, arrivals 93/101. -/
theorem cell6_arrivals :
    iter 93 235912978 = 1 ∧ iter 101 2123216801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235912978 ↔ P 2123216801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 2. -/
theorem cell6_meet : iter 100 235912978 = iter 100 2123216801 := by
  decide +kernel
/-- Cell 7 at j = 3199: u = 35 + 3199*256 = 818979, B = 471731986, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 471731986 = 1 ∧ iter 116 4245587873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471731986 ↔ P 4245587873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 106259546. -/
theorem cell7_meet : iter 18 471731986 = iter 18 4245587873 := by
  decide +kernel
/-- Cell 8 at j = 3199: u = 419 + 3199*512 = 1638307, B = 943664914, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 943664914 = 1 ∧ iter 133 8492984225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943664914 ↔ P 8492984225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 13331. -/
theorem cell8_meet : iter 70 943664914 = iter 70 8492984225 := by
  decide +kernel
/-- Cell 9 at j = 3199: u = 675 + 3199*1024 = 3276451, B = 1887235858, arrivals 134/188. -/
theorem cell9_arrivals :
    iter 134 1887235858 = 1 ∧ iter 188 16985122721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1887235858 ↔ P 16985122721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1887235858 = iter 187 16985122721 := by
  decide +kernel
/-- Cell 10 at j = 3199: u = 163 + 3199*2048 = 6551715, B = 3773787922, arrivals 97/135. -/
theorem cell10_arrivals :
    iter 97 3773787922 = 1 ∧ iter 135 33964091297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3773787922 ↔ P 33964091297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3773787922 = iter 134 33964091297 := by
  decide +kernel
/-- Cell 11 at j = 3199: u = 1187 + 3199*4096 = 13104291, B = 7548071698, arrivals 144/98. -/
theorem cell11_arrivals :
    iter 144 7548071698 = 1 ∧ iter 98 67932645281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7548071698 ↔ P 67932645281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7548071698 = iter 143 67932645281 := by
  decide +kernel
/-- Cell 12 at j = 3199: u = 7331 + 3199*8192 = 26213539, B = 15098998546, arrivals 191/248. -/
theorem cell12_arrivals :
    iter 191 15098998546 = 1 ∧ iter 248 135890986913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15098998546 ↔ P 135890986913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15098998546 ≠ iter k 135890986913 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3199: u = 3235 + 3199*16384 = 52415651, B = 30191415058, arrivals 100/157. -/
theorem cell13_arrivals :
    iter 100 30191415058 = 1 ∧ iter 157 271722735521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30191415058 ↔ P 271722735521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30191415058 ≠ iter k 271722735521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3199: u = 11427 + 3199*32768 = 104836259, B = 60385685266, arrivals 139/158. -/
theorem cell14_arrivals :
    iter 139 60385685266 = 1 ∧ iter 158 543471167393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60385685266 ↔ P 543471167393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60385685266 ≠ iter k 543471167393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3199: u = 27811 + 3199*131072 = 419327139, B = 241532432146, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 241532432146 = 1 ∧ iter 160 2173791889313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241532432146 ↔ P 2173791889313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 103, value 153884. -/
theorem cell16_meet : iter 103 241532432146 = iter 103 2173791889313 := by
  decide +kernel
/-- Cell 17 at j = 3199: u = 224419 + 3199*262144 = 838823075, B = 483162091282, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 483162091282 = 1 ∧ iter 142 4348458821537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483162091282 ↔ P 4348458821537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 76696976. -/
theorem cell17_meet : iter 57 483162091282 = iter 57 4348458821537 := by
  decide +kernel
/-- Cell 18 at j = 3199: u = 93347 + 3199*524288 = 1677290659, B = 966119419666, arrivals 105/162. -/
theorem cell18_arrivals :
    iter 105 966119419666 = 1 ∧ iter 162 8695074776993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966119419666 ↔ P 8695074776993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 966119419666 ≠ iter k 8695074776993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3199: u = 409824419 + 3199*452984832 = 1449508301987, B = 834916781944594, arrivals 221/213. -/
theorem cell28_arrivals :
    iter 221 834916781944594 = 1 ∧ iter 213 7514251037501345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834916781944594 ↔ P 7514251037501345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 834916781944594 = iter 220 7514251037501345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3199: [2, 4, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14745106 ≠ iter k 132705953 ∧
    iter k 58974994 ≠ iter k 530774945 ∧
    iter k 15098998546 ≠ iter k 135890986913 ∧
    iter k 30191415058 ≠ iter k 271722735521 ∧
    iter k 60385685266 ≠ iter k 543471167393 ∧
    iter k 966119419666 ≠ iter k 8695074776993 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3199
