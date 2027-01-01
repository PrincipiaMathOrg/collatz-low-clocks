set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3324.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3324, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3324 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3324.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3324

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










/-- Cell 0 at j = 3324: u = 0 + 3324*2 = 6648, B = 3829330, arrivals 141/225. -/
theorem cell0_arrivals :
    iter 141 3829330 = 1 ∧ iter 225 34463969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3829330 ↔ P 34463969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 224, value 2. -/
theorem cell0_meet : iter 224 3829330 = iter 224 34463969 := by
  decide +kernel
/-- Cell 1 at j = 3324: u = 1 + 3324*4 = 13297, B = 7659154, arrivals 85/199. -/
theorem cell1_arrivals :
    iter 85 7659154 = 1 ∧ iter 199 68932385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7659154 ↔ P 68932385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 198, value 2. -/
theorem cell1_meet : iter 198 7659154 = iter 198 68932385 := by
  decide +kernel
/-- Cell 2 at j = 3324: u = 7 + 3324*8 = 26599, B = 15321106, arrivals 143/138. -/
theorem cell2_arrivals :
    iter 143 15321106 = 1 ∧ iter 138 137889953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15321106 ↔ P 137889953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15321106 ≠ iter k 137889953 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3324: u = 11 + 3324*16 = 53195, B = 30640402, arrivals 90/144. -/
theorem cell3_arrivals :
    iter 90 30640402 = 1 ∧ iter 144 275763617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30640402 ↔ P 275763617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30640402 = iter 143 275763617 := by
  decide +kernel
/-- Cell 4 at j = 3324: u = 19 + 3324*32 = 106387, B = 61278994, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 61278994 = 1 ∧ iter 156 551510945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61278994 ↔ P 551510945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 9488. -/
theorem cell4_meet : iter 103 61278994 = iter 103 551510945 := by
  decide +kernel
/-- Cell 5 at j = 3324: u = 3 + 3324*64 = 212739, B = 122537746, arrivals 119/108. -/
theorem cell5_arrivals :
    iter 119 122537746 = 1 ∧ iter 108 1102839713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122537746 ↔ P 1102839713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122537746 ≠ iter k 1102839713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3324: u = 99 + 3324*128 = 425571, B = 245128978, arrivals 147/90. -/
theorem cell6_arrivals :
    iter 147 245128978 = 1 ∧ iter 90 2206160801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245128978 ↔ P 2206160801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 245128978 ≠ iter k 2206160801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3324: u = 35 + 3324*256 = 850979, B = 490163986, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 490163986 = 1 ∧ iter 121 4411475873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490163986 ↔ P 4411475873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49071746. -/
theorem cell7_meet : iter 16 490163986 = iter 16 4411475873 := by
  decide +kernel
/-- Cell 8 at j = 3324: u = 419 + 3324*512 = 1702307, B = 980528914, arrivals 149/92. -/
theorem cell8_arrivals :
    iter 149 980528914 = 1 ∧ iter 92 8824760225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980528914 ↔ P 8824760225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 980528914 ≠ iter k 8824760225 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3324: u = 675 + 3324*1024 = 3404451, B = 1960963858, arrivals 93/123. -/
theorem cell9_arrivals :
    iter 93 1960963858 = 1 ∧ iter 123 17648674721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1960963858 ↔ P 17648674721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 1960963858 = iter 122 17648674721 := by
  decide +kernel
/-- Cell 10 at j = 3324: u = 163 + 3324*2048 = 6807715, B = 3921243922, arrivals 113/235. -/
theorem cell10_arrivals :
    iter 113 3921243922 = 1 ∧ iter 235 35291195297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3921243922 ↔ P 35291195297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 3921243922 = iter 234 35291195297 := by
  decide +kernel
/-- Cell 11 at j = 3324: u = 1187 + 3324*4096 = 13616291, B = 7842983698, arrivals 133/87. -/
theorem cell11_arrivals :
    iter 133 7842983698 = 1 ∧ iter 87 70586853281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7842983698 ↔ P 70586853281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 7842983698 = iter 132 70586853281 := by
  decide +kernel
/-- Cell 12 at j = 3324: u = 7331 + 3324*8192 = 27237539, B = 15688822546, arrivals 126/134. -/
theorem cell12_arrivals :
    iter 126 15688822546 = 1 ∧ iter 134 141199402913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15688822546 ↔ P 141199402913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 133, value 2. -/
theorem cell12_meet : iter 133 15688822546 = iter 133 141199402913 := by
  decide +kernel
/-- Cell 13 at j = 3324: u = 3235 + 3324*16384 = 54463651, B = 31371063058, arrivals 154/116. -/
theorem cell13_arrivals :
    iter 154 31371063058 = 1 ∧ iter 116 282339567521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31371063058 ↔ P 282339567521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 31371063058 = iter 153 282339567521 := by
  decide +kernel
/-- Cell 14 at j = 3324: u = 11427 + 3324*32768 = 108932259, B = 62744981266, arrivals 98/239. -/
theorem cell14_arrivals :
    iter 98 62744981266 = 1 ∧ iter 239 564704831393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62744981266 ↔ P 564704831393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62744981266 ≠ iter k 564704831393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3324: u = 27811 + 3324*131072 = 435711139, B = 250969616146, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 250969616146 = 1 ∧ iter 157 2258726545313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250969616146 ↔ P 2258726545313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 838455671. -/
theorem cell16_meet : iter 32 250969616146 = iter 32 2258726545313 := by
  decide +kernel
/-- Cell 17 at j = 3324: u = 224419 + 3324*262144 = 871591075, B = 502036459282, arrivals 261/169. -/
theorem cell17_arrivals :
    iter 261 502036459282 = 1 ∧ iter 169 4518328133537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502036459282 ↔ P 4518328133537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 260, value 2. -/
theorem cell17_meet : iter 260 502036459282 = iter 260 4518328133537 := by
  decide +kernel
/-- Cell 18 at j = 3324: u = 93347 + 3324*524288 = 1742826659, B = 1003868155666, arrivals 170/281. -/
theorem cell18_arrivals :
    iter 170 1003868155666 = 1 ∧ iter 281 9034813400993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003868155666 ↔ P 9034813400993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1003868155666 ≠ iter k 9034813400993 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3324: u = 409824419 + 3324*452984832 = 1506131405987, B = 867531689848594, arrivals 243/243. -/
theorem cell28_arrivals :
    iter 243 867531689848594 = 1 ∧ iter 243 7807785208637345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867531689848594 ↔ P 7807785208637345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 305680761362. -/
theorem cell28_meet : iter 40 867531689848594 = iter 40 7807785208637345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3324: [2, 5, 6, 8, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15321106 ≠ iter k 137889953 ∧
    iter k 122537746 ≠ iter k 1102839713 ∧
    iter k 245128978 ≠ iter k 2206160801 ∧
    iter k 980528914 ≠ iter k 8824760225 ∧
    iter k 62744981266 ≠ iter k 564704831393 ∧
    iter k 1003868155666 ≠ iter k 9034813400993 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3324
