set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2948.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2948, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2948 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2948.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2948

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










/-- Cell 0 at j = 2948: u = 0 + 2948*2 = 5896, B = 3396178, arrivals 163/163. -/
theorem cell0_arrivals :
    iter 163 3396178 = 1 ∧ iter 163 30565601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3396178 ↔ P 30565601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 54524. -/
theorem cell0_meet : iter 44 3396178 = iter 44 30565601 := by
  decide +kernel
/-- Cell 1 at j = 2948: u = 1 + 2948*4 = 11793, B = 6792850, arrivals 61/164. -/
theorem cell1_arrivals :
    iter 61 6792850 = 1 ∧ iter 164 61135649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6792850 ↔ P 61135649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6792850 ≠ iter k 61135649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2948: u = 7 + 2948*8 = 23591, B = 13588498, arrivals 138/165. -/
theorem cell2_arrivals :
    iter 138 13588498 = 1 ∧ iter 165 122296481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13588498 ↔ P 122296481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13588498 ≠ iter k 122296481 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2948: u = 11 + 2948*16 = 47179, B = 27175186, arrivals 139/112. -/
theorem cell3_arrivals :
    iter 139 27175186 = 1 ∧ iter 112 244576673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27175186 ↔ P 244576673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27175186 ≠ iter k 244576673 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2948: u = 19 + 2948*32 = 94355, B = 54348562, arrivals 64/205. -/
theorem cell4_arrivals :
    iter 64 54348562 = 1 ∧ iter 205 489137057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54348562 ↔ P 489137057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54348562 ≠ iter k 489137057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2948: u = 3 + 2948*64 = 188675, B = 108676882, arrivals 114/95. -/
theorem cell5_arrivals :
    iter 114 108676882 = 1 ∧ iter 95 978091937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108676882 ↔ P 978091937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108676882 ≠ iter k 978091937 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2948: u = 99 + 2948*128 = 377443, B = 217407250, arrivals 142/112. -/
theorem cell6_arrivals :
    iter 142 217407250 = 1 ∧ iter 112 1956665249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217407250 ↔ P 1956665249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 217407250 = iter 141 1956665249 := by
  decide +kernel
/-- Cell 7 at j = 2948: u = 35 + 2948*256 = 754723, B = 434720530, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 434720530 = 1 ∧ iter 151 3912484769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 434720530 ↔ P 3912484769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43521140. -/
theorem cell7_meet : iter 16 434720530 = iter 16 3912484769 := by
  decide +kernel
/-- Cell 8 at j = 2948: u = 419 + 2948*512 = 1509795, B = 869642002, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 869642002 = 1 ∧ iter 114 7826778017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869642002 ↔ P 7826778017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 30, value 34864283. -/
theorem cell8_meet : iter 30 869642002 = iter 30 7826778017 := by
  decide +kernel
/-- Cell 9 at j = 2948: u = 675 + 2948*1024 = 3019427, B = 1739190034, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1739190034 = 1 ∧ iter 153 15652710305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1739190034 ↔ P 15652710305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 3503. -/
theorem cell9_meet : iter 95 1739190034 = iter 95 15652710305 := by
  decide +kernel
/-- Cell 10 at j = 2948: u = 163 + 2948*2048 = 6037667, B = 3477696274, arrivals 173/211. -/
theorem cell10_arrivals :
    iter 173 3477696274 = 1 ∧ iter 211 31299266465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3477696274 ↔ P 31299266465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3477696274 = iter 210 31299266465 := by
  decide +kernel
/-- Cell 11 at j = 2948: u = 1187 + 2948*4096 = 12076195, B = 6955888402, arrivals 174/155. -/
theorem cell11_arrivals :
    iter 174 6955888402 = 1 ∧ iter 155 62602995617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6955888402 ↔ P 62602995617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6955888402 ≠ iter k 62602995617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2948: u = 7331 + 2948*8192 = 24157347, B = 13914631954, arrivals 175/213. -/
theorem cell12_arrivals :
    iter 175 13914631954 = 1 ∧ iter 213 125231687585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13914631954 ↔ P 125231687585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13914631954 = iter 212 125231687585 := by
  decide +kernel
/-- Cell 13 at j = 2948: u = 3235 + 2948*16384 = 48303267, B = 27822681874, arrivals 195/176. -/
theorem cell13_arrivals :
    iter 195 27822681874 = 1 ∧ iter 176 250404136865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27822681874 ↔ P 250404136865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27822681874 ≠ iter k 250404136865 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2948: u = 11427 + 2948*32768 = 96611491, B = 55648218898, arrivals 185/158. -/
theorem cell14_arrivals :
    iter 185 55648218898 = 1 ∧ iter 158 500833970081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55648218898 ↔ P 500833970081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55648218898 ≠ iter k 500833970081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2948: u = 27811 + 2948*131072 = 386428067, B = 222582566674, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 222582566674 = 1 ∧ iter 160 2003243100065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222582566674 ↔ P 2003243100065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 119. -/
theorem cell16_meet : iter 137 222582566674 = iter 137 2003243100065 := by
  decide +kernel
/-- Cell 17 at j = 2948: u = 224419 + 2948*262144 = 773024931, B = 445262360338, arrivals 188/218. -/
theorem cell17_arrivals :
    iter 188 445262360338 = 1 ∧ iter 218 4007361243041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445262360338 ↔ P 4007361243041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 445262360338 = iter 217 4007361243041 := by
  decide +kernel
/-- Cell 18 at j = 2948: u = 93347 + 2948*524288 = 1545694371, B = 890319957778, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 890319957778 = 1 ∧ iter 124 8012879620001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890319957778 ↔ P 8012879620001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 75, value 43670. -/
theorem cell18_meet : iter 75 890319957778 = iter 75 8012879620001 := by
  decide +kernel
/-- Cell 28 at j = 2948: u = 409824419 + 2948*452984832 = 1335809109155, B = 769426046873362, arrivals 308/246. -/
theorem cell28_arrivals :
    iter 308 769426046873362 = 1 ∧ iter 246 6924834421860257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769426046873362 ↔ P 6924834421860257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 307, value 2. -/
theorem cell28_meet : iter 307 769426046873362 = iter 307 6924834421860257 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2948: [1, 2, 3, 4, 5, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6792850 ≠ iter k 61135649 ∧
    iter k 13588498 ≠ iter k 122296481 ∧
    iter k 27175186 ≠ iter k 244576673 ∧
    iter k 54348562 ≠ iter k 489137057 ∧
    iter k 108676882 ≠ iter k 978091937 ∧
    iter k 6955888402 ≠ iter k 62602995617 ∧
    iter k 27822681874 ≠ iter k 250404136865 ∧
    iter k 55648218898 ≠ iter k 500833970081 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2948
