set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1197.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1197, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1197 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1197.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1197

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










/-- Cell 0 at j = 1197: u = 0 + 1197*2 = 2394, B = 1379026, arrivals 130/149. -/
theorem cell0_arrivals :
    iter 130 1379026 = 1 ∧ iter 149 12411233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1379026 ↔ P 12411233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1379026 ≠ iter k 12411233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1197: u = 1 + 1197*4 = 4789, B = 2758546, arrivals 42/112. -/
theorem cell1_arrivals :
    iter 42 2758546 = 1 ∧ iter 112 24826913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2758546 ↔ P 24826913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2758546 = iter 111 24826913 := by
  decide +kernel
/-- Cell 2 at j = 1197: u = 7 + 1197*8 = 9583, B = 5519890, arrivals 67/113. -/
theorem cell2_arrivals :
    iter 67 5519890 = 1 ∧ iter 113 49679009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5519890 ↔ P 49679009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5519890 = iter 112 49679009 := by
  decide +kernel
/-- Cell 3 at j = 1197: u = 11 + 1197*16 = 19163, B = 11037970, arrivals 79/179. -/
theorem cell3_arrivals :
    iter 79 11037970 = 1 ∧ iter 179 99341729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11037970 ↔ P 99341729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 11037970 = iter 178 99341729 := by
  decide +kernel
/-- Cell 4 at j = 1197: u = 19 + 1197*32 = 38323, B = 22074130, arrivals 96/210. -/
theorem cell4_arrivals :
    iter 96 22074130 = 1 ∧ iter 210 198667169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22074130 ↔ P 198667169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 22074130 = iter 209 198667169 := by
  decide +kernel
/-- Cell 5 at j = 1197: u = 3 + 1197*64 = 76611, B = 44128018, arrivals 146/146. -/
theorem cell5_arrivals :
    iter 146 44128018 = 1 ∧ iter 146 397152161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44128018 ↔ P 397152161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 70, value 454430. -/
theorem cell5_meet : iter 70 44128018 = iter 70 397152161 := by
  decide +kernel
/-- Cell 6 at j = 1197: u = 99 + 1197*128 = 153315, B = 88309522, arrivals 174/174. -/
theorem cell6_arrivals :
    iter 174 88309522 = 1 ∧ iter 174 794785697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88309522 ↔ P 794785697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 23897450. -/
theorem cell6_meet : iter 32 88309522 = iter 32 794785697 := by
  decide +kernel
/-- Cell 7 at j = 1197: u = 35 + 1197*256 = 306467, B = 176525074, arrivals 175/80. -/
theorem cell7_arrivals :
    iter 175 176525074 = 1 ∧ iter 80 1588725665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176525074 ↔ P 1588725665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 176525074 ≠ iter k 1588725665 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1197: u = 419 + 1197*512 = 613283, B = 353251090, arrivals 100/149. -/
theorem cell8_arrivals :
    iter 100 353251090 = 1 ∧ iter 149 3179259809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353251090 ↔ P 3179259809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 353251090 ≠ iter k 3179259809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1197: u = 675 + 1197*1024 = 1226403, B = 706408210, arrivals 120/139. -/
theorem cell9_arrivals :
    iter 120 706408210 = 1 ∧ iter 139 6357673889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 706408210 ↔ P 6357673889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 706408210 ≠ iter k 6357673889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1197: u = 163 + 1197*2048 = 2451619, B = 1412132626, arrivals 140/148. -/
theorem cell10_arrivals :
    iter 140 1412132626 = 1 ∧ iter 148 12709193633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1412132626 ↔ P 12709193633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 1412132626 = iter 147 12709193633 := by
  decide +kernel
/-- Cell 11 at j = 1197: u = 1187 + 1197*4096 = 4904099, B = 2824761106, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2824761106 = 1 ∧ iter 187 25422849953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2824761106 ↔ P 25422849953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 797159. -/
theorem cell11_meet : iter 53 2824761106 = iter 53 25422849953 := by
  decide +kernel
/-- Cell 12 at j = 1197: u = 7331 + 1197*8192 = 9813155, B = 5652377362, arrivals 226/161. -/
theorem cell12_arrivals :
    iter 226 5652377362 = 1 ∧ iter 161 50871396257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5652377362 ↔ P 50871396257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5652377362 ≠ iter k 50871396257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1197: u = 3235 + 1197*16384 = 19614883, B = 11298172690, arrivals 154/124. -/
theorem cell13_arrivals :
    iter 154 11298172690 = 1 ∧ iter 124 101683554209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11298172690 ↔ P 101683554209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 11298172690 = iter 153 101683554209 := by
  decide +kernel
/-- Cell 14 at j = 1197: u = 11427 + 1197*32768 = 39234723, B = 22599200530, arrivals 152/266. -/
theorem cell14_arrivals :
    iter 152 22599200530 = 1 ∧ iter 266 203392804769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22599200530 ↔ P 203392804769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 265, value 2. -/
theorem cell14_meet : iter 265 22599200530 = iter 265 203392804769 := by
  decide +kernel
/-- Cell 16 at j = 1197: u = 27811 + 1197*131072 = 156920995, B = 90386493202, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 90386493202 = 1 ∧ iter 146 813478438817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90386493202 ↔ P 813478438817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 2985779. -/
theorem cell16_meet : iter 45 90386493202 = iter 45 813478438817 := by
  decide +kernel
/-- Cell 17 at j = 1197: u = 224419 + 1197*262144 = 314010787, B = 180870213394, arrivals 109/193. -/
theorem cell17_arrivals :
    iter 109 180870213394 = 1 ∧ iter 193 1627831920545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180870213394 ↔ P 1627831920545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 180870213394 = iter 192 1627831920545 := by
  decide +kernel
/-- Cell 18 at j = 1197: u = 93347 + 1197*524288 = 627666083, B = 361535663890, arrivals 232/159. -/
theorem cell18_arrivals :
    iter 232 361535663890 = 1 ∧ iter 159 3253820975009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361535663890 ↔ P 3253820975009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 361535663890 ≠ iter k 3253820975009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1197: u = 409824419 + 1197*452984832 = 542632668323, B = 312556416954130, arrivals 237/245. -/
theorem cell28_arrivals :
    iter 237 312556416954130 = 1 ∧ iter 245 2813007752587169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312556416954130 ↔ P 2813007752587169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 244, value 2. -/
theorem cell28_meet : iter 244 312556416954130 = iter 244 2813007752587169 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1197: [0, 7, 8, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1379026 ≠ iter k 12411233 ∧
    iter k 176525074 ≠ iter k 1588725665 ∧
    iter k 353251090 ≠ iter k 3179259809 ∧
    iter k 706408210 ≠ iter k 6357673889 ∧
    iter k 5652377362 ≠ iter k 50871396257 ∧
    iter k 361535663890 ≠ iter k 3253820975009 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1197
