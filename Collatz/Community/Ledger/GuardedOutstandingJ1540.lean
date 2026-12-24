set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1540.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1540, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1540 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1540.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1540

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










/-- Cell 0 at j = 1540: u = 0 + 1540*2 = 3080, B = 1774162, arrivals 67/97. -/
theorem cell0_arrivals :
    iter 67 1774162 = 1 ∧ iter 97 15967457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1774162 ↔ P 15967457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1774162 = iter 96 15967457 := by
  decide +kernel
/-- Cell 1 at j = 1540: u = 1 + 1540*4 = 6161, B = 3548818, arrivals 106/98. -/
theorem cell1_arrivals :
    iter 106 3548818 = 1 ∧ iter 98 31939361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3548818 ↔ P 31939361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3548818 = iter 105 31939361 := by
  decide +kernel
/-- Cell 2 at j = 1540: u = 7 + 1540*8 = 12327, B = 7100434, arrivals 115/153. -/
theorem cell2_arrivals :
    iter 115 7100434 = 1 ∧ iter 153 63903905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7100434 ↔ P 63903905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 152, value 2. -/
theorem cell2_meet : iter 152 7100434 = iter 152 63903905 := by
  decide +kernel
/-- Cell 3 at j = 1540: u = 11 + 1540*16 = 24651, B = 14199058, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 14199058 = 1 ∧ iter 100 127791521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14199058 ↔ P 127791521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 3647288. -/
theorem cell3_meet : iter 40 14199058 = iter 40 127791521 := by
  decide +kernel
/-- Cell 4 at j = 1540: u = 19 + 1540*32 = 49299, B = 28396306, arrivals 85/71. -/
theorem cell4_arrivals :
    iter 85 28396306 = 1 ∧ iter 71 255566753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28396306 ↔ P 255566753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 84, value 2. -/
theorem cell4_meet : iter 84 28396306 = iter 84 255566753 := by
  decide +kernel
/-- Cell 5 at j = 1540: u = 3 + 1540*64 = 98563, B = 56772370, arrivals 186/186. -/
theorem cell5_arrivals :
    iter 186 56772370 = 1 ∧ iter 186 510951329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56772370 ↔ P 510951329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 46089533. -/
theorem cell5_meet : iter 32 56772370 = iter 32 510951329 := by
  decide +kernel
/-- Cell 6 at j = 1540: u = 99 + 1540*128 = 197219, B = 113598226, arrivals 87/187. -/
theorem cell6_arrivals :
    iter 87 113598226 = 1 ∧ iter 187 1022384033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113598226 ↔ P 1022384033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 186, value 2. -/
theorem cell6_meet : iter 186 113598226 = iter 186 1022384033 := by
  decide +kernel
/-- Cell 7 at j = 1540: u = 35 + 1540*256 = 394275, B = 227102482, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 227102482 = 1 ∧ iter 158 2043922337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227102482 ↔ P 2043922337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 22735892. -/
theorem cell7_meet : iter 16 227102482 = iter 16 2043922337 := by
  decide +kernel
/-- Cell 8 at j = 1540: u = 419 + 1540*512 = 788899, B = 454405906, arrivals 140/159. -/
theorem cell8_arrivals :
    iter 140 454405906 = 1 ∧ iter 159 4089653153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454405906 ↔ P 4089653153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 454405906 ≠ iter k 4089653153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1540: u = 675 + 1540*1024 = 1577635, B = 908717842, arrivals 76/106. -/
theorem cell9_arrivals :
    iter 76 908717842 = 1 ∧ iter 106 8178460577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908717842 ↔ P 8178460577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 105, value 2. -/
theorem cell9_meet : iter 105 908717842 = iter 105 8178460577 := by
  decide +kernel
/-- Cell 10 at j = 1540: u = 163 + 1540*2048 = 3154083, B = 1816751890, arrivals 96/199. -/
theorem cell10_arrivals :
    iter 96 1816751890 = 1 ∧ iter 199 16350767009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1816751890 ↔ P 16350767009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1816751890 ≠ iter k 16350767009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1540: u = 1187 + 1540*4096 = 6309027, B = 3633999634, arrivals 108/173. -/
theorem cell11_arrivals :
    iter 108 3633999634 = 1 ∧ iter 173 32705996705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3633999634 ↔ P 32705996705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3633999634 ≠ iter k 32705996705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1540: u = 7331 + 1540*8192 = 12623011, B = 7270854418, arrivals 125/125. -/
theorem cell12_arrivals :
    iter 125 7270854418 = 1 ∧ iter 125 65437689761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7270854418 ↔ P 65437689761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 88, value 7715. -/
theorem cell12_meet : iter 88 7270854418 = iter 88 65437689761 := by
  decide +kernel
/-- Cell 13 at j = 1540: u = 3235 + 1540*16384 = 25234595, B = 14535126802, arrivals 118/183. -/
theorem cell13_arrivals :
    iter 118 14535126802 = 1 ∧ iter 183 130816141217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14535126802 ↔ P 130816141217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14535126802 ≠ iter k 130816141217 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1540: u = 11427 + 1540*32768 = 50474147, B = 29073108754, arrivals 176/195. -/
theorem cell14_arrivals :
    iter 176 29073108754 = 1 ∧ iter 195 261657978785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29073108754 ↔ P 261657978785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29073108754 ≠ iter k 261657978785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1540: u = 27811 + 1540*131072 = 201878691, B = 116282126098, arrivals 113/167. -/
theorem cell16_arrivals :
    iter 113 116282126098 = 1 ∧ iter 167 1046539134881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116282126098 ↔ P 1046539134881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 166, value 2. -/
theorem cell16_meet : iter 166 116282126098 = iter 166 1046539134881 := by
  decide +kernel
/-- Cell 17 at j = 1540: u = 224419 + 1540*262144 = 403926179, B = 232661479186, arrivals 114/114. -/
theorem cell17_arrivals :
    iter 114 232661479186 = 1 ∧ iter 114 2093953312673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232661479186 ↔ P 2093953312673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 49243466. -/
theorem cell17_meet : iter 55 232661479186 = iter 55 2093953312673 := by
  decide +kernel
/-- Cell 18 at j = 1540: u = 93347 + 1540*524288 = 807496867, B = 465118195474, arrivals 115/199. -/
theorem cell18_arrivals :
    iter 115 465118195474 = 1 ∧ iter 199 4186063759265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465118195474 ↔ P 4186063759265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 465118195474 = iter 198 4186063759265 := by
  decide +kernel
/-- Cell 28 at j = 1540: u = 409824419 + 1540*452984832 = 698006465699, B = 402051724242706, arrivals 204/174. -/
theorem cell28_arrivals :
    iter 204 402051724242706 = 1 ∧ iter 174 3618465518184353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402051724242706 ↔ P 3618465518184353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 203, value 2. -/
theorem cell28_meet : iter 203 402051724242706 = iter 203 3618465518184353 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1540: [8, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 454405906 ≠ iter k 4089653153 ∧
    iter k 1816751890 ≠ iter k 16350767009 ∧
    iter k 3633999634 ≠ iter k 32705996705 ∧
    iter k 14535126802 ≠ iter k 130816141217 ∧
    iter k 29073108754 ≠ iter k 261657978785 :=
  ⟨cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1540
