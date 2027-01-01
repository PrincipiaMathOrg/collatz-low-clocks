set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1180.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1180, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1180 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1180.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1180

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










/-- Cell 0 at j = 1180: u = 0 + 1180*2 = 2360, B = 1359442, arrivals 73/130. -/
theorem cell0_arrivals :
    iter 73 1359442 = 1 ∧ iter 130 12234977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1359442 ↔ P 12234977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1359442 ≠ iter k 12234977 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1180: u = 1 + 1180*4 = 4721, B = 2719378, arrivals 93/77. -/
theorem cell1_arrivals :
    iter 93 2719378 = 1 ∧ iter 77 24474401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2719378 ↔ P 24474401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 2719378 = iter 92 24474401 := by
  decide +kernel
/-- Cell 2 at j = 1180: u = 7 + 1180*8 = 9447, B = 5441554, arrivals 132/159. -/
theorem cell2_arrivals :
    iter 132 5441554 = 1 ∧ iter 159 48973985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5441554 ↔ P 48973985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5441554 ≠ iter k 48973985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1180: u = 11 + 1180*16 = 18891, B = 10881298, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 10881298 = 1 ∧ iter 133 97931681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10881298 ↔ P 97931681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 115, value 101. -/
theorem cell3_meet : iter 115 10881298 = iter 115 97931681 := by
  decide +kernel
/-- Cell 4 at j = 1180: u = 19 + 1180*32 = 37779, B = 21760786, arrivals 99/153. -/
theorem cell4_arrivals :
    iter 99 21760786 = 1 ∧ iter 153 195847073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21760786 ↔ P 195847073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 21760786 = iter 152 195847073 := by
  decide +kernel
/-- Cell 5 at j = 1180: u = 3 + 1180*64 = 75523, B = 43501330, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 43501330 = 1 ∧ iter 135 391511969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43501330 ↔ P 391511969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 17480. -/
theorem cell5_meet : iter 62 43501330 = iter 62 391511969 := by
  decide +kernel
/-- Cell 6 at j = 1180: u = 99 + 1180*128 = 151139, B = 87056146, arrivals 79/220. -/
theorem cell6_arrivals :
    iter 79 87056146 = 1 ∧ iter 220 783505313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87056146 ↔ P 783505313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 87056146 ≠ iter k 783505313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1180: u = 35 + 1180*256 = 302115, B = 174018322, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 174018322 = 1 ∧ iter 99 1566164897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174018322 ↔ P 1566164897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 17421482. -/
theorem cell7_meet : iter 16 174018322 = iter 16 1566164897 := by
  decide +kernel
/-- Cell 8 at j = 1180: u = 419 + 1180*512 = 604579, B = 348237586, arrivals 195/100. -/
theorem cell8_arrivals :
    iter 195 348237586 = 1 ∧ iter 100 3134138273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348237586 ↔ P 3134138273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 348237586 ≠ iter k 3134138273 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1180: u = 675 + 1180*1024 = 1208995, B = 696381202, arrivals 104/139. -/
theorem cell9_arrivals :
    iter 104 696381202 = 1 ∧ iter 139 6267430817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696381202 ↔ P 6267430817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 696381202 ≠ iter k 6267430817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1180: u = 163 + 1180*2048 = 2416803, B = 1392078610, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 1392078610 = 1 ∧ iter 105 12528707489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1392078610 ↔ P 12528707489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 74, value 11063. -/
theorem cell10_meet : iter 74 1392078610 = iter 74 12528707489 := by
  decide +kernel
/-- Cell 11 at j = 1180: u = 1187 + 1180*4096 = 4834467, B = 2784653074, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 2784653074 = 1 ∧ iter 141 25061877665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2784653074 ↔ P 25061877665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 24808403. -/
theorem cell11_meet : iter 29 2784653074 = iter 29 25061877665 := by
  decide +kernel
/-- Cell 12 at j = 1180: u = 7331 + 1180*8192 = 9673891, B = 5572161298, arrivals 161/169. -/
theorem cell12_arrivals :
    iter 161 5572161298 = 1 ∧ iter 169 50149451681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5572161298 ↔ P 50149451681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 5572161298 = iter 168 50149451681 := by
  decide +kernel
/-- Cell 13 at j = 1180: u = 3235 + 1180*16384 = 19336355, B = 11137740562, arrivals 208/292. -/
theorem cell13_arrivals :
    iter 208 11137740562 = 1 ∧ iter 292 100239665057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11137740562 ↔ P 100239665057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 291, value 2. -/
theorem cell13_meet : iter 291 11137740562 = iter 291 100239665057 := by
  decide +kernel
/-- Cell 14 at j = 1180: u = 11427 + 1180*32768 = 38677667, B = 22278336274, arrivals 285/247. -/
theorem cell14_arrivals :
    iter 285 22278336274 = 1 ∧ iter 247 200505026465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22278336274 ↔ P 200505026465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 284, value 2. -/
theorem cell14_meet : iter 284 22278336274 = iter 284 200505026465 := by
  decide +kernel
/-- Cell 16 at j = 1180: u = 27811 + 1180*131072 = 154692771, B = 89103036178, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 89103036178 = 1 ∧ iter 146 801927325601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89103036178 ↔ P 801927325601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 37, value 251168546. -/
theorem cell16_meet : iter 37 89103036178 = iter 37 801927325601 := by
  decide +kernel
/-- Cell 17 at j = 1180: u = 224419 + 1180*262144 = 309554339, B = 178303299346, arrivals 166/204. -/
theorem cell17_arrivals :
    iter 166 178303299346 = 1 ∧ iter 204 1604729694113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178303299346 ↔ P 1604729694113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 178303299346 = iter 203 1604729694113 := by
  decide +kernel
/-- Cell 18 at j = 1180: u = 93347 + 1180*524288 = 618753187, B = 356401835794, arrivals 186/178. -/
theorem cell18_arrivals :
    iter 186 356401835794 = 1 ∧ iter 178 3207616522145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 356401835794 ↔ P 3207616522145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 185, value 2. -/
theorem cell18_meet : iter 185 356401835794 = iter 185 3207616522145 := by
  decide +kernel
/-- Cell 28 at j = 1180: u = 409824419 + 1180*452984832 = 534931926179, B = 308120789479186, arrivals 180/248. -/
theorem cell28_arrivals :
    iter 180 308120789479186 = 1 ∧ iter 248 2773087105312673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308120789479186 ↔ P 2773087105312673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 247, value 2. -/
theorem cell28_meet : iter 247 308120789479186 = iter 247 2773087105312673 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1180: [0, 2, 6, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1359442 ≠ iter k 12234977 ∧
    iter k 5441554 ≠ iter k 48973985 ∧
    iter k 87056146 ≠ iter k 783505313 ∧
    iter k 348237586 ≠ iter k 3134138273 ∧
    iter k 696381202 ≠ iter k 6267430817 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ1180
