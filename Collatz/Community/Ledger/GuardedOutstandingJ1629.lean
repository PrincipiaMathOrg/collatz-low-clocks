set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1629.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1629, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1629 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1629.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1629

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










/-- Cell 0 at j = 1629: u = 0 + 1629*2 = 3258, B = 1876690, arrivals 197/121. -/
theorem cell0_arrivals :
    iter 197 1876690 = 1 ∧ iter 121 16890209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876690 ↔ P 16890209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 196, value 2. -/
theorem cell0_meet : iter 196 1876690 = iter 196 16890209 := by
  decide +kernel
/-- Cell 1 at j = 1629: u = 1 + 1629*4 = 6517, B = 3753874, arrivals 90/106. -/
theorem cell1_arrivals :
    iter 90 3753874 = 1 ∧ iter 106 33784865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3753874 ↔ P 33784865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 105, value 2. -/
theorem cell1_meet : iter 105 3753874 = iter 105 33784865 := by
  decide +kernel
/-- Cell 2 at j = 1629: u = 7 + 1629*8 = 13039, B = 7510546, arrivals 91/107. -/
theorem cell2_arrivals :
    iter 91 7510546 = 1 ∧ iter 107 67594913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7510546 ↔ P 67594913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 106, value 2. -/
theorem cell2_meet : iter 106 7510546 = iter 106 67594913 := by
  decide +kernel
/-- Cell 3 at j = 1629: u = 11 + 1629*16 = 26075, B = 15019282, arrivals 108/135. -/
theorem cell3_arrivals :
    iter 108 15019282 = 1 ∧ iter 135 135173537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15019282 ↔ P 135173537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15019282 ≠ iter k 135173537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1629: u = 19 + 1629*32 = 52147, B = 30036754, arrivals 109/109. -/
theorem cell4_arrivals :
    iter 109 30036754 = 1 ∧ iter 109 270330785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30036754 ↔ P 270330785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 80, value 911. -/
theorem cell4_meet : iter 80 30036754 = iter 80 270330785 := by
  decide +kernel
/-- Cell 5 at j = 1629: u = 3 + 1629*64 = 104259, B = 60053266, arrivals 148/191. -/
theorem cell5_arrivals :
    iter 148 60053266 = 1 ∧ iter 191 540479393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60053266 ↔ P 540479393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60053266 ≠ iter k 540479393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1629: u = 99 + 1629*128 = 208611, B = 120160018, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 120160018 = 1 ∧ iter 95 1081440161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120160018 ↔ P 1081440161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 88, value 128. -/
theorem cell6_meet : iter 88 120160018 = iter 88 1081440161 := by
  decide +kernel
/-- Cell 7 at j = 1629: u = 35 + 1629*256 = 417059, B = 240226066, arrivals 96/82. -/
theorem cell7_arrivals :
    iter 96 240226066 = 1 ∧ iter 82 2162034593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240226066 ↔ P 2162034593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 95, value 2. -/
theorem cell7_meet : iter 95 240226066 = iter 95 2162034593 := by
  decide +kernel
/-- Cell 8 at j = 1629: u = 419 + 1629*512 = 834467, B = 480653074, arrivals 97/129. -/
theorem cell8_arrivals :
    iter 97 480653074 = 1 ∧ iter 129 4325877665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480653074 ↔ P 4325877665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 480653074 = iter 128 4325877665 := by
  decide +kernel
/-- Cell 9 at j = 1629: u = 675 + 1629*1024 = 1668771, B = 961212178, arrivals 98/195. -/
theorem cell9_arrivals :
    iter 98 961212178 = 1 ∧ iter 195 8650909601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961212178 ↔ P 8650909601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 961212178 ≠ iter k 8650909601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1629: u = 163 + 1629*2048 = 3336355, B = 1921740562, arrivals 104/104. -/
theorem cell10_arrivals :
    iter 104 1921740562 = 1 ∧ iter 104 17295665057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1921740562 ↔ P 17295665057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 13574. -/
theorem cell10_meet : iter 71 1921740562 = iter 71 17295665057 := by
  decide +kernel
/-- Cell 11 at j = 1629: u = 1187 + 1629*4096 = 6673571, B = 3843976978, arrivals 132/132. -/
theorem cell11_arrivals :
    iter 132 3843976978 = 1 ∧ iter 132 34595792801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3843976978 ↔ P 34595792801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 123424418. -/
theorem cell11_meet : iter 43 3843976978 = iter 43 34595792801 := by
  decide +kernel
/-- Cell 12 at j = 1629: u = 7331 + 1629*8192 = 13352099, B = 7690809106, arrivals 117/247. -/
theorem cell12_arrivals :
    iter 117 7690809106 = 1 ∧ iter 247 69217281953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7690809106 ↔ P 69217281953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 246, value 2. -/
theorem cell12_meet : iter 246 7690809106 = iter 246 69217281953 := by
  decide +kernel
/-- Cell 13 at j = 1629: u = 3235 + 1629*16384 = 26692771, B = 15375036178, arrivals 202/202. -/
theorem cell13_arrivals :
    iter 202 15375036178 = 1 ∧ iter 202 138375325601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15375036178 ↔ P 138375325601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 34, value 115573331. -/
theorem cell13_meet : iter 34 15375036178 = iter 34 138375325601 := by
  decide +kernel
/-- Cell 14 at j = 1629: u = 11427 + 1629*32768 = 53390499, B = 30752927506, arrivals 200/276. -/
theorem cell14_arrivals :
    iter 200 30752927506 = 1 ∧ iter 276 276776347553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30752927506 ↔ P 276776347553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 275, value 2. -/
theorem cell14_meet : iter 275 30752927506 = iter 275 276776347553 := by
  decide +kernel
/-- Cell 16 at j = 1629: u = 27811 + 1629*131072 = 213544099, B = 123001401106, arrivals 202/221. -/
theorem cell16_arrivals :
    iter 202 123001401106 = 1 ∧ iter 221 1107012609953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123001401106 ↔ P 1107012609953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 123001401106 ≠ iter k 1107012609953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1629: u = 224419 + 1629*262144 = 427256995, B = 246100029202, arrivals 168/149. -/
theorem cell17_arrivals :
    iter 168 246100029202 = 1 ∧ iter 149 2214900262817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246100029202 ↔ P 2214900262817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 246100029202 ≠ iter k 2214900262817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1629: u = 93347 + 1629*524288 = 854158499, B = 491995295506, arrivals 207/207. -/
theorem cell18_arrivals :
    iter 207 491995295506 = 1 ∧ iter 207 4427957659553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491995295506 ↔ P 4427957659553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 5033. -/
theorem cell18_meet : iter 147 491995295506 = iter 147 4427957659553 := by
  decide +kernel
/-- Cell 28 at j = 1629: u = 409824419 + 1629*452984832 = 738322115747, B = 425273538670354, arrivals 304/304. -/
theorem cell28_arrivals :
    iter 304 425273538670354 = 1 ∧ iter 304 3827461848033185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425273538670354 ↔ P 3827461848033185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 14048255450. -/
theorem cell28_meet : iter 45 425273538670354 = iter 45 3827461848033185 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1629: [3, 5, 9, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15019282 ≠ iter k 135173537 ∧
    iter k 60053266 ≠ iter k 540479393 ∧
    iter k 961212178 ≠ iter k 8650909601 ∧
    iter k 123001401106 ≠ iter k 1107012609953 ∧
    iter k 246100029202 ≠ iter k 2214900262817 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1629
