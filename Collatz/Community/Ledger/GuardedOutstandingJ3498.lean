set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3498.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3498, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3498 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3498.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3498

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










/-- Cell 0 at j = 3498: u = 0 + 3498*2 = 6996, B = 4029778, arrivals 130/130. -/
theorem cell0_arrivals :
    iter 130 4029778 = 1 ∧ iter 130 36268001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4029778 ↔ P 36268001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 655040. -/
theorem cell0_meet : iter 47 4029778 = iter 47 36268001 := by
  decide +kernel
/-- Cell 1 at j = 3498: u = 1 + 3498*4 = 13993, B = 8060050, arrivals 131/131. -/
theorem cell1_arrivals :
    iter 131 8060050 = 1 ∧ iter 131 72540449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8060050 ↔ P 72540449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 86267. -/
theorem cell1_meet : iter 43 8060050 = iter 43 72540449 := by
  decide +kernel
/-- Cell 2 at j = 3498: u = 7 + 3498*8 = 27991, B = 16122898, arrivals 70/132. -/
theorem cell2_arrivals :
    iter 70 16122898 = 1 ∧ iter 132 145106081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16122898 ↔ P 145106081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16122898 = iter 131 145106081 := by
  decide +kernel
/-- Cell 3 at j = 3498: u = 11 + 3498*16 = 55979, B = 32243986, arrivals 71/163. -/
theorem cell3_arrivals :
    iter 71 32243986 = 1 ∧ iter 163 290195873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32243986 ↔ P 290195873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 32243986 = iter 162 290195873 := by
  decide +kernel
/-- Cell 4 at j = 3498: u = 19 + 3498*32 = 111955, B = 64486162, arrivals 69/134. -/
theorem cell4_arrivals :
    iter 69 64486162 = 1 ∧ iter 134 580375457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64486162 ↔ P 580375457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64486162 ≠ iter k 580375457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3498: u = 3 + 3498*64 = 223875, B = 128952082, arrivals 173/181. -/
theorem cell5_arrivals :
    iter 173 128952082 = 1 ∧ iter 181 1160568737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128952082 ↔ P 1160568737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 128952082 = iter 180 1160568737 := by
  decide +kernel
/-- Cell 6 at j = 3498: u = 99 + 3498*128 = 447843, B = 257957650, arrivals 136/98. -/
theorem cell6_arrivals :
    iter 136 257957650 = 1 ∧ iter 98 2321618849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257957650 ↔ P 2321618849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 135, value 2. -/
theorem cell6_meet : iter 135 257957650 = iter 135 2321618849 := by
  decide +kernel
/-- Cell 7 at j = 3498: u = 35 + 3498*256 = 895523, B = 515821330, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 515821330 = 1 ∧ iter 75 4642391969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515821330 ↔ P 4642391969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 30, value 2297720. -/
theorem cell7_meet : iter 30 515821330 = iter 30 4642391969 := by
  decide +kernel
/-- Cell 8 at j = 3498: u = 419 + 3498*512 = 1791395, B = 1031843602, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1031843602 = 1 ∧ iter 138 9286592417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031843602 ↔ P 9286592417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 261480332. -/
theorem cell8_meet : iter 21 1031843602 = iter 21 9286592417 := by
  decide +kernel
/-- Cell 9 at j = 3498: u = 675 + 3498*1024 = 3582627, B = 2063593234, arrivals 139/169. -/
theorem cell9_arrivals :
    iter 139 2063593234 = 1 ∧ iter 169 18572339105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063593234 ↔ P 18572339105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2063593234 = iter 168 18572339105 := by
  decide +kernel
/-- Cell 10 at j = 3498: u = 163 + 3498*2048 = 7164067, B = 4126502674, arrivals 216/151. -/
theorem cell10_arrivals :
    iter 216 4126502674 = 1 ∧ iter 151 37138524065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4126502674 ↔ P 37138524065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4126502674 ≠ iter k 37138524065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3498: u = 1187 + 3498*4096 = 14328995, B = 8253501202, arrivals 114/190. -/
theorem cell11_arrivals :
    iter 114 8253501202 = 1 ∧ iter 190 74281510817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8253501202 ↔ P 74281510817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 8253501202 = iter 189 74281510817 := by
  decide +kernel
/-- Cell 12 at j = 3498: u = 7331 + 3498*8192 = 28662947, B = 16509857554, arrivals 172/245. -/
theorem cell12_arrivals :
    iter 172 16509857554 = 1 ∧ iter 245 148588717985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16509857554 ↔ P 148588717985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16509857554 ≠ iter k 148588717985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3498: u = 3235 + 3498*16384 = 57314467, B = 33013133074, arrivals 162/81. -/
theorem cell13_arrivals :
    iter 162 33013133074 = 1 ∧ iter 81 297118197665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33013133074 ↔ P 297118197665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33013133074 ≠ iter k 297118197665 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3498: u = 11427 + 3498*32768 = 114633891, B = 66029121298, arrivals 144/201. -/
theorem cell14_arrivals :
    iter 144 66029121298 = 1 ∧ iter 201 594262091681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66029121298 ↔ P 594262091681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66029121298 ≠ iter k 594262091681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3498: u = 27811 + 3498*131072 = 458517667, B = 264106176274, arrivals 146/130. -/
theorem cell16_arrivals :
    iter 146 264106176274 = 1 ∧ iter 130 2376955586465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264106176274 ↔ P 2376955586465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 264106176274 = iter 145 2376955586465 := by
  decide +kernel
/-- Cell 17 at j = 3498: u = 224419 + 3498*262144 = 917204131, B = 528309579538, arrivals 85/147. -/
theorem cell17_arrivals :
    iter 85 528309579538 = 1 ∧ iter 147 4754786215841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528309579538 ↔ P 4754786215841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 528309579538 = iter 146 4754786215841 := by
  decide +kernel
/-- Cell 18 at j = 3498: u = 93347 + 3498*524288 = 1834052771, B = 1056414396178, arrivals 186/167. -/
theorem cell18_arrivals :
    iter 186 1056414396178 = 1 ∧ iter 167 9507729565601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056414396178 ↔ P 9507729565601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1056414396178 ≠ iter k 9507729565601 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3498: u = 409824419 + 3498*452984832 = 1584950766755, B = 912931641650962, arrivals 313/199. -/
theorem cell28_arrivals :
    iter 313 912931641650962 = 1 ∧ iter 199 8216384774858657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912931641650962 ↔ P 8216384774858657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 312, value 2. -/
theorem cell28_meet : iter 312 912931641650962 = iter 312 8216384774858657 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3498: [4, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 64486162 ≠ iter k 580375457 ∧
    iter k 4126502674 ≠ iter k 37138524065 ∧
    iter k 16509857554 ≠ iter k 148588717985 ∧
    iter k 33013133074 ≠ iter k 297118197665 ∧
    iter k 66029121298 ≠ iter k 594262091681 ∧
    iter k 1056414396178 ≠ iter k 9507729565601 :=
  ⟨cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3498
