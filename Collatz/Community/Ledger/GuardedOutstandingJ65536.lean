set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 65536.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 65536, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 65536 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 65536.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ65536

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










/-- Cell 0 at j = 65536: u = 0 + 65536*2 = 131072, B = 75497554, arrivals 177/112. -/
theorem cell0_arrivals :
    iter 177 75497554 = 1 ∧ iter 112 679477985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75497554 ↔ P 679477985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 75497554 ≠ iter k 679477985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 65536: u = 1 + 65536*4 = 262145, B = 150995602, arrivals 178/159. -/
theorem cell1_arrivals :
    iter 178 150995602 = 1 ∧ iter 159 1358960417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150995602 ↔ P 1358960417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 150995602 ≠ iter k 1358960417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 65536: u = 7 + 65536*8 = 524295, B = 301994002, arrivals 122/125. -/
theorem cell2_arrivals :
    iter 122 301994002 = 1 ∧ iter 125 2717946017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301994002 ↔ P 2717946017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 301994002 ≠ iter k 2717946017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 65536: u = 11 + 65536*16 = 1048587, B = 603986194, arrivals 191/191. -/
theorem cell3_arrivals :
    iter 191 603986194 = 1 ∧ iter 191 5435875745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603986194 ↔ P 5435875745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 72642116. -/
theorem cell3_meet : iter 30 603986194 = iter 30 5435875745 := by
  decide +kernel
/-- Cell 4 at j = 65536: u = 19 + 65536*32 = 2097171, B = 1207970578, arrivals 192/154. -/
theorem cell4_arrivals :
    iter 192 1207970578 = 1 ∧ iter 154 10871735201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207970578 ↔ P 10871735201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 191, value 2. -/
theorem cell4_meet : iter 191 1207970578 = iter 191 10871735201 := by
  decide +kernel
/-- Cell 5 at j = 65536: u = 3 + 65536*64 = 4194307, B = 2415920914, arrivals 163/117. -/
theorem cell5_arrivals :
    iter 163 2415920914 = 1 ∧ iter 117 21743288225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415920914 ↔ P 21743288225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 162, value 2. -/
theorem cell5_meet : iter 162 2415920914 = iter 162 21743288225 := by
  decide +kernel
/-- Cell 6 at j = 65536: u = 99 + 65536*128 = 8388707, B = 4831895314, arrivals 240/164. -/
theorem cell6_arrivals :
    iter 240 4831895314 = 1 ∧ iter 164 43487057825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831895314 ↔ P 43487057825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 239, value 2. -/
theorem cell6_meet : iter 239 4831895314 = iter 239 43487057825 := by
  decide +kernel
/-- Cell 7 at j = 65536: u = 35 + 65536*256 = 16777251, B = 9663696658, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 9663696658 = 1 ∧ iter 184 86973269921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663696658 ↔ P 86973269921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 967460843. -/
theorem cell7_meet : iter 16 9663696658 = iter 16 86973269921 := by
  decide +kernel
/-- Cell 8 at j = 65536: u = 419 + 65536*512 = 33554851, B = 19327594258, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 19327594258 = 1 ∧ iter 120 173948348321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19327594258 ↔ P 173948348321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1451206352. -/
theorem cell8_meet : iter 18 19327594258 = iter 18 173948348321 := by
  decide +kernel
/-- Cell 9 at j = 65536: u = 675 + 65536*1024 = 67109539, B = 38655094546, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 38655094546 = 1 ∧ iter 159 347895850913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38655094546 ↔ P 347895850913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 1534025. -/
theorem cell9_meet : iter 59 38655094546 = iter 59 347895850913 := by
  decide +kernel
/-- Cell 10 at j = 65536: u = 163 + 65536*2048 = 134217891, B = 77309505298, arrivals 187/187. -/
theorem cell10_arrivals :
    iter 187 77309505298 = 1 ∧ iter 187 695785547681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77309505298 ↔ P 695785547681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 124, value 337007. -/
theorem cell10_meet : iter 124 77309505298 = iter 124 695785547681 := by
  decide +kernel
/-- Cell 11 at j = 65536: u = 1187 + 65536*4096 = 268436643, B = 154619506450, arrivals 207/207. -/
theorem cell11_arrivals :
    iter 207 154619506450 = 1 ∧ iter 207 1391575558049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154619506450 ↔ P 1391575558049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 921449. -/
theorem cell11_meet : iter 76 154619506450 = iter 76 1391575558049 := by
  decide +kernel
/-- Cell 12 at j = 65536: u = 7331 + 65536*8192 = 536878243, B = 309241868050, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 309241868050 = 1 ∧ iter 162 2783176812449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309241868050 ↔ P 2783176812449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 54, value 392711534. -/
theorem cell12_meet : iter 54 309241868050 = iter 54 2783176812449 := by
  decide +kernel
/-- Cell 13 at j = 65536: u = 3235 + 65536*16384 = 1073745059, B = 618477154066, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 618477154066 = 1 ∧ iter 163 5566294386593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618477154066 ↔ P 5566294386593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 113, value 280523. -/
theorem cell13_meet : iter 113 618477154066 = iter 113 5566294386593 := by
  decide +kernel
/-- Cell 14 at j = 65536: u = 11427 + 65536*32768 = 2147495075, B = 1236957163282, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 1236957163282 = 1 ∧ iter 210 11132614469537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1236957163282 ↔ P 11132614469537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 87, value 874658. -/
theorem cell14_meet : iter 87 1236957163282 = iter 87 11132614469537 := by
  decide +kernel
/-- Cell 16 at j = 65536: u = 27811 + 65536*131072 = 8589962403, B = 4947818344210, arrivals 315/296. -/
theorem cell16_arrivals :
    iter 315 4947818344210 = 1 ∧ iter 296 44530365097889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947818344210 ↔ P 44530365097889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4947818344210 ≠ iter k 44530365097889 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 65536: u = 224419 + 65536*262144 = 17180093603, B = 9895733915410, arrivals 140/167. -/
theorem cell17_arrivals :
    iter 140 9895733915410 = 1 ∧ iter 167 89061605238689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9895733915410 ↔ P 89061605238689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 9895733915410 ≠ iter k 89061605238689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 65536: u = 93347 + 65536*524288 = 34359831715, B = 19791263067922, arrivals 214/195. -/
theorem cell18_arrivals :
    iter 214 19791263067922 = 1 ∧ iter 195 178121367611297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19791263067922 ↔ P 178121367611297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 19791263067922 ≠ iter k 178121367611297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 65536: u = 409824419 + 65536*452984832 = 29687223774371, B = 17099840894037778, arrivals 322/322. -/
theorem cell28_arrivals :
    iter 322 17099840894037778 = 1 ∧ iter 322 153898568046340001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17099840894037778 ↔ P 153898568046340001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 90, value 40808339363. -/
theorem cell28_meet : iter 90 17099840894037778 = iter 90 153898568046340001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 65536: [0, 1, 2, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 75497554 ≠ iter k 679477985 ∧
    iter k 150995602 ≠ iter k 1358960417 ∧
    iter k 301994002 ≠ iter k 2717946017 ∧
    iter k 4947818344210 ≠ iter k 44530365097889 ∧
    iter k 9895733915410 ≠ iter k 89061605238689 ∧
    iter k 19791263067922 ≠ iter k 178121367611297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ65536
