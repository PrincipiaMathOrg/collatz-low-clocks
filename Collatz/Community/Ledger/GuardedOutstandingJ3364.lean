set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3364.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3364, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3364 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3364.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3364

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










/-- Cell 0 at j = 3364: u = 0 + 3364*2 = 6728, B = 3875410, arrivals 114/179. -/
theorem cell0_arrivals :
    iter 114 3875410 = 1 ∧ iter 179 34878689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3875410 ↔ P 34878689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3875410 ≠ iter k 34878689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3364: u = 1 + 3364*4 = 13457, B = 7751314, arrivals 66/104. -/
theorem cell1_arrivals :
    iter 66 7751314 = 1 ∧ iter 104 69761825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7751314 ↔ P 69761825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 7751314 = iter 103 69761825 := by
  decide +kernel
/-- Cell 2 at j = 3364: u = 7 + 3364*8 = 26919, B = 15505426, arrivals 89/181. -/
theorem cell2_arrivals :
    iter 89 15505426 = 1 ∧ iter 181 139548833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15505426 ↔ P 139548833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 15505426 = iter 180 139548833 := by
  decide +kernel
/-- Cell 3 at j = 3364: u = 11 + 3364*16 = 53835, B = 31009042, arrivals 228/152. -/
theorem cell3_arrivals :
    iter 228 31009042 = 1 ∧ iter 152 279081377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31009042 ↔ P 279081377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 227, value 2. -/
theorem cell3_meet : iter 227 31009042 = iter 227 279081377 := by
  decide +kernel
/-- Cell 4 at j = 3364: u = 19 + 3364*32 = 107667, B = 62016274, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 62016274 = 1 ∧ iter 126 558146465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62016274 ↔ P 558146465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 21, value 5238533. -/
theorem cell4_meet : iter 21 62016274 = iter 21 558146465 := by
  decide +kernel
/-- Cell 5 at j = 3364: u = 3 + 3364*64 = 215299, B = 124012306, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 124012306 = 1 ∧ iter 108 1116110753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124012306 ↔ P 1116110753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 932195. -/
theorem cell5_meet : iter 34 124012306 = iter 34 1116110753 := by
  decide +kernel
/-- Cell 6 at j = 3364: u = 99 + 3364*128 = 430691, B = 248078098, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 248078098 = 1 ∧ iter 82 2232702881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248078098 ↔ P 2232702881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 55316. -/
theorem cell6_meet : iter 47 248078098 = iter 47 2232702881 := by
  decide +kernel
/-- Cell 7 at j = 3364: u = 35 + 3364*256 = 861219, B = 496062226, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 496062226 = 1 ∧ iter 110 4464560033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496062226 ↔ P 4464560033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49662236. -/
theorem cell7_meet : iter 16 496062226 = iter 16 4464560033 := by
  decide +kernel
/-- Cell 8 at j = 3364: u = 419 + 3364*512 = 1722787, B = 992325394, arrivals 233/187. -/
theorem cell8_arrivals :
    iter 233 992325394 = 1 ∧ iter 187 8930928545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992325394 ↔ P 8930928545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 232, value 2. -/
theorem cell8_meet : iter 232 992325394 = iter 232 8930928545 := by
  decide +kernel
/-- Cell 9 at j = 3364: u = 675 + 3364*1024 = 3445411, B = 1984556818, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1984556818 = 1 ∧ iter 188 17861011361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1984556818 ↔ P 17861011361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 60, value 118136. -/
theorem cell9_meet : iter 60 1984556818 = iter 60 17861011361 := by
  decide +kernel
/-- Cell 10 at j = 3364: u = 163 + 3364*2048 = 6889635, B = 3968429842, arrivals 151/235. -/
theorem cell10_arrivals :
    iter 151 3968429842 = 1 ∧ iter 235 35715868577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3968429842 ↔ P 35715868577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 234, value 2. -/
theorem cell10_meet : iter 234 3968429842 = iter 234 35715868577 := by
  decide +kernel
/-- Cell 11 at j = 3364: u = 1187 + 3364*4096 = 13780131, B = 7937355538, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 7937355538 = 1 ∧ iter 152 71436199841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7937355538 ↔ P 71436199841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 125713235. -/
theorem cell11_meet : iter 25 7937355538 = iter 25 71436199841 := by
  decide +kernel
/-- Cell 12 at j = 3364: u = 7331 + 3364*8192 = 27565219, B = 15877566226, arrivals 88/237. -/
theorem cell12_arrivals :
    iter 88 15877566226 = 1 ∧ iter 237 142898096033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15877566226 ↔ P 142898096033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15877566226 ≠ iter k 142898096033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3364: u = 3235 + 3364*16384 = 55119011, B = 31748550418, arrivals 154/192. -/
theorem cell13_arrivals :
    iter 154 31748550418 = 1 ∧ iter 192 285736953761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31748550418 ↔ P 285736953761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 31748550418 = iter 191 285736953761 := by
  decide +kernel
/-- Cell 14 at j = 3364: u = 11427 + 3364*32768 = 110242979, B = 63499955986, arrivals 239/239. -/
theorem cell14_arrivals :
    iter 239 63499955986 = 1 ∧ iter 239 571499603873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63499955986 ↔ P 571499603873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 163, value 587. -/
theorem cell14_meet : iter 163 63499955986 = iter 163 571499603873 := by
  decide +kernel
/-- Cell 16 at j = 3364: u = 27811 + 3364*131072 = 440954019, B = 253989515026, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 253989515026 = 1 ∧ iter 195 2285905635233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253989515026 ↔ P 2285905635233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 189, value 20. -/
theorem cell16_meet : iter 189 253989515026 = iter 189 2285905635233 := by
  decide +kernel
/-- Cell 17 at j = 3364: u = 224419 + 3364*262144 = 882076835, B = 508076257042, arrivals 204/242. -/
theorem cell17_arrivals :
    iter 204 508076257042 = 1 ∧ iter 242 4572686313377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508076257042 ↔ P 4572686313377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 508076257042 = iter 241 4572686313377 := by
  decide +kernel
/-- Cell 18 at j = 3364: u = 93347 + 3364*524288 = 1763798179, B = 1015947751186, arrivals 121/121. -/
theorem cell18_arrivals :
    iter 121 1015947751186 = 1 ∧ iter 121 9143529760673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015947751186 ↔ P 9143529760673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 113265902. -/
theorem cell18_meet : iter 48 1015947751186 = iter 48 9143529760673 := by
  decide +kernel
/-- Cell 28 at j = 3364: u = 409824419 + 3364*452984832 = 1524250799267, B = 877968460377874, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 877968460377874 = 1 ∧ iter 210 7901716143400865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877968460377874 ↔ P 7901716143400865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 391531508939. -/
theorem cell28_meet : iter 46 877968460377874 = iter 46 7901716143400865 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3364: [0, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3875410 ≠ iter k 34878689 ∧
    iter k 15877566226 ≠ iter k 142898096033 :=
  ⟨cell0_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3364
