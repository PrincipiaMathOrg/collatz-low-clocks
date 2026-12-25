set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2427.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2427, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2427 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2427.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2427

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










/-- Cell 0 at j = 2427: u = 0 + 2427*2 = 4854, B = 2795986, arrivals 112/131. -/
theorem cell0_arrivals :
    iter 112 2795986 = 1 ∧ iter 131 25163873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2795986 ↔ P 25163873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2795986 ≠ iter k 25163873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2427: u = 1 + 2427*4 = 9709, B = 5592466, arrivals 75/178. -/
theorem cell1_arrivals :
    iter 75 5592466 = 1 ∧ iter 178 50332193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5592466 ↔ P 50332193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5592466 ≠ iter k 50332193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2427: u = 7 + 2427*8 = 19423, B = 11187730, arrivals 95/179. -/
theorem cell2_arrivals :
    iter 95 11187730 = 1 ∧ iter 179 100689569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11187730 ↔ P 100689569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 11187730 = iter 178 100689569 := by
  decide +kernel
/-- Cell 3 at j = 2427: u = 11 + 2427*16 = 38843, B = 22373650, arrivals 153/77. -/
theorem cell3_arrivals :
    iter 153 22373650 = 1 ∧ iter 77 201362849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22373650 ↔ P 201362849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 22373650 = iter 152 201362849 := by
  decide +kernel
/-- Cell 4 at j = 2427: u = 19 + 2427*32 = 77683, B = 44745490, arrivals 162/154. -/
theorem cell4_arrivals :
    iter 162 44745490 = 1 ∧ iter 154 402709409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44745490 ↔ P 402709409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 44745490 = iter 161 402709409 := by
  decide +kernel
/-- Cell 5 at j = 2427: u = 3 + 2427*64 = 155331, B = 89470738, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 89470738 = 1 ∧ iter 136 805236641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89470738 ↔ P 805236641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 189155. -/
theorem cell5_meet : iter 39 89470738 = iter 39 805236641 := by
  decide +kernel
/-- Cell 6 at j = 2427: u = 99 + 2427*128 = 310755, B = 178994962, arrivals 164/183. -/
theorem cell6_arrivals :
    iter 164 178994962 = 1 ∧ iter 183 1610954657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178994962 ↔ P 1610954657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 178994962 ≠ iter k 1610954657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2427: u = 35 + 2427*256 = 621347, B = 357895954, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 357895954 = 1 ∧ iter 176 3221063585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357895954 ↔ P 3221063585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 21, value 272084123. -/
theorem cell7_meet : iter 21 357895954 = iter 21 3221063585 := by
  decide +kernel
/-- Cell 8 at j = 2427: u = 419 + 2427*512 = 1243043, B = 715992850, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 715992850 = 1 ∧ iter 131 6443935649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715992850 ↔ P 6443935649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 46136. -/
theorem cell8_meet : iter 90 715992850 = iter 90 6443935649 := by
  decide +kernel
/-- Cell 9 at j = 2427: u = 675 + 2427*1024 = 2485923, B = 1431891730, arrivals 159/159. -/
theorem cell9_arrivals :
    iter 159 1431891730 = 1 ∧ iter 159 12887025569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1431891730 ↔ P 12887025569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 62, value 5178134. -/
theorem cell9_meet : iter 62 1431891730 = iter 62 12887025569 := by
  decide +kernel
/-- Cell 10 at j = 2427: u = 163 + 2427*2048 = 4970659, B = 2863099666, arrivals 160/133. -/
theorem cell10_arrivals :
    iter 160 2863099666 = 1 ∧ iter 133 25767896993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2863099666 ↔ P 25767896993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2863099666 ≠ iter k 25767896993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2427: u = 1187 + 2427*4096 = 9942179, B = 5726695186, arrivals 161/123. -/
theorem cell11_arrivals :
    iter 161 5726695186 = 1 ∧ iter 123 51540256673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5726695186 ↔ P 51540256673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5726695186 = iter 160 51540256673 := by
  decide +kernel
/-- Cell 12 at j = 2427: u = 7331 + 2427*8192 = 19889315, B = 11456245522, arrivals 184/124. -/
theorem cell12_arrivals :
    iter 184 11456245522 = 1 ∧ iter 124 103106209697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11456245522 ↔ P 103106209697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 183, value 2. -/
theorem cell12_meet : iter 183 11456245522 = iter 183 103106209697 := by
  decide +kernel
/-- Cell 13 at j = 2427: u = 3235 + 2427*16384 = 39767203, B = 22905909010, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 22905909010 = 1 ∧ iter 133 206153181089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22905909010 ↔ P 206153181089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 862859. -/
theorem cell13_meet : iter 67 22905909010 = iter 67 206153181089 := by
  decide +kernel
/-- Cell 14 at j = 2427: u = 11427 + 2427*32768 = 79539363, B = 45814673170, arrivals 294/248. -/
theorem cell14_arrivals :
    iter 294 45814673170 = 1 ∧ iter 248 412332058529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45814673170 ↔ P 412332058529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 293, value 2. -/
theorem cell14_meet : iter 293 45814673170 = iter 293 412332058529 := by
  decide +kernel
/-- Cell 16 at j = 2427: u = 27811 + 2427*131072 = 318139555, B = 183248383762, arrivals 74/74. -/
theorem cell16_arrivals :
    iter 74 183248383762 = 1 ∧ iter 74 1649235453857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183248383762 ↔ P 1649235453857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 362790020. -/
theorem cell16_meet : iter 28 183248383762 = iter 28 1649235453857 := by
  decide +kernel
/-- Cell 17 at j = 2427: u = 224419 + 2427*262144 = 636447907, B = 366593994514, arrivals 362/362. -/
theorem cell17_arrivals :
    iter 362 366593994514 = 1 ∧ iter 362 3299345950625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366593994514 ↔ P 3299345950625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 116385995. -/
theorem cell17_meet : iter 56 366593994514 = iter 56 3299345950625 := by
  decide +kernel
/-- Cell 18 at j = 2427: u = 93347 + 2427*524288 = 1272540323, B = 732983226130, arrivals 138/168. -/
theorem cell18_arrivals :
    iter 138 732983226130 = 1 ∧ iter 168 6596849035169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732983226130 ↔ P 6596849035169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 732983226130 = iter 167 6596849035169 := by
  decide +kernel
/-- Cell 28 at j = 2427: u = 409824419 + 2427*452984832 = 1099804011683, B = 633487110729490, arrivals 195/276. -/
theorem cell28_arrivals :
    iter 195 633487110729490 = 1 ∧ iter 276 5701383996565409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633487110729490 ↔ P 5701383996565409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 633487110729490 ≠ iter k 5701383996565409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2427: [0, 1, 6, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2795986 ≠ iter k 25163873 ∧
    iter k 5592466 ≠ iter k 50332193 ∧
    iter k 178994962 ≠ iter k 1610954657 ∧
    iter k 2863099666 ≠ iter k 25767896993 ∧
    iter k 633487110729490 ≠ iter k 5701383996565409 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2427
