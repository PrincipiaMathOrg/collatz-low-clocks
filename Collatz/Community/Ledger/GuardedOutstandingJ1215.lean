set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1215.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1215, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1215 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1215.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1215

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










/-- Cell 0 at j = 1215: u = 0 + 1215*2 = 2430, B = 1399762, arrivals 157/214. -/
theorem cell0_arrivals :
    iter 157 1399762 = 1 ∧ iter 214 12597857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1399762 ↔ P 12597857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1399762 ≠ iter k 12597857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1215: u = 1 + 1215*4 = 4861, B = 2800018, arrivals 85/150. -/
theorem cell1_arrivals :
    iter 85 2800018 = 1 ∧ iter 150 25200161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2800018 ↔ P 25200161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2800018 ≠ iter k 25200161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1215: u = 7 + 1215*8 = 9727, B = 5602834, arrivals 105/159. -/
theorem cell2_arrivals :
    iter 105 5602834 = 1 ∧ iter 159 50425505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5602834 ↔ P 50425505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 5602834 = iter 158 50425505 := by
  decide +kernel
/-- Cell 3 at j = 1215: u = 11 + 1215*16 = 19451, B = 11203858, arrivals 198/114. -/
theorem cell3_arrivals :
    iter 198 11203858 = 1 ∧ iter 114 100834721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11203858 ↔ P 100834721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 11203858 = iter 197 100834721 := by
  decide +kernel
/-- Cell 4 at j = 1215: u = 19 + 1215*32 = 38899, B = 22405906, arrivals 115/191. -/
theorem cell4_arrivals :
    iter 115 22405906 = 1 ∧ iter 191 201653153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22405906 ↔ P 201653153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 22405906 = iter 190 201653153 := by
  decide +kernel
/-- Cell 5 at j = 1215: u = 3 + 1215*64 = 77763, B = 44791570, arrivals 108/127. -/
theorem cell5_arrivals :
    iter 108 44791570 = 1 ∧ iter 127 403124129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44791570 ↔ P 403124129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 44791570 ≠ iter k 403124129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1215: u = 99 + 1215*128 = 155619, B = 89636626, arrivals 182/98. -/
theorem cell6_arrivals :
    iter 182 89636626 = 1 ∧ iter 98 806729633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89636626 ↔ P 806729633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 89636626 = iter 181 806729633 := by
  decide +kernel
/-- Cell 7 at j = 1215: u = 35 + 1215*256 = 311075, B = 179179282, arrivals 221/221. -/
theorem cell7_arrivals :
    iter 221 179179282 = 1 ∧ iter 221 1612613537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179179282 ↔ P 1612613537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 40360862. -/
theorem cell7_meet : iter 18 179179282 = iter 18 1612613537 := by
  decide +kernel
/-- Cell 8 at j = 1215: u = 419 + 1215*512 = 622499, B = 358559506, arrivals 100/179. -/
theorem cell8_arrivals :
    iter 100 358559506 = 1 ∧ iter 179 3227035553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358559506 ↔ P 3227035553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 358559506 ≠ iter k 3227035553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1215: u = 675 + 1215*1024 = 1244835, B = 717025042, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 717025042 = 1 ∧ iter 112 6453225377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 717025042 ↔ P 6453225377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 5389841. -/
theorem cell9_meet : iter 34 717025042 = iter 34 6453225377 := by
  decide +kernel
/-- Cell 10 at j = 1215: u = 163 + 1215*2048 = 2488483, B = 1433366290, arrivals 140/159. -/
theorem cell10_arrivals :
    iter 140 1433366290 = 1 ∧ iter 159 12900296609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433366290 ↔ P 12900296609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1433366290 ≠ iter k 12900296609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1215: u = 1187 + 1215*4096 = 4977827, B = 2867228434, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 2867228434 = 1 ∧ iter 206 25805055905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2867228434 ↔ P 25805055905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 125, value 695. -/
theorem cell11_meet : iter 125 2867228434 = iter 125 25805055905 := by
  decide +kernel
/-- Cell 12 at j = 1215: u = 7331 + 1215*8192 = 9960611, B = 5737312018, arrivals 115/321. -/
theorem cell12_arrivals :
    iter 115 5737312018 = 1 ∧ iter 321 51635808161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5737312018 ↔ P 51635808161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 320, value 2. -/
theorem cell12_meet : iter 320 5737312018 = iter 320 51635808161 := by
  decide +kernel
/-- Cell 13 at j = 1215: u = 3235 + 1215*16384 = 19909795, B = 11468042002, arrivals 143/135. -/
theorem cell13_arrivals :
    iter 143 11468042002 = 1 ∧ iter 135 103212378017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11468042002 ↔ P 103212378017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 11468042002 = iter 142 103212378017 := by
  decide +kernel
/-- Cell 14 at j = 1215: u = 11427 + 1215*32768 = 39824547, B = 22938939154, arrivals 163/209. -/
theorem cell14_arrivals :
    iter 163 22938939154 = 1 ∧ iter 209 206450452385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22938939154 ↔ P 206450452385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 22938939154 = iter 208 206450452385 := by
  decide +kernel
/-- Cell 16 at j = 1215: u = 27811 + 1215*131072 = 159280291, B = 91745447698, arrivals 230/211. -/
theorem cell16_arrivals :
    iter 230 91745447698 = 1 ∧ iter 211 825709029281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91745447698 ↔ P 825709029281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 91745447698 ≠ iter k 825709029281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1215: u = 224419 + 1215*262144 = 318729379, B = 183588122386, arrivals 174/166. -/
theorem cell17_arrivals :
    iter 174 183588122386 = 1 ∧ iter 166 1652293101473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183588122386 ↔ P 1652293101473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 183588122386 = iter 173 1652293101473 := by
  decide +kernel
/-- Cell 18 at j = 1215: u = 93347 + 1215*524288 = 637103267, B = 366971481874, arrivals 232/194. -/
theorem cell18_arrivals :
    iter 232 366971481874 = 1 ∧ iter 194 3302743336865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366971481874 ↔ P 3302743336865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 231, value 2. -/
theorem cell18_meet : iter 231 366971481874 = iter 231 3302743336865 := by
  decide +kernel
/-- Cell 28 at j = 1215: u = 409824419 + 1215*452984832 = 550786395299, B = 317252963692306, arrivals 256/191. -/
theorem cell28_arrivals :
    iter 256 317252963692306 = 1 ∧ iter 191 2855276673230753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317252963692306 ↔ P 2855276673230753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 317252963692306 ≠ iter k 2855276673230753 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1215: [0, 1, 5, 8, 10, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1399762 ≠ iter k 12597857 ∧
    iter k 2800018 ≠ iter k 25200161 ∧
    iter k 44791570 ≠ iter k 403124129 ∧
    iter k 358559506 ≠ iter k 3227035553 ∧
    iter k 1433366290 ≠ iter k 12900296609 ∧
    iter k 91745447698 ≠ iter k 825709029281 ∧
    iter k 317252963692306 ≠ iter k 2855276673230753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1215
