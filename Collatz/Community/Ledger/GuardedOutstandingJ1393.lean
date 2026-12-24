set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1393.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1393, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1393 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1393.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1393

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










/-- Cell 0 at j = 1393: u = 0 + 1393*2 = 2786, B = 1604818, arrivals 97/162. -/
theorem cell0_arrivals :
    iter 97 1604818 = 1 ∧ iter 162 14443361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1604818 ↔ P 14443361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1604818 ≠ iter k 14443361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1393: u = 1 + 1393*4 = 5573, B = 3210130, arrivals 52/128. -/
theorem cell1_arrivals :
    iter 52 3210130 = 1 ∧ iter 128 28891169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3210130 ↔ P 28891169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 3210130 = iter 127 28891169 := by
  decide +kernel
/-- Cell 2 at j = 1393: u = 7 + 1393*8 = 11151, B = 6423058, arrivals 67/67. -/
theorem cell2_arrivals :
    iter 67 6423058 = 1 ∧ iter 67 57807521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6423058 ↔ P 57807521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 60, value 128. -/
theorem cell2_meet : iter 60 6423058 = iter 60 57807521 := by
  decide +kernel
/-- Cell 3 at j = 1393: u = 11 + 1393*16 = 22299, B = 12844306, arrivals 157/100. -/
theorem cell3_arrivals :
    iter 157 12844306 = 1 ∧ iter 100 115598753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12844306 ↔ P 115598753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12844306 ≠ iter k 115598753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1393: u = 19 + 1393*32 = 44595, B = 25686802, arrivals 101/139. -/
theorem cell4_arrivals :
    iter 101 25686802 = 1 ∧ iter 139 231181217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25686802 ↔ P 231181217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 25686802 = iter 138 231181217 := by
  decide +kernel
/-- Cell 5 at j = 1393: u = 3 + 1393*64 = 89155, B = 51353362, arrivals 178/159. -/
theorem cell5_arrivals :
    iter 178 51353362 = 1 ∧ iter 159 462180257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51353362 ↔ P 462180257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 51353362 ≠ iter k 462180257 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1393: u = 99 + 1393*128 = 178403, B = 102760210, arrivals 103/103. -/
theorem cell6_arrivals :
    iter 103 102760210 = 1 ∧ iter 103 924841889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102760210 ↔ P 924841889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 5438. -/
theorem cell6_meet : iter 57 102760210 = iter 57 924841889 := by
  decide +kernel
/-- Cell 7 at j = 1393: u = 35 + 1393*256 = 356643, B = 205426450, arrivals 169/169. -/
theorem cell7_arrivals :
    iter 169 205426450 = 1 ∧ iter 169 1848838049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205426450 ↔ P 1848838049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 30848762. -/
theorem cell7_meet : iter 17 205426450 = iter 17 1848838049 := by
  decide +kernel
/-- Cell 8 at j = 1393: u = 419 + 1393*512 = 713635, B = 411053842, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 411053842 = 1 ∧ iter 135 3699484577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411053842 ↔ P 3699484577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 34721831. -/
theorem cell8_meet : iter 21 411053842 = iter 21 3699484577 := by
  decide +kernel
/-- Cell 9 at j = 1393: u = 675 + 1393*1024 = 1427107, B = 822013714, arrivals 171/171. -/
theorem cell9_arrivals :
    iter 171 822013714 = 1 ∧ iter 171 7398123425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822013714 ↔ P 7398123425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 34717862. -/
theorem cell9_meet : iter 22 822013714 = iter 22 7398123425 := by
  decide +kernel
/-- Cell 10 at j = 1393: u = 163 + 1393*2048 = 2853027, B = 1643343634, arrivals 145/126. -/
theorem cell10_arrivals :
    iter 145 1643343634 = 1 ∧ iter 126 14790092705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1643343634 ↔ P 14790092705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1643343634 ≠ iter k 14790092705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1393: u = 1187 + 1393*4096 = 5706915, B = 3287183122, arrivals 146/184. -/
theorem cell11_arrivals :
    iter 146 3287183122 = 1 ∧ iter 184 29584648097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3287183122 ↔ P 29584648097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 3287183122 = iter 183 29584648097 := by
  decide +kernel
/-- Cell 12 at j = 1393: u = 7331 + 1393*8192 = 11418787, B = 6577221394, arrivals 174/204. -/
theorem cell12_arrivals :
    iter 174 6577221394 = 1 ∧ iter 204 59194992545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6577221394 ↔ P 59194992545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 6577221394 = iter 203 59194992545 := by
  decide +kernel
/-- Cell 13 at j = 1393: u = 3235 + 1393*16384 = 22826147, B = 13147860754, arrivals 129/262. -/
theorem cell13_arrivals :
    iter 129 13147860754 = 1 ∧ iter 262 118330746785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13147860754 ↔ P 118330746785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13147860754 ≠ iter k 118330746785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1393: u = 11427 + 1393*32768 = 45657251, B = 26298576658, arrivals 176/195. -/
theorem cell14_arrivals :
    iter 176 26298576658 = 1 ∧ iter 195 236687189921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26298576658 ↔ P 236687189921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26298576658 ≠ iter k 236687189921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1393: u = 27811 + 1393*131072 = 182611107, B = 105183997714, arrivals 189/189. -/
theorem cell16_arrivals :
    iter 189 105183997714 = 1 ∧ iter 189 946655979425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105183997714 ↔ P 946655979425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 158311061. -/
theorem cell16_meet : iter 49 105183997714 = iter 49 946655979425 := by
  decide +kernel
/-- Cell 17 at j = 1393: u = 224419 + 1393*262144 = 365391011, B = 210465222418, arrivals 82/144. -/
theorem cell17_arrivals :
    iter 82 210465222418 = 1 ∧ iter 144 1894187001761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210465222418 ↔ P 1894187001761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 210465222418 = iter 143 1894187001761 := by
  decide +kernel
/-- Cell 18 at j = 1393: u = 93347 + 1393*524288 = 730426531, B = 420725681938, arrivals 134/134. -/
theorem cell18_arrivals :
    iter 134 420725681938 = 1 ∧ iter 134 3786531137441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420725681938 ↔ P 3786531137441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 422152481. -/
theorem cell18_meet : iter 48 420725681938 = iter 48 3786531137441 := by
  decide +kernel
/-- Cell 28 at j = 1393: u = 409824419 + 1393*452984832 = 631417695395, B = 363696592547602, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 363696592547602 = 1 ∧ iter 215 3273269332928417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363696592547602 ↔ P 3273269332928417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 56955998837. -/
theorem cell28_meet : iter 38 363696592547602 = iter 38 3273269332928417 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1393: [0, 3, 5, 10, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1604818 ≠ iter k 14443361 ∧
    iter k 12844306 ≠ iter k 115598753 ∧
    iter k 51353362 ≠ iter k 462180257 ∧
    iter k 1643343634 ≠ iter k 14790092705 ∧
    iter k 13147860754 ≠ iter k 118330746785 ∧
    iter k 26298576658 ≠ iter k 236687189921 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1393
