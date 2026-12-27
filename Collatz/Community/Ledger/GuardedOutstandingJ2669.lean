set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2669.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2669, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2669 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2669.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2669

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










/-- Cell 0 at j = 2669: u = 0 + 2669*2 = 5338, B = 3074770, arrivals 128/120. -/
theorem cell0_arrivals :
    iter 128 3074770 = 1 ∧ iter 120 27672929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3074770 ↔ P 27672929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 2. -/
theorem cell0_meet : iter 127 3074770 = iter 127 27672929 := by
  decide +kernel
/-- Cell 1 at j = 2669: u = 1 + 2669*4 = 10677, B = 6150034, arrivals 129/129. -/
theorem cell1_arrivals :
    iter 129 6150034 = 1 ∧ iter 129 55350305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6150034 ↔ P 55350305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 138692. -/
theorem cell1_meet : iter 34 6150034 = iter 34 55350305 := by
  decide +kernel
/-- Cell 2 at j = 2669: u = 7 + 2669*8 = 21359, B = 12302866, arrivals 168/209. -/
theorem cell2_arrivals :
    iter 168 12302866 = 1 ∧ iter 209 110725793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12302866 ↔ P 110725793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12302866 ≠ iter k 110725793 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2669: u = 11 + 2669*16 = 42715, B = 24603922, arrivals 150/215. -/
theorem cell3_arrivals :
    iter 150 24603922 = 1 ∧ iter 215 221435297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24603922 ↔ P 221435297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24603922 ≠ iter k 221435297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2669: u = 19 + 2669*32 = 85427, B = 49206034, arrivals 75/162. -/
theorem cell4_arrivals :
    iter 75 49206034 = 1 ∧ iter 162 442854305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49206034 ↔ P 442854305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49206034 ≠ iter k 442854305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2669: u = 3 + 2669*64 = 170819, B = 98391826, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 98391826 = 1 ∧ iter 152 885526433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98391826 ↔ P 885526433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 1248086. -/
theorem cell5_meet : iter 38 98391826 = iter 38 885526433 := by
  decide +kernel
/-- Cell 6 at j = 2669: u = 99 + 2669*128 = 341731, B = 196837138, arrivals 218/129. -/
theorem cell6_arrivals :
    iter 218 196837138 = 1 ∧ iter 129 1771534241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196837138 ↔ P 1771534241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196837138 ≠ iter k 1771534241 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2669: u = 35 + 2669*256 = 683299, B = 393580306, arrivals 219/130. -/
theorem cell7_arrivals :
    iter 219 393580306 = 1 ∧ iter 130 3542222753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393580306 ↔ P 3542222753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 393580306 ≠ iter k 3542222753 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2669: u = 419 + 2669*512 = 1366947, B = 787361554, arrivals 82/82. -/
theorem cell8_arrivals :
    iter 82 787361554 = 1 ∧ iter 82 7086253985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787361554 ↔ P 7086253985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 1315235. -/
theorem cell8_meet : iter 33 787361554 = iter 33 7086253985 := by
  decide +kernel
/-- Cell 9 at j = 2669: u = 675 + 2669*1024 = 2733731, B = 1574629138, arrivals 156/202. -/
theorem cell9_arrivals :
    iter 156 1574629138 = 1 ∧ iter 202 14171662241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1574629138 ↔ P 14171662241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 201, value 2. -/
theorem cell9_meet : iter 201 1574629138 = iter 201 14171662241 := by
  decide +kernel
/-- Cell 10 at j = 2669: u = 163 + 2669*2048 = 5466275, B = 3148574482, arrivals 165/168. -/
theorem cell10_arrivals :
    iter 165 3148574482 = 1 ∧ iter 168 28337170337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3148574482 ↔ P 28337170337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3148574482 ≠ iter k 28337170337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2669: u = 1187 + 2669*4096 = 10933411, B = 6297644818, arrivals 250/158. -/
theorem cell11_arrivals :
    iter 250 6297644818 = 1 ∧ iter 158 56678803361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6297644818 ↔ P 56678803361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 249, value 2. -/
theorem cell11_meet : iter 249 6297644818 = iter 249 56678803361 := by
  decide +kernel
/-- Cell 12 at j = 2669: u = 7331 + 2669*8192 = 21871779, B = 12598144786, arrivals 224/186. -/
theorem cell12_arrivals :
    iter 224 12598144786 = 1 ∧ iter 186 113383303073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12598144786 ↔ P 113383303073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 12598144786 = iter 223 113383303073 := by
  decide +kernel
/-- Cell 13 at j = 2669: u = 3235 + 2669*16384 = 43732131, B = 25189707538, arrivals 160/187. -/
theorem cell13_arrivals :
    iter 160 25189707538 = 1 ∧ iter 187 226707367841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25189707538 ↔ P 226707367841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25189707538 ≠ iter k 226707367841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2669: u = 11427 + 2669*32768 = 87469219, B = 50382270226, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 50382270226 = 1 ∧ iter 169 453440432033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50382270226 ↔ P 453440432033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 99, value 513587. -/
theorem cell14_meet : iter 99 50382270226 = iter 99 453440432033 := by
  decide +kernel
/-- Cell 16 at j = 2669: u = 27811 + 2669*131072 = 349858979, B = 201518771986, arrivals 182/182. -/
theorem cell16_arrivals :
    iter 182 201518771986 = 1 ∧ iter 182 1813668947873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201518771986 ↔ P 1813668947873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 31558457. -/
theorem cell16_meet : iter 38 201518771986 = iter 38 1813668947873 := by
  decide +kernel
/-- Cell 17 at j = 2669: u = 224419 + 2669*262144 = 699886755, B = 403134770962, arrivals 156/229. -/
theorem cell17_arrivals :
    iter 156 403134770962 = 1 ∧ iter 229 3628212938657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 403134770962 ↔ P 3628212938657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 403134770962 ≠ iter k 3628212938657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2669: u = 93347 + 2669*524288 = 1399418019, B = 806064779026, arrivals 92/141. -/
theorem cell18_arrivals :
    iter 92 806064779026 = 1 ∧ iter 141 7254583011233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806064779026 ↔ P 7254583011233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 806064779026 ≠ iter k 7254583011233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2669: u = 409824419 + 2669*452984832 = 1209426341027, B = 696629572431634, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 696629572431634 = 1 ∧ iter 235 6269666151884705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696629572431634 ↔ P 6269666151884705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 229, value 20. -/
theorem cell28_meet : iter 229 696629572431634 = iter 229 6269666151884705 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2669: [2, 3, 4, 6, 7, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12302866 ≠ iter k 110725793 ∧
    iter k 24603922 ≠ iter k 221435297 ∧
    iter k 49206034 ≠ iter k 442854305 ∧
    iter k 196837138 ≠ iter k 1771534241 ∧
    iter k 393580306 ≠ iter k 3542222753 ∧
    iter k 3148574482 ≠ iter k 28337170337 ∧
    iter k 25189707538 ≠ iter k 226707367841 ∧
    iter k 403134770962 ≠ iter k 3628212938657 ∧
    iter k 806064779026 ≠ iter k 7254583011233 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2669
