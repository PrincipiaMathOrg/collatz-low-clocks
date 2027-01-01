set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1237.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1237, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1237 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1237.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1237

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










/-- Cell 0 at j = 1237: u = 0 + 1237*2 = 2474, B = 1425106, arrivals 57/57. -/
theorem cell0_arrivals :
    iter 57 1425106 = 1 ∧ iter 57 12825953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1425106 ↔ P 12825953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 848. -/
theorem cell0_meet : iter 44 1425106 = iter 44 12825953 := by
  decide +kernel
/-- Cell 1 at j = 1237: u = 1 + 1237*4 = 4949, B = 2850706, arrivals 101/153. -/
theorem cell1_arrivals :
    iter 101 2850706 = 1 ∧ iter 153 25656353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2850706 ↔ P 25656353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 2850706 = iter 152 25656353 := by
  decide +kernel
/-- Cell 2 at j = 1237: u = 7 + 1237*8 = 9903, B = 5704210, arrivals 86/197. -/
theorem cell2_arrivals :
    iter 86 5704210 = 1 ∧ iter 197 51337889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5704210 ↔ P 51337889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5704210 ≠ iter k 51337889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1237: u = 11 + 1237*16 = 19803, B = 11406610, arrivals 168/122. -/
theorem cell3_arrivals :
    iter 168 11406610 = 1 ∧ iter 122 102659489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11406610 ↔ P 102659489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 11406610 = iter 167 102659489 := by
  decide +kernel
/-- Cell 4 at j = 1237: u = 19 + 1237*32 = 39603, B = 22811410, arrivals 104/107. -/
theorem cell4_arrivals :
    iter 104 22811410 = 1 ∧ iter 107 205302689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22811410 ↔ P 205302689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22811410 ≠ iter k 205302689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1237: u = 3 + 1237*64 = 79171, B = 45602578, arrivals 189/105. -/
theorem cell5_arrivals :
    iter 189 45602578 = 1 ∧ iter 105 410423201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45602578 ↔ P 410423201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 45602578 = iter 188 410423201 := by
  decide +kernel
/-- Cell 6 at j = 1237: u = 99 + 1237*128 = 158435, B = 91258642, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 91258642 = 1 ∧ iter 125 821327777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91258642 ↔ P 821327777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 524. -/
theorem cell6_meet : iter 103 91258642 = iter 103 821327777 := by
  decide +kernel
/-- Cell 7 at j = 1237: u = 35 + 1237*256 = 316707, B = 182423314, arrivals 191/107. -/
theorem cell7_arrivals :
    iter 191 182423314 = 1 ∧ iter 107 1641809825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182423314 ↔ P 1641809825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 190, value 2. -/
theorem cell7_meet : iter 190 182423314 = iter 190 1641809825 := by
  decide +kernel
/-- Cell 8 at j = 1237: u = 419 + 1237*512 = 633763, B = 365047570, arrivals 211/165. -/
theorem cell8_arrivals :
    iter 211 365047570 = 1 ∧ iter 165 3285428129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365047570 ↔ P 3285428129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 365047570 = iter 210 3285428129 := by
  decide +kernel
/-- Cell 9 at j = 1237: u = 675 + 1237*1024 = 1267363, B = 730001170, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 730001170 = 1 ∧ iter 166 6570010529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730001170 ↔ P 6570010529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 15415850. -/
theorem cell9_meet : iter 23 730001170 = iter 23 6570010529 := by
  decide +kernel
/-- Cell 10 at j = 1237: u = 163 + 1237*2048 = 2533539, B = 1459318546, arrivals 251/251. -/
theorem cell10_arrivals :
    iter 251 1459318546 = 1 ∧ iter 251 13133866913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459318546 ↔ P 13133866913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 120, value 916049. -/
theorem cell10_meet : iter 120 1459318546 = iter 120 13133866913 := by
  decide +kernel
/-- Cell 11 at j = 1237: u = 1187 + 1237*4096 = 5067939, B = 2919132946, arrivals 95/95. -/
theorem cell11_arrivals :
    iter 95 2919132946 = 1 ∧ iter 95 26272196513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2919132946 ↔ P 26272196513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 111086273. -/
theorem cell11_meet : iter 38 2919132946 = iter 38 26272196513 := by
  decide +kernel
/-- Cell 12 at j = 1237: u = 7331 + 1237*8192 = 10140835, B = 5841121042, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 5841121042 = 1 ∧ iter 131 52570089377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5841121042 ↔ P 52570089377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 89, value 752744. -/
theorem cell12_meet : iter 89 5841121042 = iter 89 52570089377 := by
  decide +kernel
/-- Cell 13 at j = 1237: u = 3235 + 1237*16384 = 20270243, B = 11675660050, arrivals 197/162. -/
theorem cell13_arrivals :
    iter 197 11675660050 = 1 ∧ iter 162 105080940449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11675660050 ↔ P 105080940449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11675660050 ≠ iter k 105080940449 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1237: u = 11427 + 1237*32768 = 40545443, B = 23354175250, arrivals 114/190. -/
theorem cell14_arrivals :
    iter 114 23354175250 = 1 ∧ iter 190 210187577249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23354175250 ↔ P 210187577249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 23354175250 = iter 189 210187577249 := by
  decide +kernel
/-- Cell 16 at j = 1237: u = 27811 + 1237*131072 = 162163875, B = 93406392082, arrivals 116/138. -/
theorem cell16_arrivals :
    iter 116 93406392082 = 1 ∧ iter 138 840657528737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93406392082 ↔ P 840657528737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 93406392082 = iter 137 840657528737 := by
  decide +kernel
/-- Cell 17 at j = 1237: u = 224419 + 1237*262144 = 324496547, B = 186910011154, arrivals 174/193. -/
theorem cell17_arrivals :
    iter 174 186910011154 = 1 ∧ iter 193 1682190100385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186910011154 ↔ P 1682190100385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 186910011154 ≠ iter k 1682190100385 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1237: u = 93347 + 1237*524288 = 648637603, B = 373615259410, arrivals 297/118. -/
theorem cell18_arrivals :
    iter 297 373615259410 = 1 ∧ iter 118 3362537334689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373615259410 ↔ P 3362537334689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 373615259410 ≠ iter k 3362537334689 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1237: u = 409824419 + 1237*452984832 = 560752061603, B = 322993187483410, arrivals 272/283. -/
theorem cell28_arrivals :
    iter 272 322993187483410 = 1 ∧ iter 283 2906938687350689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322993187483410 ↔ P 2906938687350689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 322993187483410 ≠ iter k 2906938687350689 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1237: [2, 4, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5704210 ≠ iter k 51337889 ∧
    iter k 22811410 ≠ iter k 205302689 ∧
    iter k 11675660050 ≠ iter k 105080940449 ∧
    iter k 186910011154 ≠ iter k 1682190100385 ∧
    iter k 373615259410 ≠ iter k 3362537334689 ∧
    iter k 322993187483410 ≠ iter k 2906938687350689 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1237
