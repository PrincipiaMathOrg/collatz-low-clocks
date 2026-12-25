set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1238.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1238, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1238 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1238.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1238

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










/-- Cell 0 at j = 1238: u = 0 + 1238*2 = 2476, B = 1426258, arrivals 130/119. -/
theorem cell0_arrivals :
    iter 130 1426258 = 1 ∧ iter 119 12836321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1426258 ↔ P 12836321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1426258 ≠ iter k 12836321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1238: u = 1 + 1238*4 = 4953, B = 2853010, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 2853010 = 1 ∧ iter 101 25677089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2853010 ↔ P 25677089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 2168957. -/
theorem cell1_meet : iter 21 2853010 = iter 21 25677089 := by
  decide +kernel
/-- Cell 2 at j = 1238: u = 7 + 1238*8 = 9911, B = 5708818, arrivals 86/243. -/
theorem cell2_arrivals :
    iter 86 5708818 = 1 ∧ iter 243 51379361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5708818 ↔ P 51379361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5708818 ≠ iter k 51379361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1238: u = 11 + 1238*16 = 19819, B = 11415826, arrivals 103/141. -/
theorem cell3_arrivals :
    iter 103 11415826 = 1 ∧ iter 141 102742433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11415826 ↔ P 102742433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 11415826 = iter 140 102742433 := by
  decide +kernel
/-- Cell 4 at j = 1238: u = 19 + 1238*32 = 39635, B = 22829842, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 22829842 = 1 ∧ iter 104 205468577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22829842 ↔ P 205468577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 38657. -/
theorem cell4_meet : iter 52 22829842 = iter 52 205468577 := by
  decide +kernel
/-- Cell 5 at j = 1238: u = 3 + 1238*64 = 79235, B = 45639442, arrivals 73/135. -/
theorem cell5_arrivals :
    iter 73 45639442 = 1 ∧ iter 135 410754977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45639442 ↔ P 410754977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 134, value 2. -/
theorem cell5_meet : iter 134 45639442 = iter 134 410754977 := by
  decide +kernel
/-- Cell 6 at j = 1238: u = 99 + 1238*128 = 158563, B = 91332370, arrivals 79/144. -/
theorem cell6_arrivals :
    iter 79 91332370 = 1 ∧ iter 144 821991329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91332370 ↔ P 821991329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 91332370 ≠ iter k 821991329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1238: u = 35 + 1238*256 = 316963, B = 182570770, arrivals 183/118. -/
theorem cell7_arrivals :
    iter 183 182570770 = 1 ∧ iter 118 1643136929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182570770 ↔ P 1643136929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 182570770 ≠ iter k 1643136929 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1238: u = 419 + 1238*512 = 634275, B = 365342482, arrivals 249/165. -/
theorem cell8_arrivals :
    iter 249 365342482 = 1 ∧ iter 165 3288082337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365342482 ↔ P 3288082337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 248, value 2. -/
theorem cell8_meet : iter 248 365342482 = iter 248 3288082337 := by
  decide +kernel
/-- Cell 9 at j = 1238: u = 675 + 1238*1024 = 1268387, B = 730590994, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 730590994 = 1 ∧ iter 166 6575318945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730590994 ↔ P 6575318945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 29289674. -/
theorem cell9_meet : iter 30 730590994 = iter 30 6575318945 := by
  decide +kernel
/-- Cell 10 at j = 1238: u = 163 + 1238*2048 = 2535587, B = 1460498194, arrivals 110/94. -/
theorem cell10_arrivals :
    iter 110 1460498194 = 1 ∧ iter 94 13144483745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1460498194 ↔ P 13144483745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 109, value 2. -/
theorem cell10_meet : iter 109 1460498194 = iter 109 13144483745 := by
  decide +kernel
/-- Cell 11 at j = 1238: u = 1187 + 1238*4096 = 5072035, B = 2921492242, arrivals 176/271. -/
theorem cell11_arrivals :
    iter 176 2921492242 = 1 ∧ iter 271 26293430177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2921492242 ↔ P 26293430177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2921492242 ≠ iter k 26293430177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1238: u = 7331 + 1238*8192 = 10149027, B = 5845839634, arrivals 80/169. -/
theorem cell12_arrivals :
    iter 80 5845839634 = 1 ∧ iter 169 52612556705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5845839634 ↔ P 52612556705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5845839634 ≠ iter k 52612556705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1238: u = 3235 + 1238*16384 = 20286627, B = 11685097234, arrivals 189/197. -/
theorem cell13_arrivals :
    iter 189 11685097234 = 1 ∧ iter 197 105165875105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11685097234 ↔ P 105165875105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 11685097234 = iter 196 105165875105 := by
  decide +kernel
/-- Cell 14 at j = 1238: u = 11427 + 1238*32768 = 40578211, B = 23373049618, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 23373049618 = 1 ∧ iter 190 210357446561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23373049618 ↔ P 210357446561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 73, value 123815. -/
theorem cell14_meet : iter 73 23373049618 = iter 73 210357446561 := by
  decide +kernel
/-- Cell 16 at j = 1238: u = 27811 + 1238*131072 = 162294947, B = 93481889554, arrivals 200/192. -/
theorem cell16_arrivals :
    iter 200 93481889554 = 1 ∧ iter 192 841337005985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93481889554 ↔ P 841337005985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 93481889554 = iter 199 841337005985 := by
  decide +kernel
/-- Cell 17 at j = 1238: u = 224419 + 1238*262144 = 324758691, B = 187061006098, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 187061006098 = 1 ∧ iter 174 1683549054881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187061006098 ↔ P 1683549054881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 83, value 26129. -/
theorem cell17_meet : iter 83 187061006098 = iter 83 1683549054881 := by
  decide +kernel
/-- Cell 18 at j = 1238: u = 93347 + 1238*524288 = 649161891, B = 373917249298, arrivals 175/140. -/
theorem cell18_arrivals :
    iter 175 373917249298 = 1 ∧ iter 140 3365255243681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373917249298 ↔ P 3365255243681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 373917249298 ≠ iter k 3365255243681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1238: u = 409824419 + 1238*452984832 = 561205046435, B = 323254106746642, arrivals 180/264. -/
theorem cell28_arrivals :
    iter 180 323254106746642 = 1 ∧ iter 264 2909286960719777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323254106746642 ↔ P 2909286960719777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 263, value 2. -/
theorem cell28_meet : iter 263 323254106746642 = iter 263 2909286960719777 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1238: [0, 2, 6, 7, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1426258 ≠ iter k 12836321 ∧
    iter k 5708818 ≠ iter k 51379361 ∧
    iter k 91332370 ≠ iter k 821991329 ∧
    iter k 182570770 ≠ iter k 1643136929 ∧
    iter k 2921492242 ≠ iter k 26293430177 ∧
    iter k 5845839634 ≠ iter k 52612556705 ∧
    iter k 373917249298 ≠ iter k 3365255243681 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1238
