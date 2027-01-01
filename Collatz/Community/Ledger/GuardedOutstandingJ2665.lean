set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2665.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2665, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2665 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2665.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2665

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










/-- Cell 0 at j = 2665: u = 0 + 2665*2 = 5330, B = 3070162, arrivals 147/74. -/
theorem cell0_arrivals :
    iter 147 3070162 = 1 ∧ iter 74 27631457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3070162 ↔ P 27631457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3070162 ≠ iter k 27631457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2665: u = 1 + 2665*4 = 10661, B = 6140818, arrivals 148/186. -/
theorem cell1_arrivals :
    iter 148 6140818 = 1 ∧ iter 186 55267361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6140818 ↔ P 55267361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 6140818 = iter 185 55267361 := by
  decide +kernel
/-- Cell 2 at j = 2665: u = 7 + 2665*8 = 21327, B = 12284434, arrivals 130/149. -/
theorem cell2_arrivals :
    iter 130 12284434 = 1 ∧ iter 149 110559905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12284434 ↔ P 110559905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12284434 ≠ iter k 110559905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2665: u = 11 + 2665*16 = 42651, B = 24567058, arrivals 188/112. -/
theorem cell3_arrivals :
    iter 188 24567058 = 1 ∧ iter 112 221103521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24567058 ↔ P 221103521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 24567058 = iter 187 221103521 := by
  decide +kernel
/-- Cell 4 at j = 2665: u = 19 + 2665*32 = 85299, B = 49132306, arrivals 151/159. -/
theorem cell4_arrivals :
    iter 151 49132306 = 1 ∧ iter 159 442190753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49132306 ↔ P 442190753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 49132306 = iter 158 442190753 := by
  decide +kernel
/-- Cell 5 at j = 2665: u = 3 + 2665*64 = 170563, B = 98244370, arrivals 152/198. -/
theorem cell5_arrivals :
    iter 152 98244370 = 1 ∧ iter 198 884199329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98244370 ↔ P 884199329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 197, value 2. -/
theorem cell5_meet : iter 197 98244370 = iter 197 884199329 := by
  decide +kernel
/-- Cell 6 at j = 2665: u = 99 + 2665*128 = 341219, B = 196542226, arrivals 237/134. -/
theorem cell6_arrivals :
    iter 237 196542226 = 1 ∧ iter 134 1768880033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196542226 ↔ P 1768880033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 196542226 ≠ iter k 1768880033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2665: u = 35 + 2665*256 = 682275, B = 392990482, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 392990482 = 1 ∧ iter 162 3536914337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392990482 ↔ P 3536914337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 59015135. -/
theorem cell7_meet : iter 17 392990482 = iter 17 3536914337 := by
  decide +kernel
/-- Cell 8 at j = 2665: u = 419 + 2665*512 = 1364899, B = 786181906, arrivals 212/212. -/
theorem cell8_arrivals :
    iter 212 786181906 = 1 ∧ iter 212 7075637153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 786181906 ↔ P 7075637153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 44272667. -/
theorem cell8_meet : iter 20 786181906 = iter 20 7075637153 := by
  decide +kernel
/-- Cell 9 at j = 2665: u = 675 + 2665*1024 = 2729635, B = 1572269842, arrivals 118/118. -/
theorem cell9_arrivals :
    iter 118 1572269842 = 1 ∧ iter 118 14150428577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1572269842 ↔ P 14150428577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 44270021. -/
theorem cell9_meet : iter 21 1572269842 = iter 21 14150428577 := by
  decide +kernel
/-- Cell 10 at j = 2665: u = 163 + 2665*2048 = 5458083, B = 3143855890, arrivals 84/157. -/
theorem cell10_arrivals :
    iter 84 3143855890 = 1 ∧ iter 157 28294703009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3143855890 ↔ P 28294703009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3143855890 ≠ iter k 28294703009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2665: u = 1187 + 2665*4096 = 10917027, B = 6288207634, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 6288207634 = 1 ∧ iter 196 56593868705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6288207634 ↔ P 56593868705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 85, value 160076. -/
theorem cell11_meet : iter 85 6288207634 = iter 85 56593868705 := by
  decide +kernel
/-- Cell 12 at j = 2665: u = 7331 + 2665*8192 = 21839011, B = 12579270418, arrivals 159/178. -/
theorem cell12_arrivals :
    iter 159 12579270418 = 1 ∧ iter 178 113213433761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12579270418 ↔ P 113213433761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12579270418 ≠ iter k 113213433761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2665: u = 3235 + 2665*16384 = 43666595, B = 25151958802, arrivals 160/206. -/
theorem cell13_arrivals :
    iter 160 25151958802 = 1 ∧ iter 206 226367629217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25151958802 ↔ P 226367629217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 25151958802 = iter 205 226367629217 := by
  decide +kernel
/-- Cell 14 at j = 2665: u = 11427 + 2665*32768 = 87338147, B = 50306772754, arrivals 226/199. -/
theorem cell14_arrivals :
    iter 226 50306772754 = 1 ∧ iter 199 452760954785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50306772754 ↔ P 452760954785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50306772754 ≠ iter k 452760954785 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2665: u = 27811 + 2665*131072 = 349334691, B = 201216782098, arrivals 90/171. -/
theorem cell16_arrivals :
    iter 90 201216782098 = 1 ∧ iter 171 1810951038881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 201216782098 ↔ P 1810951038881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 201216782098 ≠ iter k 1810951038881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2665: u = 224419 + 2665*262144 = 698838179, B = 402530791186, arrivals 164/240. -/
theorem cell17_arrivals :
    iter 164 402530791186 = 1 ∧ iter 240 3622777120673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 402530791186 ↔ P 3622777120673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 239, value 2. -/
theorem cell17_meet : iter 239 402530791186 = iter 239 3622777120673 := by
  decide +kernel
/-- Cell 18 at j = 2665: u = 93347 + 2665*524288 = 1397320867, B = 804856819474, arrivals 173/306. -/
theorem cell18_arrivals :
    iter 173 804856819474 = 1 ∧ iter 306 7243711375265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804856819474 ↔ P 7243711375265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 804856819474 ≠ iter k 7243711375265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2665: u = 409824419 + 2665*452984832 = 1207614401699, B = 695585895378706, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 695585895378706 = 1 ∧ iter 246 6260273058408353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695585895378706 ↔ P 6260273058408353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 181, value 1982. -/
theorem cell28_meet : iter 181 695585895378706 = iter 181 6260273058408353 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2665: [0, 2, 6, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3070162 ≠ iter k 27631457 ∧
    iter k 12284434 ≠ iter k 110559905 ∧
    iter k 196542226 ≠ iter k 1768880033 ∧
    iter k 3143855890 ≠ iter k 28294703009 ∧
    iter k 12579270418 ≠ iter k 113213433761 ∧
    iter k 50306772754 ≠ iter k 452760954785 ∧
    iter k 201216782098 ≠ iter k 1810951038881 ∧
    iter k 804856819474 ≠ iter k 7243711375265 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2665
