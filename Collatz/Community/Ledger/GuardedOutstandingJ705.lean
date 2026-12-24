set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 705.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 705, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 705 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 705.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ705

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










/-- Cell 0 at j = 705: u = 0 + 705*2 = 1410, B = 812242, arrivals 161/172. -/
theorem cell0_arrivals :
    iter 161 812242 = 1 ∧ iter 172 7310177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812242 ↔ P 7310177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 812242 ≠ iter k 7310177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 705: u = 1 + 705*4 = 2821, B = 1624978, arrivals 78/162. -/
theorem cell1_arrivals :
    iter 78 1624978 = 1 ∧ iter 162 14624801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1624978 ↔ P 14624801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 1624978 = iter 161 14624801 := by
  decide +kernel
/-- Cell 2 at j = 705: u = 7 + 705*8 = 5647, B = 3252754, arrivals 63/63. -/
theorem cell2_arrivals :
    iter 63 3252754 = 1 ∧ iter 63 29274785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3252754 ↔ P 29274785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 17408. -/
theorem cell2_meet : iter 44 3252754 = iter 44 29274785 := by
  decide +kernel
/-- Cell 3 at j = 705: u = 11 + 705*16 = 11291, B = 6503698, arrivals 80/99. -/
theorem cell3_arrivals :
    iter 80 6503698 = 1 ∧ iter 99 58533281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6503698 ↔ P 58533281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6503698 ≠ iter k 58533281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 705: u = 19 + 705*32 = 22579, B = 13005586, arrivals 103/100. -/
theorem cell4_arrivals :
    iter 103 13005586 = 1 ∧ iter 100 117050273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13005586 ↔ P 117050273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13005586 ≠ iter k 117050273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 705: u = 3 + 705*64 = 45123, B = 25990930, arrivals 101/177. -/
theorem cell5_arrivals :
    iter 101 25990930 = 1 ∧ iter 177 233918369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25990930 ↔ P 233918369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 176, value 2. -/
theorem cell5_meet : iter 176 25990930 = iter 176 233918369 := by
  decide +kernel
/-- Cell 6 at j = 705: u = 99 + 705*128 = 90339, B = 52035346, arrivals 102/178. -/
theorem cell6_arrivals :
    iter 102 52035346 = 1 ∧ iter 178 468318113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52035346 ↔ P 468318113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 177, value 2. -/
theorem cell6_meet : iter 177 52035346 = iter 177 468318113 := by
  decide +kernel
/-- Cell 7 at j = 705: u = 35 + 705*256 = 180515, B = 103976722, arrivals 168/168. -/
theorem cell7_arrivals :
    iter 168 103976722 = 1 ∧ iter 168 935790497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103976722 ↔ P 935790497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 15614120. -/
theorem cell7_meet : iter 17 103976722 = iter 17 935790497 := by
  decide +kernel
/-- Cell 8 at j = 705: u = 419 + 705*512 = 361379, B = 208154386, arrivals 104/180. -/
theorem cell8_arrivals :
    iter 104 208154386 = 1 ∧ iter 180 1873389473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208154386 ↔ P 1873389473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 208154386 = iter 179 1873389473 := by
  decide +kernel
/-- Cell 9 at j = 705: u = 675 + 705*1024 = 722595, B = 416214802, arrivals 105/124. -/
theorem cell9_arrivals :
    iter 105 416214802 = 1 ∧ iter 124 3745933217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416214802 ↔ P 3745933217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 416214802 ≠ iter k 3745933217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 705: u = 163 + 705*2048 = 1444003, B = 831745810, arrivals 144/125. -/
theorem cell10_arrivals :
    iter 144 831745810 = 1 ∧ iter 125 7485712289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831745810 ↔ P 7485712289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 831745810 ≠ iter k 7485712289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 705: u = 1187 + 705*4096 = 2888867, B = 1663987474, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 1663987474 = 1 ∧ iter 110 14975887265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1663987474 ↔ P 14975887265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 50032424. -/
theorem cell11_meet : iter 32 1663987474 = iter 32 14975887265 := by
  decide +kernel
/-- Cell 12 at j = 705: u = 7331 + 705*8192 = 5782691, B = 3330830098, arrivals 73/192. -/
theorem cell12_arrivals :
    iter 73 3330830098 = 1 ∧ iter 192 29977470881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3330830098 ↔ P 29977470881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3330830098 ≠ iter k 29977470881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 705: u = 3235 + 705*16384 = 11553955, B = 6655078162, arrivals 239/239. -/
theorem cell13_arrivals :
    iter 239 6655078162 = 1 ∧ iter 239 59895703457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6655078162 ↔ P 59895703457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 57, value 28523468. -/
theorem cell13_meet : iter 57 6655078162 = iter 57 59895703457 := by
  decide +kernel
/-- Cell 14 at j = 705: u = 11427 + 705*32768 = 23112867, B = 13313011474, arrivals 175/213. -/
theorem cell14_arrivals :
    iter 175 13313011474 = 1 ∧ iter 213 119817103265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13313011474 ↔ P 119817103265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 13313011474 = iter 212 119817103265 := by
  decide +kernel
/-- Cell 16 at j = 705: u = 27811 + 705*131072 = 92433571, B = 53241736978, arrivals 96/115. -/
theorem cell16_arrivals :
    iter 96 53241736978 = 1 ∧ iter 115 479175632801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53241736978 ↔ P 479175632801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 53241736978 ≠ iter k 479175632801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 705: u = 224419 + 705*262144 = 185035939, B = 106580700946, arrivals 116/178. -/
theorem cell17_arrivals :
    iter 116 106580700946 = 1 ∧ iter 178 959226308513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106580700946 ↔ P 959226308513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 106580700946 = iter 177 959226308513 := by
  decide +kernel
/-- Cell 18 at j = 705: u = 93347 + 705*524288 = 369716387, B = 212956638994, arrivals 163/114. -/
theorem cell18_arrivals :
    iter 163 212956638994 = 1 ∧ iter 114 1916609750945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212956638994 ↔ P 1916609750945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 212956638994 ≠ iter k 1916609750945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 705: u = 409824419 + 705*452984832 = 319764130979, B = 184184139443986, arrivals 119/222. -/
theorem cell28_arrivals :
    iter 119 184184139443986 = 1 ∧ iter 222 1657657254995873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184184139443986 ↔ P 1657657254995873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 184184139443986 ≠ iter k 1657657254995873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 705: [0, 3, 4, 9, 10, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 812242 ≠ iter k 7310177 ∧
    iter k 6503698 ≠ iter k 58533281 ∧
    iter k 13005586 ≠ iter k 117050273 ∧
    iter k 416214802 ≠ iter k 3745933217 ∧
    iter k 831745810 ≠ iter k 7485712289 ∧
    iter k 3330830098 ≠ iter k 29977470881 ∧
    iter k 53241736978 ≠ iter k 479175632801 ∧
    iter k 212956638994 ≠ iter k 1916609750945 ∧
    iter k 184184139443986 ≠ iter k 1657657254995873 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ705
