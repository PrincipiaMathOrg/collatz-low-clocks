set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1087.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1087, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1087 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1087.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1087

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










/-- Cell 0 at j = 1087: u = 0 + 1087*2 = 2174, B = 1252306, arrivals 60/122. -/
theorem cell0_arrivals :
    iter 60 1252306 = 1 ∧ iter 122 11270753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252306 ↔ P 11270753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 1252306 = iter 121 11270753 := by
  decide +kernel
/-- Cell 1 at j = 1087: u = 1 + 1087*4 = 4349, B = 2505106, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 2505106 = 1 ∧ iter 107 22545953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2505106 ↔ P 22545953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 6041. -/
theorem cell1_meet : iter 61 2505106 = iter 61 22545953 := by
  decide +kernel
/-- Cell 2 at j = 1087: u = 7 + 1087*8 = 8703, B = 5013010, arrivals 97/62. -/
theorem cell2_arrivals :
    iter 97 5013010 = 1 ∧ iter 62 45117089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5013010 ↔ P 45117089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5013010 ≠ iter k 45117089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1087: u = 11 + 1087*16 = 17403, B = 10024210, arrivals 174/155. -/
theorem cell3_arrivals :
    iter 174 10024210 = 1 ∧ iter 155 90217889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10024210 ↔ P 90217889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10024210 ≠ iter k 90217889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1087: u = 19 + 1087*32 = 34803, B = 20046610, arrivals 126/183. -/
theorem cell4_arrivals :
    iter 126 20046610 = 1 ∧ iter 183 180419489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20046610 ↔ P 180419489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 20046610 ≠ iter k 180419489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1087: u = 3 + 1087*64 = 69571, B = 40072978, arrivals 81/127. -/
theorem cell5_arrivals :
    iter 81 40072978 = 1 ∧ iter 127 360656801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40072978 ↔ P 360656801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 40072978 = iter 126 360656801 := by
  decide +kernel
/-- Cell 6 at j = 1087: u = 99 + 1087*128 = 139235, B = 80199442, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 80199442 = 1 ∧ iter 82 721794977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80199442 ↔ P 721794977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 357248. -/
theorem cell6_meet : iter 30 80199442 = iter 30 721794977 := by
  decide +kernel
/-- Cell 7 at j = 1087: u = 35 + 1087*256 = 278307, B = 160304914, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 160304914 = 1 ∧ iter 140 1442744225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160304914 ↔ P 1442744225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 36109334. -/
theorem cell7_meet : iter 18 160304914 = iter 18 1442744225 := by
  decide +kernel
/-- Cell 8 at j = 1087: u = 419 + 1087*512 = 556963, B = 320810770, arrivals 187/130. -/
theorem cell8_arrivals :
    iter 187 320810770 = 1 ∧ iter 130 2887296929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 320810770 ↔ P 2887296929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 320810770 ≠ iter k 2887296929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1087: u = 675 + 1087*1024 = 1113763, B = 641527570, arrivals 161/131. -/
theorem cell9_arrivals :
    iter 161 641527570 = 1 ∧ iter 131 5773748129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 641527570 ↔ P 5773748129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 160, value 2. -/
theorem cell9_meet : iter 160 641527570 = iter 160 5773748129 := by
  decide +kernel
/-- Cell 10 at j = 1087: u = 163 + 1087*2048 = 2226339, B = 1282371346, arrivals 132/124. -/
theorem cell10_arrivals :
    iter 132 1282371346 = 1 ∧ iter 124 11541342113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282371346 ↔ P 11541342113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 1282371346 = iter 131 11541342113 := by
  decide +kernel
/-- Cell 11 at j = 1087: u = 1187 + 1087*4096 = 4453539, B = 2565238546, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 2565238546 = 1 ∧ iter 209 23087146913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2565238546 ↔ P 23087146913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 111, value 41888. -/
theorem cell11_meet : iter 111 2565238546 = iter 111 23087146913 := by
  decide +kernel
/-- Cell 12 at j = 1087: u = 7331 + 1087*8192 = 8912035, B = 5133332242, arrivals 107/275. -/
theorem cell12_arrivals :
    iter 107 5133332242 = 1 ∧ iter 275 46199990177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5133332242 ↔ P 46199990177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 274, value 2. -/
theorem cell12_meet : iter 274 5133332242 = iter 274 46199990177 := by
  decide +kernel
/-- Cell 13 at j = 1087: u = 3235 + 1087*16384 = 17812643, B = 10260082450, arrivals 135/173. -/
theorem cell13_arrivals :
    iter 135 10260082450 = 1 ∧ iter 173 92340742049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10260082450 ↔ P 92340742049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10260082450 = iter 172 92340742049 := by
  decide +kernel
/-- Cell 14 at j = 1087: u = 11427 + 1087*32768 = 35630243, B = 20523020050, arrivals 120/204. -/
theorem cell14_arrivals :
    iter 120 20523020050 = 1 ∧ iter 204 184707180449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20523020050 ↔ P 184707180449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 20523020050 = iter 203 184707180449 := by
  decide +kernel
/-- Cell 16 at j = 1087: u = 27811 + 1087*131072 = 142503075, B = 82081771282, arrivals 130/138. -/
theorem cell16_arrivals :
    iter 130 82081771282 = 1 ∧ iter 138 738735941537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82081771282 ↔ P 738735941537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 82081771282 = iter 137 738735941537 := by
  decide +kernel
/-- Cell 17 at j = 1087: u = 224419 + 1087*262144 = 285174947, B = 164260769554, arrivals 188/139. -/
theorem cell17_arrivals :
    iter 188 164260769554 = 1 ∧ iter 139 1478346925985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164260769554 ↔ P 1478346925985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 164260769554 ≠ iter k 1478346925985 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1087: u = 93347 + 1087*524288 = 569994403, B = 328316776210, arrivals 151/132. -/
theorem cell18_arrivals :
    iter 151 328316776210 = 1 ∧ iter 132 2954850985889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328316776210 ↔ P 2954850985889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 328316776210 ≠ iter k 2954850985889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1087: u = 409824419 + 1087*452984832 = 492804336803, B = 283855297998610, arrivals 183/202. -/
theorem cell28_arrivals :
    iter 183 283855297998610 = 1 ∧ iter 202 2554697681987489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283855297998610 ↔ P 2554697681987489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 283855297998610 ≠ iter k 2554697681987489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1087: [2, 3, 4, 8, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5013010 ≠ iter k 45117089 ∧
    iter k 10024210 ≠ iter k 90217889 ∧
    iter k 20046610 ≠ iter k 180419489 ∧
    iter k 320810770 ≠ iter k 2887296929 ∧
    iter k 164260769554 ≠ iter k 1478346925985 ∧
    iter k 328316776210 ≠ iter k 2954850985889 ∧
    iter k 283855297998610 ≠ iter k 2554697681987489 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1087
