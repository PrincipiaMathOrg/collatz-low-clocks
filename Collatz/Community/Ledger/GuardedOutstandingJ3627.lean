set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3627.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3627, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3627 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3627.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3627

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










/-- Cell 0 at j = 3627: u = 0 + 3627*2 = 7254, B = 4178386, arrivals 76/119. -/
theorem cell0_arrivals :
    iter 76 4178386 = 1 ∧ iter 119 37605473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4178386 ↔ P 37605473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4178386 ≠ iter k 37605473 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3627: u = 1 + 3627*4 = 14509, B = 8357266, arrivals 93/196. -/
theorem cell1_arrivals :
    iter 93 8357266 = 1 ∧ iter 196 75215393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8357266 ↔ P 75215393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8357266 ≠ iter k 75215393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3627: u = 7 + 3627*8 = 29023, B = 16717330, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 16717330 = 1 ∧ iter 121 150455969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16717330 ↔ P 150455969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 57, value 71651. -/
theorem cell2_meet : iter 57 16717330 = iter 57 150455969 := by
  decide +kernel
/-- Cell 3 at j = 3627: u = 11 + 3627*16 = 58043, B = 33432850, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 33432850 = 1 ∧ iter 106 300895649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33432850 ↔ P 300895649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 893558. -/
theorem cell3_meet : iter 29 33432850 = iter 29 300895649 := by
  decide +kernel
/-- Cell 4 at j = 3627: u = 19 + 3627*32 = 116083, B = 66863890, arrivals 245/96. -/
theorem cell4_arrivals :
    iter 245 66863890 = 1 ∧ iter 96 601775009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66863890 ↔ P 601775009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66863890 ≠ iter k 601775009 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3627: u = 3 + 3627*64 = 232131, B = 133707538, arrivals 146/154. -/
theorem cell5_arrivals :
    iter 146 133707538 = 1 ∧ iter 154 1203367841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133707538 ↔ P 1203367841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 133707538 = iter 153 1203367841 := by
  decide +kernel
/-- Cell 6 at j = 3627: u = 99 + 3627*128 = 464355, B = 267468562, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 267468562 = 1 ∧ iter 155 2407217057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267468562 ↔ P 2407217057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 19062965. -/
theorem cell6_meet : iter 26 267468562 = iter 26 2407217057 := by
  decide +kernel
/-- Cell 7 at j = 3627: u = 35 + 3627*256 = 928547, B = 534843154, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 534843154 = 1 ∧ iter 183 4813588385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534843154 ↔ P 4813588385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 271070084. -/
theorem cell7_meet : iter 20 534843154 = iter 20 4813588385 := by
  decide +kernel
/-- Cell 8 at j = 3627: u = 419 + 3627*512 = 1857443, B = 1069887250, arrivals 184/130. -/
theorem cell8_arrivals :
    iter 184 1069887250 = 1 ∧ iter 130 9628985249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069887250 ↔ P 9628985249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 1069887250 = iter 183 9628985249 := by
  decide +kernel
/-- Cell 9 at j = 3627: u = 675 + 3627*1024 = 3714723, B = 2139680530, arrivals 131/101. -/
theorem cell9_arrivals :
    iter 131 2139680530 = 1 ∧ iter 101 19257124769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2139680530 ↔ P 19257124769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 130, value 2. -/
theorem cell9_meet : iter 130 2139680530 = iter 130 19257124769 := by
  decide +kernel
/-- Cell 10 at j = 3627: u = 163 + 3627*2048 = 7428259, B = 4278677266, arrivals 113/132. -/
theorem cell10_arrivals :
    iter 113 4278677266 = 1 ∧ iter 132 38508095393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4278677266 ↔ P 38508095393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4278677266 ≠ iter k 38508095393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3627: u = 1187 + 3627*4096 = 14857379, B = 8557850386, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8557850386 = 1 ∧ iter 206 77020653473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8557850386 ↔ P 77020653473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 38252. -/
theorem cell11_meet : iter 78 8557850386 = iter 78 77020653473 := by
  decide +kernel
/-- Cell 12 at j = 3627: u = 7331 + 3627*8192 = 29719715, B = 17118555922, arrivals 207/131. -/
theorem cell12_arrivals :
    iter 207 17118555922 = 1 ∧ iter 131 154067003297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17118555922 ↔ P 154067003297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17118555922 = iter 206 154067003297 := by
  decide +kernel
/-- Cell 13 at j = 3627: u = 3235 + 3627*16384 = 59428003, B = 34230529810, arrivals 135/135. -/
theorem cell13_arrivals :
    iter 135 34230529810 = 1 ∧ iter 135 308074768289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34230529810 ↔ P 308074768289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 106, value 911. -/
theorem cell13_meet : iter 106 34230529810 = iter 106 308074768289 := by
  decide +kernel
/-- Cell 14 at j = 3627: u = 11427 + 3627*32768 = 118860963, B = 68463914770, arrivals 106/266. -/
theorem cell14_arrivals :
    iter 106 68463914770 = 1 ∧ iter 266 616175232929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68463914770 ↔ P 616175232929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 265, value 2. -/
theorem cell14_meet : iter 265 68463914770 = iter 265 616175232929 := by
  decide +kernel
/-- Cell 16 at j = 3627: u = 27811 + 3627*131072 = 475425955, B = 273845350162, arrivals 138/138. -/
theorem cell16_arrivals :
    iter 138 273845350162 = 1 ∧ iter 138 2464608151457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273845350162 ↔ P 2464608151457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 72368471. -/
theorem cell16_meet : iter 42 273845350162 = iter 42 2464608151457 := by
  decide +kernel
/-- Cell 17 at j = 3627: u = 224419 + 3627*262144 = 951020707, B = 547787927314, arrivals 109/231. -/
theorem cell17_arrivals :
    iter 109 547787927314 = 1 ∧ iter 231 4930091345825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547787927314 ↔ P 4930091345825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 547787927314 = iter 230 4930091345825 := by
  decide +kernel
/-- Cell 18 at j = 3627: u = 93347 + 3627*524288 = 1901685923, B = 1095371091730, arrivals 156/140. -/
theorem cell18_arrivals :
    iter 156 1095371091730 = 1 ∧ iter 140 9858339825569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095371091730 ↔ P 9858339825569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1095371091730 = iter 155 9858339825569 := by
  decide +kernel
/-- Cell 28 at j = 3627: u = 409824419 + 3627*452984832 = 1643385810083, B = 946590226607890, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 946590226607890 = 1 ∧ iter 264 8519312039471009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 946590226607890 ↔ P 8519312039471009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 165, value 80777. -/
theorem cell28_meet : iter 165 946590226607890 = iter 165 8519312039471009 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3627: [0, 1, 4, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4178386 ≠ iter k 37605473 ∧
    iter k 8357266 ≠ iter k 75215393 ∧
    iter k 66863890 ≠ iter k 601775009 ∧
    iter k 4278677266 ≠ iter k 38508095393 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3627
