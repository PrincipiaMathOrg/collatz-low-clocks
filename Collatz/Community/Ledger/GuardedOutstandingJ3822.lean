set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3822.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3822, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3822 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3822.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3822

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










/-- Cell 0 at j = 3822: u = 0 + 3822*2 = 7644, B = 4403026, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4403026 = 1 ∧ iter 119 39627233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4403026 ↔ P 39627233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 272054. -/
theorem cell0_meet : iter 69 4403026 = iter 69 39627233 := by
  decide +kernel
/-- Cell 1 at j = 3822: u = 1 + 3822*4 = 15289, B = 8806546, arrivals 101/158. -/
theorem cell1_arrivals :
    iter 101 8806546 = 1 ∧ iter 158 79258913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8806546 ↔ P 79258913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8806546 ≠ iter k 79258913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3822: u = 7 + 3822*8 = 30583, B = 17615890, arrivals 224/129. -/
theorem cell2_arrivals :
    iter 224 17615890 = 1 ∧ iter 129 158543009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17615890 ↔ P 158543009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17615890 ≠ iter k 158543009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3822: u = 11 + 3822*16 = 61163, B = 35229970, arrivals 133/103. -/
theorem cell3_arrivals :
    iter 133 35229970 = 1 ∧ iter 103 317069729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35229970 ↔ P 317069729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 35229970 = iter 132 317069729 := by
  decide +kernel
/-- Cell 4 at j = 3822: u = 19 + 3822*32 = 122323, B = 70458130, arrivals 66/104. -/
theorem cell4_arrivals :
    iter 66 70458130 = 1 ∧ iter 104 634123169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70458130 ↔ P 634123169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 103, value 2. -/
theorem cell4_meet : iter 103 70458130 = iter 103 634123169 := by
  decide +kernel
/-- Cell 5 at j = 3822: u = 3 + 3822*64 = 244611, B = 140896018, arrivals 105/162. -/
theorem cell5_arrivals :
    iter 105 140896018 = 1 ∧ iter 162 1268064161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140896018 ↔ P 1268064161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140896018 ≠ iter k 1268064161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3822: u = 99 + 3822*128 = 489315, B = 281845522, arrivals 106/190. -/
theorem cell6_arrivals :
    iter 106 281845522 = 1 ∧ iter 190 2536609697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281845522 ↔ P 2536609697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 281845522 = iter 189 2536609697 := by
  decide +kernel
/-- Cell 7 at j = 3822: u = 35 + 3822*256 = 978467, B = 563597074, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 563597074 = 1 ∧ iter 107 5072373665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563597074 ↔ P 5072373665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 2231588. -/
theorem cell7_meet : iter 27 563597074 = iter 27 5072373665 := by
  decide +kernel
/-- Cell 8 at j = 3822: u = 419 + 3822*512 = 1957283, B = 1127395090, arrivals 230/230. -/
theorem cell8_arrivals :
    iter 230 1127395090 = 1 ∧ iter 230 10146555809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127395090 ↔ P 10146555809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 126975161. -/
theorem cell8_meet : iter 19 1127395090 = iter 19 10146555809 := by
  decide +kernel
/-- Cell 9 at j = 3822: u = 675 + 3822*1024 = 3914403, B = 2254696210, arrivals 139/109. -/
theorem cell9_arrivals :
    iter 139 2254696210 = 1 ∧ iter 109 20292265889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2254696210 ↔ P 20292265889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 2254696210 = iter 138 20292265889 := by
  decide +kernel
/-- Cell 10 at j = 3822: u = 163 + 3822*2048 = 7827619, B = 4508708626, arrivals 121/305. -/
theorem cell10_arrivals :
    iter 121 4508708626 = 1 ∧ iter 305 40578377633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4508708626 ↔ P 40578377633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 304, value 2. -/
theorem cell10_meet : iter 304 4508708626 = iter 304 40578377633 := by
  decide +kernel
/-- Cell 11 at j = 3822: u = 1187 + 3822*4096 = 15656099, B = 9017913106, arrivals 168/195. -/
theorem cell11_arrivals :
    iter 168 9017913106 = 1 ∧ iter 195 81161217953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9017913106 ↔ P 81161217953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9017913106 ≠ iter k 81161217953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3822: u = 7331 + 3822*8192 = 31317155, B = 18038681362, arrivals 112/234. -/
theorem cell12_arrivals :
    iter 112 18038681362 = 1 ∧ iter 234 162348132257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18038681362 ↔ P 162348132257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 233, value 2. -/
theorem cell12_meet : iter 233 18038681362 = iter 233 162348132257 := by
  decide +kernel
/-- Cell 13 at j = 3822: u = 3235 + 3822*16384 = 62622883, B = 36070780690, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 36070780690 = 1 ∧ iter 189 324637026209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36070780690 ↔ P 324637026209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 4131938. -/
theorem cell13_meet : iter 86 36070780690 = iter 86 324637026209 := by
  decide +kernel
/-- Cell 14 at j = 3822: u = 11427 + 3822*32768 = 125250723, B = 72144416530, arrivals 198/198. -/
theorem cell14_arrivals :
    iter 198 72144416530 = 1 ∧ iter 198 649299748769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72144416530 ↔ P 649299748769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 38. -/
theorem cell14_meet : iter 183 72144416530 = iter 183 649299748769 := by
  decide +kernel
/-- Cell 16 at j = 3822: u = 27811 + 3822*131072 = 500984995, B = 288567357202, arrivals 219/173. -/
theorem cell16_arrivals :
    iter 219 288567357202 = 1 ∧ iter 173 2597106214817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288567357202 ↔ P 2597106214817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 288567357202 = iter 218 2597106214817 := by
  decide +kernel
/-- Cell 17 at j = 3822: u = 224419 + 3822*262144 = 1002138787, B = 577231941394, arrivals 239/155. -/
theorem cell17_arrivals :
    iter 239 577231941394 = 1 ∧ iter 155 5195087472545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577231941394 ↔ P 5195087472545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 577231941394 = iter 238 5195087472545 := by
  decide +kernel
/-- Cell 18 at j = 3822: u = 93347 + 3822*524288 = 2003922083, B = 1154259119890, arrivals 148/164. -/
theorem cell18_arrivals :
    iter 148 1154259119890 = 1 ∧ iter 164 10388332079009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154259119890 ↔ P 10388332079009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 163, value 2. -/
theorem cell18_meet : iter 163 1154259119890 = iter 163 10388332079009 := by
  decide +kernel
/-- Cell 28 at j = 3822: u = 409824419 + 3822*452984832 = 1731717852323, B = 997469482938130, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 997469482938130 = 1 ∧ iter 234 8977225346443169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 997469482938130 ↔ P 8977225346443169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 263598927752. -/
theorem cell28_meet : iter 42 997469482938130 = iter 42 8977225346443169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3822: [1, 2, 5, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8806546 ≠ iter k 79258913 ∧
    iter k 17615890 ≠ iter k 158543009 ∧
    iter k 140896018 ≠ iter k 1268064161 ∧
    iter k 9017913106 ≠ iter k 81161217953 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3822
