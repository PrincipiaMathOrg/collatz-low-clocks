set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4162.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4162, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4162 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4162.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4162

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










/-- Cell 0 at j = 4162: u = 0 + 4162*2 = 8324, B = 4794706, arrivals 97/238. -/
theorem cell0_arrivals :
    iter 97 4794706 = 1 ∧ iter 238 43152353 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4794706 ↔ P 43152353 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4794706 ≠ iter k 43152353 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4162: u = 1 + 4162*4 = 16649, B = 9589906, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 9589906 = 1 ∧ iter 82 86309153 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9589906 ↔ P 86309153 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 720056. -/
theorem cell1_meet : iter 18 9589906 = iter 18 86309153 := by
  decide +kernel
/-- Cell 2 at j = 4162: u = 7 + 4162*8 = 33303, B = 19182610, arrivals 72/167. -/
theorem cell2_arrivals :
    iter 72 19182610 = 1 ∧ iter 167 172643489 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19182610 ↔ P 172643489 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19182610 ≠ iter k 172643489 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4162: u = 11 + 4162*16 = 66603, B = 38363410, arrivals 176/100. -/
theorem cell3_arrivals :
    iter 176 38363410 = 1 ∧ iter 100 345270689 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38363410 ↔ P 345270689 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 38363410 = iter 175 345270689 := by
  decide +kernel
/-- Cell 4 at j = 4162: u = 19 + 4162*32 = 133203, B = 76725010, arrivals 69/153. -/
theorem cell4_arrivals :
    iter 69 76725010 = 1 ∧ iter 153 690525089 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76725010 ↔ P 690525089 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 76725010 = iter 152 690525089 := by
  decide +kernel
/-- Cell 5 at j = 4162: u = 3 + 4162*64 = 266371, B = 153429778, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 153429778 = 1 ∧ iter 154 1380868001 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153429778 ↔ P 1380868001 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 373676834. -/
theorem cell5_meet : iter 32 153429778 = iter 32 1380868001 := by
  decide +kernel
/-- Cell 6 at j = 4162: u = 99 + 4162*128 = 532835, B = 306913042, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 306913042 = 1 ∧ iter 114 2762217377 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306913042 ↔ P 2762217377 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 43748486. -/
theorem cell6_meet : iter 25 306913042 = iter 25 2762217377 := by
  decide +kernel
/-- Cell 7 at j = 4162: u = 35 + 4162*256 = 1065507, B = 613732114, arrivals 104/72. -/
theorem cell7_arrivals :
    iter 104 613732114 = 1 ∧ iter 72 5523589025 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613732114 ↔ P 5523589025 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 103, value 2. -/
theorem cell7_meet : iter 103 613732114 = iter 103 5523589025 := by
  decide +kernel
/-- Cell 8 at j = 4162: u = 419 + 4162*512 = 2131363, B = 1227665170, arrivals 257/105. -/
theorem cell8_arrivals :
    iter 257 1227665170 = 1 ∧ iter 105 11048986529 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227665170 ↔ P 11048986529 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 256, value 2. -/
theorem cell8_meet : iter 256 1227665170 = iter 256 11048986529 := by
  decide +kernel
/-- Cell 9 at j = 4162: u = 675 + 4162*1024 = 4262563, B = 2455236370, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2455236370 = 1 ∧ iter 201 22097127329 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2455236370 ↔ P 22097127329 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 249154400. -/
theorem cell9_meet : iter 35 2455236370 = iter 35 22097127329 := by
  decide +kernel
/-- Cell 10 at j = 4162: u = 163 + 4162*2048 = 8523939, B = 4909788946, arrivals 156/159. -/
theorem cell10_arrivals :
    iter 156 4909788946 = 1 ∧ iter 159 44188100513 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4909788946 ↔ P 44188100513 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4909788946 ≠ iter k 44188100513 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4162: u = 1187 + 4162*4096 = 17048739, B = 9820073746, arrivals 76/108. -/
theorem cell11_arrivals :
    iter 76 9820073746 = 1 ∧ iter 108 88380663713 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9820073746 ↔ P 88380663713 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 9820073746 = iter 107 88380663713 := by
  decide +kernel
/-- Cell 12 at j = 4162: u = 7331 + 4162*8192 = 34102435, B = 19643002642, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 19643002642 = 1 ∧ iter 185 176787023777 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19643002642 ↔ P 176787023777 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 63, value 1315460. -/
theorem cell12_meet : iter 63 19643002642 = iter 63 176787023777 := by
  decide +kernel
/-- Cell 13 at j = 4162: u = 3235 + 4162*16384 = 68193443, B = 39279423250, arrivals 121/205. -/
theorem cell13_arrivals :
    iter 121 39279423250 = 1 ∧ iter 205 353514809249 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39279423250 ↔ P 353514809249 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 39279423250 = iter 204 353514809249 := by
  decide +kernel
/-- Cell 14 at j = 4162: u = 11427 + 4162*32768 = 136391843, B = 78561701650, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 78561701650 = 1 ∧ iter 163 707055314849 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78561701650 ↔ P 707055314849 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 32808008. -/
theorem cell14_meet : iter 35 78561701650 = iter 35 707055314849 := by
  decide +kernel
/-- Cell 16 at j = 4162: u = 27811 + 4162*131072 = 545549475, B = 314236497682, arrivals 124/200. -/
theorem cell16_arrivals :
    iter 124 314236497682 = 1 ∧ iter 200 2828128479137 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314236497682 ↔ P 2828128479137 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 314236497682 = iter 199 2828128479137 := by
  decide +kernel
/-- Cell 17 at j = 4162: u = 224419 + 4162*262144 = 1091267747, B = 628570222354, arrivals 125/377. -/
theorem cell17_arrivals :
    iter 125 628570222354 = 1 ∧ iter 377 5657132001185 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628570222354 ↔ P 5657132001185 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 376, value 2. -/
theorem cell17_meet : iter 376 628570222354 = iter 376 5657132001185 := by
  decide +kernel
/-- Cell 18 at j = 4162: u = 93347 + 4162*524288 = 2182180003, B = 1256935681810, arrivals 256/256. -/
theorem cell18_arrivals :
    iter 256 1256935681810 = 1 ∧ iter 256 11312421136289 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256935681810 ↔ P 11312421136289 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 135290. -/
theorem cell18_meet : iter 123 1256935681810 = iter 123 11312421136289 := by
  decide +kernel
/-- Cell 28 at j = 4162: u = 409824419 + 4162*452984832 = 1885732695203, B = 1086182032437010, arrivals 172/172. -/
theorem cell28_arrivals :
    iter 172 1086182032437010 = 1 ∧ iter 172 9775638291933089 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086182032437010 ↔ P 9775638291933089 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 67, value 1515411389. -/
theorem cell28_meet : iter 67 1086182032437010 = iter 67 9775638291933089 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4162: [0, 2, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4794706 ≠ iter k 43152353 ∧
    iter k 19182610 ≠ iter k 172643489 ∧
    iter k 4909788946 ≠ iter k 44188100513 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ4162
