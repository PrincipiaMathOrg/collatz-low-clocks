set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 416.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 416, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 416 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 416.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ416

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










/-- Cell 0 at j = 416: u = 0 + 416*2 = 832, B = 479314, arrivals 138/138. -/
theorem cell0_arrivals :
    iter 138 479314 = 1 ∧ iter 138 4313825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479314 ↔ P 4313825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 290. -/
theorem cell0_meet : iter 63 479314 = iter 63 4313825 := by
  decide +kernel
/-- Cell 1 at j = 416: u = 1 + 416*4 = 1665, B = 959122, arrivals 50/74. -/
theorem cell1_arrivals :
    iter 50 959122 = 1 ∧ iter 74 8632097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959122 ↔ P 8632097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 959122 = iter 73 8632097 := by
  decide +kernel
/-- Cell 2 at j = 416: u = 7 + 416*8 = 3335, B = 1921042, arrivals 83/151. -/
theorem cell2_arrivals :
    iter 83 1921042 = 1 ∧ iter 151 17289377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1921042 ↔ P 17289377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 1921042 = iter 150 17289377 := by
  decide +kernel
/-- Cell 3 at j = 416: u = 11 + 416*16 = 6667, B = 3840274, arrivals 95/95. -/
theorem cell3_arrivals :
    iter 95 3840274 = 1 ∧ iter 95 34562465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3840274 ↔ P 34562465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 54803. -/
theorem cell3_meet : iter 41 3840274 = iter 41 34562465 := by
  decide +kernel
/-- Cell 4 at j = 416: u = 19 + 416*32 = 13331, B = 7678738, arrivals 85/180. -/
theorem cell4_arrivals :
    iter 85 7678738 = 1 ∧ iter 180 69108641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7678738 ↔ P 69108641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7678738 ≠ iter k 69108641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 416: u = 3 + 416*64 = 26627, B = 15337234, arrivals 124/162. -/
theorem cell5_arrivals :
    iter 124 15337234 = 1 ∧ iter 162 138035105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15337234 ↔ P 138035105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 161, value 2. -/
theorem cell5_meet : iter 161 15337234 = iter 161 138035105 := by
  decide +kernel
/-- Cell 6 at j = 416: u = 99 + 416*128 = 53347, B = 30727954, arrivals 98/98. -/
theorem cell6_arrivals :
    iter 98 30727954 = 1 ∧ iter 98 276551585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30727954 ↔ P 276551585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 20837. -/
theorem cell6_meet : iter 66 30727954 = iter 66 276551585 := by
  decide +kernel
/-- Cell 7 at j = 416: u = 35 + 416*256 = 106531, B = 61361938, arrivals 183/183. -/
theorem cell7_arrivals :
    iter 183 61361938 = 1 ∧ iter 183 552257441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61361938 ↔ P 552257441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6143123. -/
theorem cell7_meet : iter 16 61361938 = iter 16 552257441 := by
  decide +kernel
/-- Cell 8 at j = 416: u = 419 + 416*512 = 213411, B = 122924818, arrivals 73/73. -/
theorem cell8_arrivals :
    iter 73 122924818 = 1 ∧ iter 73 1106323361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122924818 ↔ P 1106323361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9229772. -/
theorem cell8_meet : iter 18 122924818 = iter 18 1106323361 := by
  decide +kernel
/-- Cell 9 at j = 416: u = 675 + 416*1024 = 426659, B = 245755666, arrivals 90/231. -/
theorem cell9_arrivals :
    iter 90 245755666 = 1 ∧ iter 231 2211800993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245755666 ↔ P 2211800993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 245755666 ≠ iter k 2211800993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 416: u = 163 + 416*2048 = 852131, B = 490827538, arrivals 64/129. -/
theorem cell10_arrivals :
    iter 64 490827538 = 1 ∧ iter 129 4417447841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490827538 ↔ P 4417447841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 490827538 ≠ iter k 4417447841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 416: u = 1187 + 416*4096 = 1705123, B = 982150930, arrivals 84/187. -/
theorem cell11_arrivals :
    iter 84 982150930 = 1 ∧ iter 187 8839358369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982150930 ↔ P 8839358369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 982150930 ≠ iter k 8839358369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 416: u = 7331 + 416*8192 = 3415203, B = 1967157010, arrivals 169/272. -/
theorem cell12_arrivals :
    iter 169 1967157010 = 1 ∧ iter 272 17704413089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1967157010 ↔ P 17704413089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1967157010 ≠ iter k 17704413089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 416: u = 3235 + 416*16384 = 6818979, B = 3927731986, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 3927731986 = 1 ∧ iter 146 35349587873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3927731986 ↔ P 35349587873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 93, value 94907. -/
theorem cell13_meet : iter 93 3927731986 = iter 93 35349587873 := by
  decide +kernel
/-- Cell 14 at j = 416: u = 11427 + 416*32768 = 13642915, B = 7858319122, arrivals 339/147. -/
theorem cell14_arrivals :
    iter 339 7858319122 = 1 ∧ iter 147 70724872097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7858319122 ↔ P 70724872097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 338, value 2. -/
theorem cell14_meet : iter 338 7858319122 = iter 338 70724872097 := by
  decide +kernel
/-- Cell 16 at j = 416: u = 27811 + 416*131072 = 54553763, B = 31422967570, arrivals 192/322. -/
theorem cell16_arrivals :
    iter 192 31422967570 = 1 ∧ iter 322 282806708129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31422967570 ↔ P 282806708129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 321, value 2. -/
theorem cell16_meet : iter 321 31422967570 = iter 321 282806708129 := by
  decide +kernel
/-- Cell 17 at j = 416: u = 224419 + 416*262144 = 109276323, B = 62943162130, arrivals 98/150. -/
theorem cell17_arrivals :
    iter 98 62943162130 = 1 ∧ iter 150 566488459169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62943162130 ↔ P 566488459169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 62943162130 = iter 149 566488459169 := by
  decide +kernel
/-- Cell 18 at j = 416: u = 93347 + 416*524288 = 218197155, B = 125681561362, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 125681561362 = 1 ∧ iter 194 1131134052257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125681561362 ↔ P 1131134052257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 105, value 2225. -/
theorem cell18_meet : iter 105 125681561362 = iter 105 1131134052257 := by
  decide +kernel
/-- Cell 28 at j = 416: u = 409824419 + 416*452984832 = 188851514531, B = 108778472369938, arrivals 210/283. -/
theorem cell28_arrivals :
    iter 210 108778472369938 = 1 ∧ iter 283 979006251329441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108778472369938 ↔ P 979006251329441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 108778472369938 ≠ iter k 979006251329441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 416: [4, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7678738 ≠ iter k 69108641 ∧
    iter k 245755666 ≠ iter k 2211800993 ∧
    iter k 490827538 ≠ iter k 4417447841 ∧
    iter k 982150930 ≠ iter k 8839358369 ∧
    iter k 1967157010 ≠ iter k 17704413089 ∧
    iter k 108778472369938 ≠ iter k 979006251329441 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ416
