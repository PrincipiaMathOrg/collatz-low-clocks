set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1919.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1919, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1919 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1919.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1919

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










/-- Cell 0 at j = 1919: u = 0 + 1919*2 = 3838, B = 2210770, arrivals 137/137. -/
theorem cell0_arrivals :
    iter 137 2210770 = 1 ∧ iter 137 19896929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2210770 ↔ P 19896929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 22, value 280118. -/
theorem cell0_meet : iter 22 2210770 = iter 22 19896929 := by
  decide +kernel
/-- Cell 1 at j = 1919: u = 1 + 1919*4 = 7677, B = 4422034, arrivals 81/81. -/
theorem cell1_arrivals :
    iter 81 4422034 = 1 ∧ iter 81 39798305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4422034 ↔ P 39798305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 209. -/
theorem cell1_meet : iter 54 4422034 = iter 54 39798305 := by
  decide +kernel
/-- Cell 2 at j = 1919: u = 7 + 1919*8 = 15359, B = 8846866, arrivals 112/82. -/
theorem cell2_arrivals :
    iter 112 8846866 = 1 ∧ iter 82 79621793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8846866 ↔ P 79621793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8846866 = iter 111 79621793 := by
  decide +kernel
/-- Cell 3 at j = 1919: u = 11 + 1919*16 = 30715, B = 17691922, arrivals 186/121. -/
theorem cell3_arrivals :
    iter 186 17691922 = 1 ∧ iter 121 159227297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17691922 ↔ P 159227297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17691922 ≠ iter k 159227297 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1919: u = 19 + 1919*32 = 61427, B = 35382034, arrivals 187/160. -/
theorem cell4_arrivals :
    iter 187 35382034 = 1 ∧ iter 160 318438305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35382034 ↔ P 318438305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35382034 ≠ iter k 318438305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1919: u = 3 + 1919*64 = 122819, B = 70743826, arrivals 199/161. -/
theorem cell5_arrivals :
    iter 199 70743826 = 1 ∧ iter 161 636694433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70743826 ↔ P 636694433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 198, value 2. -/
theorem cell5_meet : iter 198 70743826 = iter 198 636694433 := by
  decide +kernel
/-- Cell 6 at j = 1919: u = 99 + 1919*128 = 245731, B = 141541138, arrivals 116/162. -/
theorem cell6_arrivals :
    iter 116 141541138 = 1 ∧ iter 162 1273870241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141541138 ↔ P 1273870241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 161, value 2. -/
theorem cell6_meet : iter 161 141541138 = iter 161 1273870241 := by
  decide +kernel
/-- Cell 7 at j = 1919: u = 35 + 1919*256 = 491299, B = 282988306, arrivals 71/71. -/
theorem cell7_arrivals :
    iter 71 282988306 = 1 ∧ iter 71 2546894753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282988306 ↔ P 2546894753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 63744266. -/
theorem cell7_meet : iter 18 282988306 = iter 18 2546894753 := by
  decide +kernel
/-- Cell 8 at j = 1919: u = 419 + 1919*512 = 982947, B = 566177554, arrivals 191/134. -/
theorem cell8_arrivals :
    iter 191 566177554 = 1 ∧ iter 134 5095597985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 566177554 ↔ P 5095597985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 566177554 ≠ iter k 5095597985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1919: u = 675 + 1919*1024 = 1965731, B = 1132261138, arrivals 211/211. -/
theorem cell9_arrivals :
    iter 211 1132261138 = 1 ∧ iter 211 10190350241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1132261138 ↔ P 10190350241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 145, value 47. -/
theorem cell9_meet : iter 145 1132261138 = iter 145 10190350241 := by
  decide +kernel
/-- Cell 10 at j = 1919: u = 163 + 1919*2048 = 3930275, B = 2263838482, arrivals 166/258. -/
theorem cell10_arrivals :
    iter 166 2263838482 = 1 ∧ iter 258 20374546337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2263838482 ↔ P 20374546337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 257, value 2. -/
theorem cell10_meet : iter 257 2263838482 = iter 257 20374546337 := by
  decide +kernel
/-- Cell 11 at j = 1919: u = 1187 + 1919*4096 = 7861411, B = 4528172818, arrivals 175/129. -/
theorem cell11_arrivals :
    iter 175 4528172818 = 1 ∧ iter 129 40753555361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4528172818 ↔ P 40753555361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 174, value 2. -/
theorem cell11_meet : iter 174 4528172818 = iter 174 40753555361 := by
  decide +kernel
/-- Cell 12 at j = 1919: u = 7331 + 1919*8192 = 15727779, B = 9059200786, arrivals 122/290. -/
theorem cell12_arrivals :
    iter 122 9059200786 = 1 ∧ iter 290 81532807073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9059200786 ↔ P 81532807073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 289, value 2. -/
theorem cell12_meet : iter 289 9059200786 = iter 289 81532807073 := by
  decide +kernel
/-- Cell 13 at j = 1919: u = 3235 + 1919*16384 = 31444131, B = 18111819538, arrivals 169/142. -/
theorem cell13_arrivals :
    iter 169 18111819538 = 1 ∧ iter 142 163006375841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18111819538 ↔ P 163006375841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18111819538 ≠ iter k 163006375841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1919: u = 11427 + 1919*32768 = 62893219, B = 36226494226, arrivals 170/254. -/
theorem cell14_arrivals :
    iter 170 36226494226 = 1 ∧ iter 254 326038448033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36226494226 ↔ P 326038448033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 253, value 2. -/
theorem cell14_meet : iter 253 36226494226 = iter 253 326038448033 := by
  decide +kernel
/-- Cell 16 at j = 1919: u = 27811 + 1919*131072 = 251554979, B = 144895667986, arrivals 134/142. -/
theorem cell16_arrivals :
    iter 134 144895667986 = 1 ∧ iter 142 1304061011873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144895667986 ↔ P 1304061011873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 144895667986 = iter 141 1304061011873 := by
  decide +kernel
/-- Cell 17 at j = 1919: u = 224419 + 1919*262144 = 503278755, B = 289888562962, arrivals 116/116. -/
theorem cell17_arrivals :
    iter 116 289888562962 = 1 ∧ iter 116 2608997066657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289888562962 ↔ P 2608997066657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 3408653. -/
theorem cell17_meet : iter 56 289888562962 = iter 56 2608997066657 := by
  decide +kernel
/-- Cell 18 at j = 1919: u = 93347 + 1919*524288 = 1006202019, B = 579572363026, arrivals 117/296. -/
theorem cell18_arrivals :
    iter 117 579572363026 = 1 ∧ iter 296 5216151267233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579572363026 ↔ P 5216151267233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 579572363026 ≠ iter k 5216151267233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1919: u = 409824419 + 1919*452984832 = 869687717027, B = 500940125007634, arrivals 374/374. -/
theorem cell28_arrivals :
    iter 374 500940125007634 = 1 ∧ iter 374 4508461125068705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500940125007634 ↔ P 4508461125068705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 13962193112. -/
theorem cell28_meet : iter 50 500940125007634 = iter 50 4508461125068705 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1919: [3, 4, 8, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17691922 ≠ iter k 159227297 ∧
    iter k 35382034 ≠ iter k 318438305 ∧
    iter k 566177554 ≠ iter k 5095597985 ∧
    iter k 18111819538 ≠ iter k 163006375841 ∧
    iter k 579572363026 ≠ iter k 5216151267233 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1919
