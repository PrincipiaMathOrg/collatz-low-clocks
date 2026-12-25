set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 919.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 919, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 919 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 919.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ919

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










/-- Cell 0 at j = 919: u = 0 + 919*2 = 1838, B = 1058770, arrivals 166/128. -/
theorem cell0_arrivals :
    iter 166 1058770 = 1 ∧ iter 128 9528929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058770 ↔ P 9528929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 165, value 2. -/
theorem cell0_meet : iter 165 1058770 = iter 165 9528929 := by
  decide +kernel
/-- Cell 1 at j = 919: u = 1 + 919*4 = 3677, B = 2118034, arrivals 72/221. -/
theorem cell1_arrivals :
    iter 72 2118034 = 1 ∧ iter 221 19062305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2118034 ↔ P 19062305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2118034 ≠ iter k 19062305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 919: u = 7 + 919*8 = 7359, B = 4238866, arrivals 122/100. -/
theorem cell2_arrivals :
    iter 122 4238866 = 1 ∧ iter 100 38149793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4238866 ↔ P 38149793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 4238866 = iter 121 38149793 := by
  decide +kernel
/-- Cell 3 at j = 919: u = 11 + 919*16 = 14715, B = 8475922, arrivals 196/88. -/
theorem cell3_arrivals :
    iter 196 8475922 = 1 ∧ iter 88 76283297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8475922 ↔ P 76283297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 8475922 = iter 195 76283297 := by
  decide +kernel
/-- Cell 4 at j = 919: u = 19 + 919*32 = 29427, B = 16950034, arrivals 75/124. -/
theorem cell4_arrivals :
    iter 75 16950034 = 1 ∧ iter 124 152550305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16950034 ↔ P 152550305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16950034 ≠ iter k 152550305 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 919: u = 3 + 919*64 = 58819, B = 33879826, arrivals 106/106. -/
theorem cell5_arrivals :
    iter 106 33879826 = 1 ∧ iter 106 304918433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33879826 ↔ P 304918433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 14488058. -/
theorem cell5_meet : iter 25 33879826 = iter 25 304918433 := by
  decide +kernel
/-- Cell 6 at j = 919: u = 99 + 919*128 = 117731, B = 67813138, arrivals 123/199. -/
theorem cell6_arrivals :
    iter 123 67813138 = 1 ∧ iter 199 610318241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67813138 ↔ P 610318241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 198, value 2. -/
theorem cell6_meet : iter 198 67813138 = iter 198 610318241 := by
  decide +kernel
/-- Cell 7 at j = 919: u = 35 + 919*256 = 235299, B = 135532306, arrivals 127/135. -/
theorem cell7_arrivals :
    iter 127 135532306 = 1 ∧ iter 135 1219790753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135532306 ↔ P 1219790753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 135532306 = iter 134 1219790753 := by
  decide +kernel
/-- Cell 8 at j = 919: u = 419 + 919*512 = 470947, B = 271265554, arrivals 109/79. -/
theorem cell8_arrivals :
    iter 109 271265554 = 1 ∧ iter 79 2441389985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271265554 ↔ P 2441389985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 2. -/
theorem cell8_meet : iter 108 271265554 = iter 108 2441389985 := by
  decide +kernel
/-- Cell 9 at j = 919: u = 675 + 919*1024 = 941731, B = 542437138, arrivals 110/183. -/
theorem cell9_arrivals :
    iter 110 542437138 = 1 ∧ iter 183 4881934241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542437138 ↔ P 4881934241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 542437138 ≠ iter k 4881934241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 919: u = 163 + 919*2048 = 1882275, B = 1084190482, arrivals 138/184. -/
theorem cell10_arrivals :
    iter 138 1084190482 = 1 ∧ iter 184 9757714337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084190482 ↔ P 9757714337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 1084190482 = iter 183 9757714337 := by
  decide +kernel
/-- Cell 11 at j = 919: u = 1187 + 919*4096 = 3765411, B = 2168876818, arrivals 166/231. -/
theorem cell11_arrivals :
    iter 166 2168876818 = 1 ∧ iter 231 19519891361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2168876818 ↔ P 19519891361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2168876818 ≠ iter k 19519891361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 919: u = 7331 + 919*8192 = 7535779, B = 4340608786, arrivals 129/132. -/
theorem cell12_arrivals :
    iter 129 4340608786 = 1 ∧ iter 132 39065479073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4340608786 ↔ P 39065479073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4340608786 ≠ iter k 39065479073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 919: u = 3235 + 919*16384 = 15060131, B = 8674635538, arrivals 233/179. -/
theorem cell13_arrivals :
    iter 233 8674635538 = 1 ∧ iter 179 78071719841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8674635538 ↔ P 78071719841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 8674635538 = iter 232 78071719841 := by
  decide +kernel
/-- Cell 14 at j = 919: u = 11427 + 919*32768 = 30125219, B = 17352126226, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 17352126226 = 1 ∧ iter 131 156169136033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17352126226 ↔ P 156169136033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 50, value 4352744. -/
theorem cell14_meet : iter 50 17352126226 = iter 50 156169136033 := by
  decide +kernel
/-- Cell 16 at j = 919: u = 27811 + 919*131072 = 120482979, B = 69398195986, arrivals 152/125. -/
theorem cell16_arrivals :
    iter 152 69398195986 = 1 ∧ iter 125 624583763873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69398195986 ↔ P 624583763873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69398195986 ≠ iter k 624583763873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 919: u = 224419 + 919*262144 = 241134755, B = 138893618962, arrivals 137/137. -/
theorem cell17_arrivals :
    iter 137 138893618962 = 1 ∧ iter 137 1250042570657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138893618962 ↔ P 1250042570657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 47, value 10323308. -/
theorem cell17_meet : iter 47 138893618962 = iter 47 1250042570657 := by
  decide +kernel
/-- Cell 18 at j = 919: u = 93347 + 919*524288 = 481914019, B = 277582475026, arrivals 173/138. -/
theorem cell18_arrivals :
    iter 173 277582475026 = 1 ∧ iter 138 2498242275233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277582475026 ↔ P 2498242275233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 277582475026 ≠ iter k 2498242275233 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 919: u = 409824419 + 919*452984832 = 416702885027, B = 240020861775634, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 240020861775634 = 1 ∧ iter 143 2160187755980705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240020861775634 ↔ P 2160187755980705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 529178114. -/
theorem cell28_meet : iter 60 240020861775634 = iter 60 2160187755980705 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 919: [1, 4, 9, 11, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2118034 ≠ iter k 19062305 ∧
    iter k 16950034 ≠ iter k 152550305 ∧
    iter k 542437138 ≠ iter k 4881934241 ∧
    iter k 2168876818 ≠ iter k 19519891361 ∧
    iter k 4340608786 ≠ iter k 39065479073 ∧
    iter k 69398195986 ≠ iter k 624583763873 ∧
    iter k 277582475026 ≠ iter k 2498242275233 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ919
