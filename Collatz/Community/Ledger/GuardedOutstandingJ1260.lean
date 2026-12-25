set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1260.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1260, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1260 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1260.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1260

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










/-- Cell 0 at j = 1260: u = 0 + 1260*2 = 2520, B = 1451602, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 1451602 = 1 ∧ iter 119 13064417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1451602 ↔ P 13064417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 104, value 38. -/
theorem cell0_meet : iter 104 1451602 = iter 104 13064417 := by
  decide +kernel
/-- Cell 1 at j = 1260: u = 1 + 1260*4 = 5041, B = 2903698, arrivals 139/147. -/
theorem cell1_arrivals :
    iter 139 2903698 = 1 ∧ iter 147 26133281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2903698 ↔ P 26133281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 2903698 = iter 146 26133281 := by
  decide +kernel
/-- Cell 2 at j = 1260: u = 7 + 1260*8 = 10087, B = 5810194, arrivals 67/205. -/
theorem cell2_arrivals :
    iter 67 5810194 = 1 ∧ iter 205 52291745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5810194 ↔ P 52291745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 5810194 = iter 204 52291745 := by
  decide +kernel
/-- Cell 3 at j = 1260: u = 11 + 1260*16 = 20171, B = 11618578, arrivals 160/206. -/
theorem cell3_arrivals :
    iter 160 11618578 = 1 ∧ iter 206 104567201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11618578 ↔ P 104567201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 11618578 = iter 205 104567201 := by
  decide +kernel
/-- Cell 4 at j = 1260: u = 19 + 1260*32 = 40339, B = 23235346, arrivals 123/85. -/
theorem cell4_arrivals :
    iter 123 23235346 = 1 ∧ iter 85 209118113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23235346 ↔ P 209118113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 23235346 = iter 122 209118113 := by
  decide +kernel
/-- Cell 5 at j = 1260: u = 3 + 1260*64 = 80643, B = 46450450, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 46450450 = 1 ∧ iter 162 418054049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46450450 ↔ P 418054049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 32735. -/
theorem cell5_meet : iter 39 46450450 = iter 39 418054049 := by
  decide +kernel
/-- Cell 6 at j = 1260: u = 99 + 1260*128 = 161379, B = 92954386, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 92954386 = 1 ∧ iter 90 836589473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92954386 ↔ P 836589473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 11777825. -/
theorem cell6_meet : iter 22 92954386 = iter 22 836589473 := by
  decide +kernel
/-- Cell 7 at j = 1260: u = 35 + 1260*256 = 322595, B = 185814802, arrivals 202/202. -/
theorem cell7_arrivals :
    iter 202 185814802 = 1 ∧ iter 202 1672333217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185814802 ↔ P 1672333217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18602462. -/
theorem cell7_meet : iter 16 185814802 = iter 16 1672333217 := by
  decide +kernel
/-- Cell 8 at j = 1260: u = 419 + 1260*512 = 645539, B = 371830546, arrivals 192/73. -/
theorem cell8_arrivals :
    iter 192 371830546 = 1 ∧ iter 73 3346474913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371830546 ↔ P 3346474913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 371830546 ≠ iter k 3346474913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1260: u = 675 + 1260*1024 = 1290915, B = 743567122, arrivals 128/155. -/
theorem cell9_arrivals :
    iter 128 743567122 = 1 ∧ iter 155 6692104097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743567122 ↔ P 6692104097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 743567122 ≠ iter k 6692104097 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1260: u = 163 + 1260*2048 = 2580643, B = 1486450450, arrivals 59/167. -/
theorem cell10_arrivals :
    iter 59 1486450450 = 1 ∧ iter 167 13378054049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1486450450 ↔ P 13378054049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 1486450450 = iter 166 13378054049 := by
  decide +kernel
/-- Cell 11 at j = 1260: u = 1187 + 1260*4096 = 5162147, B = 2973396754, arrivals 214/214. -/
theorem cell11_arrivals :
    iter 214 2973396754 = 1 ∧ iter 214 26760570785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2973396754 ↔ P 26760570785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 3402209. -/
theorem cell11_meet : iter 70 2973396754 = iter 70 26760570785 := by
  decide +kernel
/-- Cell 12 at j = 1260: u = 7331 + 1260*8192 = 10329251, B = 5949648658, arrivals 85/215. -/
theorem cell12_arrivals :
    iter 85 5949648658 = 1 ∧ iter 215 53546837921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5949648658 ↔ P 53546837921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 5949648658 = iter 214 53546837921 := by
  decide +kernel
/-- Cell 13 at j = 1260: u = 3235 + 1260*16384 = 20647075, B = 11892715282, arrivals 97/273. -/
theorem cell13_arrivals :
    iter 97 11892715282 = 1 ∧ iter 273 107034437537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11892715282 ↔ P 107034437537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 11892715282 = iter 272 107034437537 := by
  decide +kernel
/-- Cell 14 at j = 1260: u = 11427 + 1260*32768 = 41299107, B = 23788285714, arrivals 98/98. -/
theorem cell14_arrivals :
    iter 98 23788285714 = 1 ∧ iter 98 214094571425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23788285714 ↔ P 214094571425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 16763933. -/
theorem cell14_meet : iter 39 23788285714 = iter 39 214094571425 := by
  decide +kernel
/-- Cell 16 at j = 1260: u = 27811 + 1260*131072 = 165178531, B = 95142833938, arrivals 162/135. -/
theorem cell16_arrivals :
    iter 162 95142833938 = 1 ∧ iter 135 856285505441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95142833938 ↔ P 856285505441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 95142833938 ≠ iter k 856285505441 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1260: u = 224419 + 1260*262144 = 330525859, B = 190382894866, arrivals 101/220. -/
theorem cell17_arrivals :
    iter 101 190382894866 = 1 ∧ iter 220 1713446053793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190382894866 ↔ P 1713446053793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 190382894866 ≠ iter k 1713446053793 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1260: u = 93347 + 1260*524288 = 660696227, B = 380561026834, arrivals 137/102. -/
theorem cell18_arrivals :
    iter 137 380561026834 = 1 ∧ iter 102 3425049241505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380561026834 ↔ P 3425049241505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 380561026834 ≠ iter k 3425049241505 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1260: u = 409824419 + 1260*452984832 = 571170712739, B = 328994330537746, arrivals 310/226. -/
theorem cell28_arrivals :
    iter 310 328994330537746 = 1 ∧ iter 226 2960948974839713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328994330537746 ↔ P 2960948974839713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 309, value 2. -/
theorem cell28_meet : iter 309 328994330537746 = iter 309 2960948974839713 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1260: [8, 9, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 371830546 ≠ iter k 3346474913 ∧
    iter k 743567122 ≠ iter k 6692104097 ∧
    iter k 95142833938 ≠ iter k 856285505441 ∧
    iter k 190382894866 ≠ iter k 1713446053793 ∧
    iter k 380561026834 ≠ iter k 3425049241505 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1260
