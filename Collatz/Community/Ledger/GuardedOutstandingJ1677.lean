set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1677.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1677, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1677 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1677.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1677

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










/-- Cell 0 at j = 1677: u = 0 + 1677*2 = 3354, B = 1931986, arrivals 67/75. -/
theorem cell0_arrivals :
    iter 67 1931986 = 1 ∧ iter 75 17387873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1931986 ↔ P 17387873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 74, value 2. -/
theorem cell0_meet : iter 74 1931986 = iter 74 17387873 := by
  decide +kernel
/-- Cell 1 at j = 1677: u = 1 + 1677*4 = 6709, B = 3864466, arrivals 57/160. -/
theorem cell1_arrivals :
    iter 57 3864466 = 1 ∧ iter 160 34780193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3864466 ↔ P 34780193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3864466 ≠ iter k 34780193 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1677: u = 7 + 1677*8 = 13423, B = 7731730, arrivals 123/199. -/
theorem cell2_arrivals :
    iter 123 7731730 = 1 ∧ iter 199 69585569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7731730 ↔ P 69585569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 198, value 2. -/
theorem cell2_meet : iter 198 7731730 = iter 198 69585569 := by
  decide +kernel
/-- Cell 3 at j = 1677: u = 11 + 1677*16 = 26843, B = 15461650, arrivals 105/124. -/
theorem cell3_arrivals :
    iter 105 15461650 = 1 ∧ iter 124 139154849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15461650 ↔ P 139154849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15461650 ≠ iter k 139154849 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1677: u = 19 + 1677*32 = 53683, B = 30921490, arrivals 87/144. -/
theorem cell4_arrivals :
    iter 87 30921490 = 1 ∧ iter 144 278293409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30921490 ↔ P 278293409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30921490 ≠ iter k 278293409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1677: u = 3 + 1677*64 = 107331, B = 61822738, arrivals 210/164. -/
theorem cell5_arrivals :
    iter 210 61822738 = 1 ∧ iter 164 556404641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61822738 ↔ P 556404641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 209, value 2. -/
theorem cell5_meet : iter 209 61822738 = iter 209 556404641 := by
  decide +kernel
/-- Cell 6 at j = 1677: u = 99 + 1677*128 = 214755, B = 123698962, arrivals 173/173. -/
theorem cell6_arrivals :
    iter 173 123698962 = 1 ∧ iter 173 1113290657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123698962 ↔ P 1113290657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 1509743. -/
theorem cell6_meet : iter 65 123698962 = iter 65 1113290657 := by
  decide +kernel
/-- Cell 7 at j = 1677: u = 35 + 1677*256 = 429347, B = 247303954, arrivals 128/109. -/
theorem cell7_arrivals :
    iter 128 247303954 = 1 ∧ iter 109 2225735585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247303954 ↔ P 2225735585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 247303954 ≠ iter k 2225735585 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1677: u = 419 + 1677*512 = 859043, B = 494808850, arrivals 251/129. -/
theorem cell8_arrivals :
    iter 251 494808850 = 1 ∧ iter 129 4453279649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 494808850 ↔ P 4453279649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 250, value 2. -/
theorem cell8_meet : iter 250 494808850 = iter 250 4453279649 := by
  decide +kernel
/-- Cell 9 at j = 1677: u = 675 + 1677*1024 = 1717923, B = 989523730, arrivals 176/111. -/
theorem cell9_arrivals :
    iter 176 989523730 = 1 ∧ iter 111 8905713569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 989523730 ↔ P 8905713569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 989523730 ≠ iter k 8905713569 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1677: u = 163 + 1677*2048 = 3434659, B = 1978363666, arrivals 169/158. -/
theorem cell10_arrivals :
    iter 169 1978363666 = 1 ∧ iter 158 17805272993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1978363666 ↔ P 17805272993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1978363666 ≠ iter k 17805272993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1677: u = 1187 + 1677*4096 = 6870179, B = 3957223186, arrivals 178/170. -/
theorem cell11_arrivals :
    iter 178 3957223186 = 1 ∧ iter 170 35615008673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3957223186 ↔ P 35615008673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 3957223186 = iter 177 35615008673 := by
  decide +kernel
/-- Cell 12 at j = 1677: u = 7331 + 1677*8192 = 13745315, B = 7917301522, arrivals 133/236. -/
theorem cell12_arrivals :
    iter 133 7917301522 = 1 ∧ iter 236 71255713697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7917301522 ↔ P 71255713697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7917301522 ≠ iter k 71255713697 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1677: u = 3235 + 1677*16384 = 27479203, B = 15828021010, arrivals 172/237. -/
theorem cell13_arrivals :
    iter 172 15828021010 = 1 ∧ iter 237 142452189089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15828021010 ↔ P 142452189089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15828021010 ≠ iter k 142452189089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1677: u = 11427 + 1677*32768 = 54963363, B = 31658897170, arrivals 165/135. -/
theorem cell14_arrivals :
    iter 165 31658897170 = 1 ∧ iter 135 284930074529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31658897170 ↔ P 284930074529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 164, value 2. -/
theorem cell14_meet : iter 164 31658897170 = iter 164 284930074529 := by
  decide +kernel
/-- Cell 16 at j = 1677: u = 27811 + 1677*131072 = 219835555, B = 126625279762, arrivals 167/194. -/
theorem cell16_arrivals :
    iter 167 126625279762 = 1 ∧ iter 194 1139627517857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126625279762 ↔ P 1139627517857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 126625279762 ≠ iter k 1139627517857 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1677: u = 224419 + 1677*262144 = 439839907, B = 253347786514, arrivals 92/157. -/
theorem cell17_arrivals :
    iter 92 253347786514 = 1 ∧ iter 157 2280130078625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253347786514 ↔ P 2280130078625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 253347786514 ≠ iter k 2280130078625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1677: u = 93347 + 1677*524288 = 879324323, B = 506490810130, arrivals 177/242. -/
theorem cell18_arrivals :
    iter 177 506490810130 = 1 ∧ iter 242 4558417291169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506490810130 ↔ P 4558417291169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 506490810130 ≠ iter k 4558417291169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1677: u = 409824419 + 1677*452984832 = 760065387683, B = 437797663305490, arrivals 247/396. -/
theorem cell28_arrivals :
    iter 247 437797663305490 = 1 ∧ iter 396 3940178969749409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437797663305490 ↔ P 3940178969749409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 437797663305490 ≠ iter k 3940178969749409 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1677: [1, 3, 4, 7, 9, 10, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3864466 ≠ iter k 34780193 ∧
    iter k 15461650 ≠ iter k 139154849 ∧
    iter k 30921490 ≠ iter k 278293409 ∧
    iter k 247303954 ≠ iter k 2225735585 ∧
    iter k 989523730 ≠ iter k 8905713569 ∧
    iter k 1978363666 ≠ iter k 17805272993 ∧
    iter k 7917301522 ≠ iter k 71255713697 ∧
    iter k 15828021010 ≠ iter k 142452189089 ∧
    iter k 126625279762 ≠ iter k 1139627517857 ∧
    iter k 253347786514 ≠ iter k 2280130078625 ∧
    iter k 506490810130 ≠ iter k 4558417291169 ∧
    iter k 437797663305490 ≠ iter k 3940178969749409 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1677
