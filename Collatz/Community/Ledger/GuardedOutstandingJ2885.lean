set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2885.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2885, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2885 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2885.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2885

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










/-- Cell 0 at j = 2885: u = 0 + 2885*2 = 5770, B = 3323602, arrivals 44/155. -/
theorem cell0_arrivals :
    iter 44 3323602 = 1 ∧ iter 155 29912417 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3323602 ↔ P 29912417 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3323602 ≠ iter k 29912417 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2885: u = 1 + 2885*4 = 11541, B = 6647698, arrivals 118/164. -/
theorem cell1_arrivals :
    iter 118 6647698 = 1 ∧ iter 164 59829281 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6647698 ↔ P 59829281 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6647698 = iter 163 59829281 := by
  decide +kernel
/-- Cell 2 at j = 2885: u = 7 + 2885*8 = 23087, B = 13298194, arrivals 157/127. -/
theorem cell2_arrivals :
    iter 157 13298194 = 1 ∧ iter 127 119683745 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13298194 ↔ P 119683745 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 156, value 2. -/
theorem cell2_meet : iter 156 13298194 = iter 156 119683745 := by
  decide +kernel
/-- Cell 3 at j = 2885: u = 11 + 2885*16 = 46171, B = 26594578, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 26594578 = 1 ∧ iter 147 239351201 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26594578 ↔ P 239351201 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 9595685. -/
theorem cell3_meet : iter 30 26594578 = iter 30 239351201 := by
  decide +kernel
/-- Cell 4 at j = 2885: u = 19 + 2885*32 = 92339, B = 53187346, arrivals 167/178. -/
theorem cell4_arrivals :
    iter 167 53187346 = 1 ∧ iter 178 478686113 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53187346 ↔ P 478686113 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53187346 ≠ iter k 478686113 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2885: u = 3 + 2885*64 = 184643, B = 106354450, arrivals 130/98. -/
theorem cell5_arrivals :
    iter 130 106354450 = 1 ∧ iter 98 957190049 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106354450 ↔ P 957190049 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 106354450 = iter 129 957190049 := by
  decide +kernel
/-- Cell 6 at j = 2885: u = 99 + 2885*128 = 369379, B = 212762386, arrivals 245/99. -/
theorem cell6_arrivals :
    iter 245 212762386 = 1 ∧ iter 99 1914861473 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212762386 ↔ P 1914861473 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 244, value 2. -/
theorem cell6_meet : iter 244 212762386 = iter 244 1914861473 := by
  decide +kernel
/-- Cell 7 at j = 2885: u = 35 + 2885*256 = 738595, B = 425430802, arrivals 100/116. -/
theorem cell7_arrivals :
    iter 100 425430802 = 1 ∧ iter 116 3828877217 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425430802 ↔ P 3828877217 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 2. -/
theorem cell7_meet : iter 115 425430802 = iter 115 3828877217 := by
  decide +kernel
/-- Cell 8 at j = 2885: u = 419 + 2885*512 = 1477539, B = 851062546, arrivals 133/182. -/
theorem cell8_arrivals :
    iter 133 851062546 = 1 ∧ iter 182 7659562913 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851062546 ↔ P 7659562913 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 851062546 ≠ iter k 7659562913 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2885: u = 675 + 2885*1024 = 2954915, B = 1702031122, arrivals 186/126. -/
theorem cell9_arrivals :
    iter 186 1702031122 = 1 ∧ iter 126 15318280097 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1702031122 ↔ P 15318280097 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 185, value 2. -/
theorem cell9_meet : iter 185 1702031122 = iter 185 15318280097 := by
  decide +kernel
/-- Cell 10 at j = 2885: u = 163 + 2885*2048 = 5908643, B = 3403378450, arrivals 135/203. -/
theorem cell10_arrivals :
    iter 135 3403378450 = 1 ∧ iter 203 30630406049 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3403378450 ↔ P 30630406049 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3403378450 = iter 202 30630406049 := by
  decide +kernel
/-- Cell 11 at j = 2885: u = 1187 + 2885*4096 = 11818147, B = 6807252754, arrivals 136/174. -/
theorem cell11_arrivals :
    iter 136 6807252754 = 1 ∧ iter 174 61265274785 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6807252754 ↔ P 61265274785 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 173, value 2. -/
theorem cell11_meet : iter 173 6807252754 = iter 173 61265274785 := by
  decide +kernel
/-- Cell 12 at j = 2885: u = 7331 + 2885*8192 = 23641251, B = 13617360658, arrivals 105/156. -/
theorem cell12_arrivals :
    iter 105 13617360658 = 1 ∧ iter 156 122556245921 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13617360658 ↔ P 122556245921 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13617360658 ≠ iter k 122556245921 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2885: u = 3235 + 2885*16384 = 47271075, B = 27228139282, arrivals 176/168. -/
theorem cell13_arrivals :
    iter 176 27228139282 = 1 ∧ iter 168 245053253537 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27228139282 ↔ P 245053253537 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 27228139282 = iter 175 245053253537 := by
  decide +kernel
/-- Cell 14 at j = 2885: u = 11427 + 2885*32768 = 94547107, B = 54459133714, arrivals 123/123. -/
theorem cell14_arrivals :
    iter 123 54459133714 = 1 ∧ iter 123 490132203425 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54459133714 ↔ P 490132203425 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 2307890. -/
theorem cell14_meet : iter 70 54459133714 = iter 70 490132203425 := by
  decide +kernel
/-- Cell 16 at j = 2885: u = 27811 + 2885*131072 = 378170531, B = 217826225938, arrivals 171/209. -/
theorem cell16_arrivals :
    iter 171 217826225938 = 1 ∧ iter 209 1960436033441 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217826225938 ↔ P 1960436033441 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 208, value 2. -/
theorem cell16_meet : iter 208 217826225938 = iter 208 1960436033441 := by
  decide +kernel
/-- Cell 17 at j = 2885: u = 224419 + 2885*262144 = 756509859, B = 435749678866, arrivals 142/348. -/
theorem cell17_arrivals :
    iter 142 435749678866 = 1 ∧ iter 348 3921747109793 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435749678866 ↔ P 3921747109793 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 347, value 2. -/
theorem cell17_meet : iter 347 435749678866 = iter 347 3921747109793 := by
  decide +kernel
/-- Cell 18 at j = 2885: u = 93347 + 2885*524288 = 1512664227, B = 871294594834, arrivals 143/211. -/
theorem cell18_arrivals :
    iter 143 871294594834 = 1 ∧ iter 211 7841651353505 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871294594834 ↔ P 7841651353505 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 871294594834 = iter 210 7841651353505 := by
  decide +kernel
/-- Cell 28 at j = 2885: u = 409824419 + 2885*452984832 = 1307271064739, B = 752988133289746, arrivals 216/327. -/
theorem cell28_arrivals :
    iter 216 752988133289746 = 1 ∧ iter 327 6776893199607713 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 752988133289746 ↔ P 6776893199607713 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 752988133289746 ≠ iter k 6776893199607713 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2885: [0, 4, 8, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3323602 ≠ iter k 29912417 ∧
    iter k 53187346 ≠ iter k 478686113 ∧
    iter k 851062546 ≠ iter k 7659562913 ∧
    iter k 13617360658 ≠ iter k 122556245921 ∧
    iter k 752988133289746 ≠ iter k 6776893199607713 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2885
