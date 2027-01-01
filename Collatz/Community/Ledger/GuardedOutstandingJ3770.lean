set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3770.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3770, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3770 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3770.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3770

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










/-- Cell 0 at j = 3770: u = 0 + 3770*2 = 7540, B = 4343122, arrivals 119/146. -/
theorem cell0_arrivals :
    iter 119 4343122 = 1 ∧ iter 146 39088097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4343122 ↔ P 39088097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4343122 ≠ iter k 39088097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3770: u = 1 + 3770*4 = 15081, B = 8686738, arrivals 120/223. -/
theorem cell1_arrivals :
    iter 120 8686738 = 1 ∧ iter 223 78180641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8686738 ↔ P 78180641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8686738 ≠ iter k 78180641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3770: u = 7 + 3770*8 = 30167, B = 17376274, arrivals 51/151. -/
theorem cell2_arrivals :
    iter 51 17376274 = 1 ∧ iter 151 156386465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17376274 ↔ P 156386465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 17376274 = iter 150 156386465 := by
  decide +kernel
/-- Cell 3 at j = 3770: u = 11 + 3770*16 = 60331, B = 34750738, arrivals 122/133. -/
theorem cell3_arrivals :
    iter 122 34750738 = 1 ∧ iter 133 312756641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34750738 ↔ P 312756641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34750738 ≠ iter k 312756641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3770: u = 19 + 3770*32 = 120659, B = 69499666, arrivals 53/77. -/
theorem cell4_arrivals :
    iter 53 69499666 = 1 ∧ iter 77 625496993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69499666 ↔ P 625496993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 2. -/
theorem cell4_meet : iter 76 69499666 = iter 76 625496993 := by
  decide +kernel
/-- Cell 5 at j = 3770: u = 3 + 3770*64 = 241283, B = 138979090, arrivals 154/124. -/
theorem cell5_arrivals :
    iter 154 138979090 = 1 ∧ iter 124 1250811809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138979090 ↔ P 1250811809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 138979090 = iter 153 1250811809 := by
  decide +kernel
/-- Cell 6 at j = 3770: u = 99 + 3770*128 = 482659, B = 278011666, arrivals 125/125. -/
theorem cell6_arrivals :
    iter 125 278011666 = 1 ∧ iter 125 2502104993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278011666 ↔ P 2502104993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 26419187. -/
theorem cell6_meet : iter 24 278011666 = iter 24 2502104993 := by
  decide +kernel
/-- Cell 7 at j = 3770: u = 35 + 3770*256 = 965155, B = 555929362, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 555929362 = 1 ∧ iter 88 5003364257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555929362 ↔ P 5003364257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 14858282. -/
theorem cell7_meet : iter 29 555929362 = iter 29 5003364257 := by
  decide +kernel
/-- Cell 8 at j = 3770: u = 419 + 3770*512 = 1930659, B = 1112059666, arrivals 184/211. -/
theorem cell8_arrivals :
    iter 184 1112059666 = 1 ∧ iter 211 10008536993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112059666 ↔ P 10008536993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1112059666 ≠ iter k 10008536993 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3770: u = 675 + 3770*1024 = 3861155, B = 2224025362, arrivals 128/239. -/
theorem cell9_arrivals :
    iter 128 2224025362 = 1 ∧ iter 239 20016228257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2224025362 ↔ P 20016228257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2224025362 ≠ iter k 20016228257 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3770: u = 163 + 3770*2048 = 7721123, B = 4447366930, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 4447366930 = 1 ∧ iter 159 40026302369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4447366930 ↔ P 40026302369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 15113. -/
theorem cell10_meet : iter 99 4447366930 = iter 99 40026302369 := by
  decide +kernel
/-- Cell 11 at j = 3770: u = 1187 + 3770*4096 = 15443107, B = 8895229714, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8895229714 = 1 ∧ iter 130 80057067425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8895229714 ↔ P 80057067425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 105663161. -/
theorem cell11_meet : iter 27 8895229714 = iter 27 80057067425 := by
  decide +kernel
/-- Cell 12 at j = 3770: u = 7331 + 3770*8192 = 30891171, B = 17793314578, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 17793314578 = 1 ∧ iter 188 160139831201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17793314578 ↔ P 160139831201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 382178. -/
theorem cell12_meet : iter 90 17793314578 = iter 90 160139831201 := by
  decide +kernel
/-- Cell 13 at j = 3770: u = 3235 + 3770*16384 = 61770915, B = 35580047122, arrivals 94/235. -/
theorem cell13_arrivals :
    iter 94 35580047122 = 1 ∧ iter 235 320220424097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35580047122 ↔ P 320220424097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35580047122 ≠ iter k 320220424097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3770: u = 11427 + 3770*32768 = 123546787, B = 71162949394, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 71162949394 = 1 ∧ iter 190 640466544545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71162949394 ↔ P 640466544545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 8925536. -/
theorem cell14_meet : iter 51 71162949394 = iter 51 640466544545 := by
  decide +kernel
/-- Cell 16 at j = 3770: u = 27811 + 3770*131072 = 494169251, B = 284641488658, arrivals 135/135. -/
theorem cell16_arrivals :
    iter 135 284641488658 = 1 ∧ iter 135 2561773397921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284641488658 ↔ P 2561773397921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 100, value 1991. -/
theorem cell16_meet : iter 100 284641488658 = iter 100 2561773397921 := by
  decide +kernel
/-- Cell 17 at j = 3770: u = 224419 + 3770*262144 = 988507299, B = 569380204306, arrivals 174/182. -/
theorem cell17_arrivals :
    iter 174 569380204306 = 1 ∧ iter 182 5124421838753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569380204306 ↔ P 5124421838753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 569380204306 = iter 181 5124421838753 := by
  decide +kernel
/-- Cell 18 at j = 3770: u = 93347 + 3770*524288 = 1976659107, B = 1138555645714, arrivals 232/232. -/
theorem cell18_arrivals :
    iter 232 1138555645714 = 1 ∧ iter 232 10247000811425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138555645714 ↔ P 10247000811425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 401177918. -/
theorem cell18_meet : iter 40 1138555645714 = iter 40 10247000811425 := by
  decide +kernel
/-- Cell 28 at j = 3770: u = 409824419 + 3770*452984832 = 1708162641059, B = 983901681250066, arrivals 226/256. -/
theorem cell28_arrivals :
    iter 226 983901681250066 = 1 ∧ iter 256 8855115131250593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983901681250066 ↔ P 8855115131250593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 255, value 2. -/
theorem cell28_meet : iter 255 983901681250066 = iter 255 8855115131250593 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3770: [0, 1, 3, 8, 9, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4343122 ≠ iter k 39088097 ∧
    iter k 8686738 ≠ iter k 78180641 ∧
    iter k 34750738 ≠ iter k 312756641 ∧
    iter k 1112059666 ≠ iter k 10008536993 ∧
    iter k 2224025362 ≠ iter k 20016228257 ∧
    iter k 35580047122 ≠ iter k 320220424097 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3770
