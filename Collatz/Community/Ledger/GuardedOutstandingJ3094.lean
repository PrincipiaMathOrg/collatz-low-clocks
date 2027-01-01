set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3094.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3094, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3094 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3094.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3094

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










/-- Cell 0 at j = 3094: u = 0 + 3094*2 = 6188, B = 3564370, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3564370 = 1 ∧ iter 98 32079329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3564370 ↔ P 32079329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 44, value 57224. -/
theorem cell0_meet : iter 44 3564370 = iter 44 32079329 := by
  decide +kernel
/-- Cell 1 at j = 3094: u = 1 + 3094*4 = 12377, B = 7129234, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 7129234 = 1 ∧ iter 83 64163105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7129234 ↔ P 64163105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 713729. -/
theorem cell1_meet : iter 16 7129234 = iter 16 64163105 := by
  decide +kernel
/-- Cell 2 at j = 3094: u = 7 + 3094*8 = 24759, B = 14261266, arrivals 100/84. -/
theorem cell2_arrivals :
    iter 100 14261266 = 1 ∧ iter 84 128351393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14261266 ↔ P 128351393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 14261266 = iter 99 128351393 := by
  decide +kernel
/-- Cell 3 at j = 3094: u = 11 + 3094*16 = 49515, B = 28520722, arrivals 128/174. -/
theorem cell3_arrivals :
    iter 128 28520722 = 1 ∧ iter 174 256686497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28520722 ↔ P 256686497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 28520722 = iter 173 256686497 := by
  decide +kernel
/-- Cell 4 at j = 3094: u = 19 + 3094*32 = 99027, B = 57039634, arrivals 129/102. -/
theorem cell4_arrivals :
    iter 129 57039634 = 1 ∧ iter 102 513356705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57039634 ↔ P 513356705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57039634 ≠ iter k 513356705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3094: u = 3 + 3094*64 = 198019, B = 114059026, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 114059026 = 1 ∧ iter 130 1026531233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114059026 ↔ P 1026531233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 2709731. -/
theorem cell5_meet : iter 26 114059026 = iter 26 1026531233 := by
  decide +kernel
/-- Cell 6 at j = 3094: u = 99 + 3094*128 = 396131, B = 228171538, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 228171538 = 1 ∧ iter 177 2053543841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228171538 ↔ P 2053543841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 10431323. -/
theorem cell6_meet : iter 52 228171538 = iter 52 2053543841 := by
  decide +kernel
/-- Cell 7 at j = 3094: u = 35 + 3094*256 = 792099, B = 456249106, arrivals 235/151. -/
theorem cell7_arrivals :
    iter 235 456249106 = 1 ∧ iter 151 4106241953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456249106 ↔ P 4106241953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 234, value 2. -/
theorem cell7_meet : iter 234 456249106 = iter 234 4106241953 := by
  decide +kernel
/-- Cell 8 at j = 3094: u = 419 + 3094*512 = 1584547, B = 912699154, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 912699154 = 1 ∧ iter 187 8214292385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912699154 ↔ P 8214292385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2126. -/
theorem cell8_meet : iter 136 912699154 = iter 136 8214292385 := by
  decide +kernel
/-- Cell 9 at j = 3094: u = 675 + 3094*1024 = 3168931, B = 1825304338, arrivals 91/188. -/
theorem cell9_arrivals :
    iter 91 1825304338 = 1 ∧ iter 188 16427739041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1825304338 ↔ P 16427739041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1825304338 ≠ iter k 16427739041 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3094: u = 163 + 3094*2048 = 6336675, B = 3649924882, arrivals 208/162. -/
theorem cell10_arrivals :
    iter 208 3649924882 = 1 ∧ iter 162 32849323937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3649924882 ↔ P 32849323937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3649924882 = iter 207 32849323937 := by
  decide +kernel
/-- Cell 11 at j = 3094: u = 1187 + 3094*4096 = 12674211, B = 7300345618, arrivals 93/209. -/
theorem cell11_arrivals :
    iter 93 7300345618 = 1 ∧ iter 209 65703110561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7300345618 ↔ P 65703110561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 7300345618 = iter 208 65703110561 := by
  decide +kernel
/-- Cell 12 at j = 3094: u = 7331 + 3094*8192 = 25353379, B = 14603546386, arrivals 221/94. -/
theorem cell12_arrivals :
    iter 221 14603546386 = 1 ∧ iter 94 131431917473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14603546386 ↔ P 131431917473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14603546386 ≠ iter k 131431917473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3094: u = 3235 + 3094*16384 = 50695331, B = 29200510738, arrivals 268/165. -/
theorem cell13_arrivals :
    iter 268 29200510738 = 1 ∧ iter 165 262804596641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29200510738 ↔ P 262804596641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29200510738 ≠ iter k 262804596641 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3094: u = 11427 + 3094*32768 = 101395619, B = 58403876626, arrivals 96/158. -/
theorem cell14_arrivals :
    iter 96 58403876626 = 1 ∧ iter 158 525634889633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58403876626 ↔ P 525634889633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 157, value 2. -/
theorem cell14_meet : iter 157 58403876626 = iter 157 525634889633 := by
  decide +kernel
/-- Cell 16 at j = 3094: u = 27811 + 3094*131072 = 405564579, B = 233605197586, arrivals 98/130. -/
theorem cell16_arrivals :
    iter 98 233605197586 = 1 ∧ iter 130 2102446778273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233605197586 ↔ P 2102446778273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 129, value 2. -/
theorem cell16_meet : iter 129 233605197586 = iter 129 2102446778273 := by
  decide +kernel
/-- Cell 17 at j = 3094: u = 224419 + 3094*262144 = 811297955, B = 467307622162, arrivals 131/199. -/
theorem cell17_arrivals :
    iter 131 467307622162 = 1 ∧ iter 199 4205768599457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467307622162 ↔ P 4205768599457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 198, value 2. -/
theorem cell17_meet : iter 198 467307622162 = iter 198 4205768599457 := by
  decide +kernel
/-- Cell 18 at j = 3094: u = 93347 + 3094*524288 = 1622240419, B = 934410481426, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 934410481426 = 1 ∧ iter 135 8409694332833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934410481426 ↔ P 8409694332833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 277801283. -/
theorem cell18_meet : iter 45 934410481426 = iter 45 8409694332833 := by
  decide +kernel
/-- Cell 28 at j = 3094: u = 409824419 + 3094*452984832 = 1401944894627, B = 807520259305234, arrivals 232/278. -/
theorem cell28_arrivals :
    iter 232 807520259305234 = 1 ∧ iter 278 7267682333747105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 807520259305234 ↔ P 7267682333747105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 807520259305234 = iter 277 7267682333747105 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3094: [4, 9, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 57039634 ≠ iter k 513356705 ∧
    iter k 1825304338 ≠ iter k 16427739041 ∧
    iter k 14603546386 ≠ iter k 131431917473 ∧
    iter k 29200510738 ≠ iter k 262804596641 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3094
