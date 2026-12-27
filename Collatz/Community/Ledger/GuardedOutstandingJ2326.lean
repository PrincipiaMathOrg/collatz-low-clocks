set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2326.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2326, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2326 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2326.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2326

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










/-- Cell 0 at j = 2326: u = 0 + 2326*2 = 4652, B = 2679634, arrivals 169/169. -/
theorem cell0_arrivals :
    iter 169 2679634 = 1 ∧ iter 169 24116705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2679634 ↔ P 24116705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 5528. -/
theorem cell0_meet : iter 85 2679634 = iter 85 24116705 := by
  decide +kernel
/-- Cell 1 at j = 2326: u = 1 + 2326*4 = 9305, B = 5359762, arrivals 94/94. -/
theorem cell1_arrivals :
    iter 94 5359762 = 1 ∧ iter 94 48237857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5359762 ↔ P 48237857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 536582. -/
theorem cell1_meet : iter 16 5359762 = iter 16 48237857 := by
  decide +kernel
/-- Cell 2 at j = 2326: u = 7 + 2326*8 = 18615, B = 10722322, arrivals 98/114. -/
theorem cell2_arrivals :
    iter 98 10722322 = 1 ∧ iter 114 96500897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10722322 ↔ P 96500897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10722322 = iter 113 96500897 := by
  decide +kernel
/-- Cell 3 at j = 2326: u = 11 + 2326*16 = 37227, B = 21442834, arrivals 53/153. -/
theorem cell3_arrivals :
    iter 53 21442834 = 1 ∧ iter 153 192985505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21442834 ↔ P 192985505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 21442834 = iter 152 192985505 := by
  decide +kernel
/-- Cell 4 at j = 2326: u = 19 + 2326*32 = 74451, B = 42883858, arrivals 119/154. -/
theorem cell4_arrivals :
    iter 119 42883858 = 1 ∧ iter 154 385954721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42883858 ↔ P 385954721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42883858 ≠ iter k 385954721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2326: u = 3 + 2326*64 = 148867, B = 85747474, arrivals 101/117. -/
theorem cell5_arrivals :
    iter 101 85747474 = 1 ∧ iter 117 771727265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85747474 ↔ P 771727265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 85747474 = iter 116 771727265 := by
  decide +kernel
/-- Cell 6 at j = 2326: u = 99 + 2326*128 = 297827, B = 171548434, arrivals 156/137. -/
theorem cell6_arrivals :
    iter 156 171548434 = 1 ∧ iter 137 1543935905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171548434 ↔ P 1543935905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 171548434 ≠ iter k 1543935905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2326: u = 35 + 2326*256 = 595491, B = 343002898, arrivals 103/130. -/
theorem cell7_arrivals :
    iter 103 343002898 = 1 ∧ iter 130 3087026081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343002898 ↔ P 3087026081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 343002898 ≠ iter k 3087026081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2326: u = 419 + 2326*512 = 1191331, B = 686206738, arrivals 177/104. -/
theorem cell8_arrivals :
    iter 177 686206738 = 1 ∧ iter 104 6175860641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686206738 ↔ P 6175860641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 686206738 ≠ iter k 6175860641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2326: u = 675 + 2326*1024 = 2382499, B = 1372319506, arrivals 124/170. -/
theorem cell9_arrivals :
    iter 124 1372319506 = 1 ∧ iter 170 12350875553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1372319506 ↔ P 12350875553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1372319506 = iter 169 12350875553 := by
  decide +kernel
/-- Cell 10 at j = 2326: u = 163 + 2326*2048 = 4763811, B = 2743955218, arrivals 106/160. -/
theorem cell10_arrivals :
    iter 106 2743955218 = 1 ∧ iter 160 24695596961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2743955218 ↔ P 24695596961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2743955218 = iter 159 24695596961 := by
  decide +kernel
/-- Cell 11 at j = 2326: u = 1187 + 2326*4096 = 9528483, B = 5488406290, arrivals 115/161. -/
theorem cell11_arrivals :
    iter 115 5488406290 = 1 ∧ iter 161 49395656609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5488406290 ↔ P 49395656609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 5488406290 = iter 160 49395656609 := by
  decide +kernel
/-- Cell 12 at j = 2326: u = 7331 + 2326*8192 = 19061923, B = 10979667730, arrivals 181/162. -/
theorem cell12_arrivals :
    iter 181 10979667730 = 1 ∧ iter 162 98817009569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10979667730 ↔ P 98817009569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10979667730 ≠ iter k 98817009569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2326: u = 3235 + 2326*16384 = 38112419, B = 21952753426, arrivals 220/174. -/
theorem cell13_arrivals :
    iter 220 21952753426 = 1 ∧ iter 174 197574780833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21952753426 ↔ P 197574780833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 21952753426 = iter 219 197574780833 := by
  decide +kernel
/-- Cell 14 at j = 2326: u = 11427 + 2326*32768 = 76229795, B = 43908362002, arrivals 164/164. -/
theorem cell14_arrivals :
    iter 164 43908362002 = 1 ∧ iter 164 395175258017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43908362002 ↔ P 395175258017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 102, value 167852. -/
theorem cell14_meet : iter 102 43908362002 = iter 102 395175258017 := by
  decide +kernel
/-- Cell 16 at j = 2326: u = 27811 + 2326*131072 = 304901283, B = 175623139090, arrivals 185/120. -/
theorem cell16_arrivals :
    iter 185 175623139090 = 1 ∧ iter 120 1580608251809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175623139090 ↔ P 1580608251809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 175623139090 ≠ iter k 1580608251809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2326: u = 224419 + 2326*262144 = 609971363, B = 351343505170, arrivals 186/129. -/
theorem cell17_arrivals :
    iter 186 351343505170 = 1 ∧ iter 129 3162091546529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351343505170 ↔ P 3162091546529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 351343505170 ≠ iter k 3162091546529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2326: u = 93347 + 2326*524288 = 1219587235, B = 702482247442, arrivals 225/149. -/
theorem cell18_arrivals :
    iter 225 702482247442 = 1 ∧ iter 149 6322340226977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 702482247442 ↔ P 6322340226977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 702482247442 = iter 224 6322340226977 := by
  decide +kernel
/-- Cell 28 at j = 2326: u = 409824419 + 2326*452984832 = 1054052543651, B = 607134265143058, arrivals 173/173. -/
theorem cell28_arrivals :
    iter 173 607134265143058 = 1 ∧ iter 173 5464208386287521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607134265143058 ↔ P 5464208386287521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 151, value 533. -/
theorem cell28_meet : iter 151 607134265143058 = iter 151 5464208386287521 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2326: [4, 6, 7, 8, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 42883858 ≠ iter k 385954721 ∧
    iter k 171548434 ≠ iter k 1543935905 ∧
    iter k 343002898 ≠ iter k 3087026081 ∧
    iter k 686206738 ≠ iter k 6175860641 ∧
    iter k 10979667730 ≠ iter k 98817009569 ∧
    iter k 175623139090 ≠ iter k 1580608251809 ∧
    iter k 351343505170 ≠ iter k 3162091546529 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2326
