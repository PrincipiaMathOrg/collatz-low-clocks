set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2868.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2868, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2868 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2868.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2868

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










/-- Cell 0 at j = 2868: u = 0 + 2868*2 = 5736, B = 3304018, arrivals 60/98. -/
theorem cell0_arrivals :
    iter 60 3304018 = 1 ∧ iter 98 29736161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3304018 ↔ P 29736161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3304018 = iter 97 29736161 := by
  decide +kernel
/-- Cell 1 at j = 2868: u = 1 + 2868*4 = 11473, B = 6608530, arrivals 137/137. -/
theorem cell1_arrivals :
    iter 137 6608530 = 1 ∧ iter 137 59476769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6608530 ↔ P 59476769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 99353. -/
theorem cell1_meet : iter 33 6608530 = iter 33 59476769 := by
  decide +kernel
/-- Cell 2 at j = 2868: u = 7 + 2868*8 = 22951, B = 13219858, arrivals 130/138. -/
theorem cell2_arrivals :
    iter 130 13219858 = 1 ∧ iter 138 118978721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13219858 ↔ P 118978721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13219858 = iter 137 118978721 := by
  decide +kernel
/-- Cell 3 at j = 2868: u = 11 + 2868*16 = 45899, B = 26437906, arrivals 101/128. -/
theorem cell3_arrivals :
    iter 101 26437906 = 1 ∧ iter 128 237941153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26437906 ↔ P 237941153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26437906 ≠ iter k 237941153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2868: u = 19 + 2868*32 = 91795, B = 52874002, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 52874002 = 1 ∧ iter 148 475866017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52874002 ↔ P 475866017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 24, value 1674857. -/
theorem cell4_meet : iter 24 52874002 = iter 24 475866017 := by
  decide +kernel
/-- Cell 5 at j = 2868: u = 3 + 2868*64 = 183555, B = 105727762, arrivals 103/114. -/
theorem cell5_arrivals :
    iter 103 105727762 = 1 ∧ iter 114 951549857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105727762 ↔ P 951549857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105727762 ≠ iter k 951549857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2868: u = 99 + 2868*128 = 367203, B = 211509010, arrivals 66/245. -/
theorem cell6_arrivals :
    iter 66 211509010 = 1 ∧ iter 245 1903581089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211509010 ↔ P 1903581089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 211509010 ≠ iter k 1903581089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2868: u = 35 + 2868*256 = 734243, B = 422924050, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 422924050 = 1 ∧ iter 116 3806316449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422924050 ↔ P 3806316449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 42340160. -/
theorem cell7_meet : iter 16 422924050 = iter 16 3806316449 := by
  decide +kernel
/-- Cell 8 at j = 2868: u = 419 + 2868*512 = 1468835, B = 846049042, arrivals 106/190. -/
theorem cell8_arrivals :
    iter 106 846049042 = 1 ∧ iter 190 7614441377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846049042 ↔ P 7614441377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 846049042 = iter 189 7614441377 := by
  decide +kernel
/-- Cell 9 at j = 2868: u = 675 + 2868*1024 = 2937507, B = 1692004114, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1692004114 = 1 ∧ iter 134 15228037025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692004114 ↔ P 15228037025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 73, value 80669. -/
theorem cell9_meet : iter 73 1692004114 = iter 73 15228037025 := by
  decide +kernel
/-- Cell 10 at j = 2868: u = 163 + 2868*2048 = 5873827, B = 3383324434, arrivals 138/154. -/
theorem cell10_arrivals :
    iter 138 3383324434 = 1 ∧ iter 154 30449919905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3383324434 ↔ P 30449919905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 3383324434 = iter 153 30449919905 := by
  decide +kernel
/-- Cell 11 at j = 2868: u = 1187 + 2868*4096 = 11748515, B = 6767144722, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 6767144722 = 1 ∧ iter 136 60904302497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6767144722 ↔ P 60904302497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 71452820. -/
theorem cell11_meet : iter 24 6767144722 = iter 24 60904302497 := by
  decide +kernel
/-- Cell 12 at j = 2868: u = 7331 + 2868*8192 = 23501987, B = 13537144594, arrivals 129/213. -/
theorem cell12_arrivals :
    iter 129 13537144594 = 1 ∧ iter 213 121834301345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13537144594 ↔ P 121834301345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 13537144594 = iter 212 121834301345 := by
  decide +kernel
/-- Cell 13 at j = 2868: u = 3235 + 2868*16384 = 46992547, B = 27067707154, arrivals 160/222. -/
theorem cell13_arrivals :
    iter 160 27067707154 = 1 ∧ iter 222 243609364385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27067707154 ↔ P 243609364385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 221, value 2. -/
theorem cell13_meet : iter 221 27067707154 = iter 221 243609364385 := by
  decide +kernel
/-- Cell 14 at j = 2868: u = 11427 + 2868*32768 = 93990051, B = 54138269458, arrivals 112/139. -/
theorem cell14_arrivals :
    iter 112 54138269458 = 1 ∧ iter 139 487244425121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54138269458 ↔ P 487244425121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 54138269458 ≠ iter k 487244425121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2868: u = 27811 + 2868*131072 = 375942307, B = 216542768914, arrivals 217/141. -/
theorem cell16_arrivals :
    iter 217 216542768914 = 1 ∧ iter 141 1948884920225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216542768914 ↔ P 1948884920225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 216542768914 = iter 216 1948884920225 := by
  decide +kernel
/-- Cell 17 at j = 2868: u = 224419 + 2868*262144 = 752053411, B = 433182764818, arrivals 218/237. -/
theorem cell17_arrivals :
    iter 218 433182764818 = 1 ∧ iter 237 3898644883361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433182764818 ↔ P 3898644883361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 433182764818 ≠ iter k 3898644883361 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2868: u = 93347 + 2868*524288 = 1503751331, B = 866160766738, arrivals 116/143. -/
theorem cell18_arrivals :
    iter 116 866160766738 = 1 ∧ iter 143 7795446900641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866160766738 ↔ P 7795446900641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 866160766738 ≠ iter k 7795446900641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2868: u = 409824419 + 2868*452984832 = 1299570322595, B = 748552505814802, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 748552505814802 = 1 ∧ iter 262 6736972552333217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748552505814802 ↔ P 6736972552333217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 633733077764. -/
theorem cell28_meet : iter 53 748552505814802 = iter 53 6736972552333217 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2868: [3, 5, 6, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26437906 ≠ iter k 237941153 ∧
    iter k 105727762 ≠ iter k 951549857 ∧
    iter k 211509010 ≠ iter k 1903581089 ∧
    iter k 54138269458 ≠ iter k 487244425121 ∧
    iter k 433182764818 ≠ iter k 3898644883361 ∧
    iter k 866160766738 ≠ iter k 7795446900641 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2868
