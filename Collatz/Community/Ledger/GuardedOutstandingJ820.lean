set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 820.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 820, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 820 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 820.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ820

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










/-- Cell 0 at j = 820: u = 0 + 820*2 = 1640, B = 944722, arrivals 131/93. -/
theorem cell0_arrivals :
    iter 131 944722 = 1 ∧ iter 93 8502497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944722 ↔ P 8502497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 944722 = iter 130 8502497 := by
  decide +kernel
/-- Cell 1 at j = 820: u = 1 + 820*4 = 3281, B = 1889938, arrivals 132/132. -/
theorem cell1_arrivals :
    iter 132 1889938 = 1 ∧ iter 132 17009441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889938 ↔ P 17009441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 28, value 101027. -/
theorem cell1_meet : iter 28 1889938 = iter 28 17009441 := by
  decide +kernel
/-- Cell 2 at j = 820: u = 7 + 820*8 = 6567, B = 3782674, arrivals 179/179. -/
theorem cell2_arrivals :
    iter 179 3782674 = 1 ∧ iter 179 34044065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3782674 ↔ P 34044065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 47. -/
theorem cell2_meet : iter 113 3782674 = iter 113 34044065 := by
  decide +kernel
/-- Cell 3 at j = 820: u = 11 + 820*16 = 13131, B = 7563538, arrivals 107/172. -/
theorem cell3_arrivals :
    iter 107 7563538 = 1 ∧ iter 172 68071841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7563538 ↔ P 68071841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7563538 ≠ iter k 68071841 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 820: u = 19 + 820*32 = 26259, B = 15125266, arrivals 162/116. -/
theorem cell4_arrivals :
    iter 162 15125266 = 1 ∧ iter 116 136127393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15125266 ↔ P 136127393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 15125266 = iter 161 136127393 := by
  decide +kernel
/-- Cell 5 at j = 820: u = 3 + 820*64 = 52483, B = 30230290, arrivals 106/79. -/
theorem cell5_arrivals :
    iter 106 30230290 = 1 ∧ iter 79 272072609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30230290 ↔ P 272072609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30230290 ≠ iter k 272072609 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 820: u = 99 + 820*128 = 105059, B = 60514066, arrivals 45/145. -/
theorem cell6_arrivals :
    iter 45 60514066 = 1 ∧ iter 145 544626593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60514066 ↔ P 544626593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 60514066 = iter 144 544626593 := by
  decide +kernel
/-- Cell 7 at j = 820: u = 35 + 820*256 = 209955, B = 120934162, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 120934162 = 1 ∧ iter 100 1088407457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120934162 ↔ P 1088407457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12107072. -/
theorem cell7_meet : iter 16 120934162 = iter 16 1088407457 := by
  decide +kernel
/-- Cell 8 at j = 820: u = 419 + 820*512 = 420259, B = 242069266, arrivals 112/120. -/
theorem cell8_arrivals :
    iter 112 242069266 = 1 ∧ iter 120 2178623393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242069266 ↔ P 2178623393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 119, value 2. -/
theorem cell8_meet : iter 119 242069266 = iter 119 2178623393 := by
  decide +kernel
/-- Cell 9 at j = 820: u = 675 + 820*1024 = 840355, B = 484044562, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 484044562 = 1 ∧ iter 110 4356401057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484044562 ↔ P 4356401057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 9702767. -/
theorem cell9_meet : iter 31 484044562 = iter 31 4356401057 := by
  decide +kernel
/-- Cell 10 at j = 820: u = 163 + 820*2048 = 1679523, B = 967405330, arrivals 103/187. -/
theorem cell10_arrivals :
    iter 103 967405330 = 1 ∧ iter 187 8706647969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 967405330 ↔ P 8706647969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 967405330 = iter 186 8706647969 := by
  decide +kernel
/-- Cell 11 at j = 820: u = 1187 + 820*4096 = 3359907, B = 1935306514, arrivals 66/66. -/
theorem cell11_arrivals :
    iter 66 1935306514 = 1 ∧ iter 66 17417758625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1935306514 ↔ P 17417758625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 20434484. -/
theorem cell11_meet : iter 24 1935306514 = iter 24 17417758625 := by
  decide +kernel
/-- Cell 12 at j = 820: u = 7331 + 820*8192 = 6724771, B = 3873468178, arrivals 189/151. -/
theorem cell12_arrivals :
    iter 189 3873468178 = 1 ∧ iter 151 34861213601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3873468178 ↔ P 34861213601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 3873468178 = iter 188 34861213601 := by
  decide +kernel
/-- Cell 13 at j = 820: u = 3235 + 820*16384 = 13438115, B = 7740354322, arrivals 117/190. -/
theorem cell13_arrivals :
    iter 117 7740354322 = 1 ∧ iter 190 69663188897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7740354322 ↔ P 69663188897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7740354322 ≠ iter k 69663188897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 820: u = 11427 + 820*32768 = 26881187, B = 15483563794, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 15483563794 = 1 ∧ iter 118 139352074145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15483563794 ↔ P 139352074145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 2589347. -/
theorem cell14_meet : iter 49 15483563794 = iter 49 139352074145 := by
  decide +kernel
/-- Cell 16 at j = 820: u = 27811 + 820*131072 = 107506851, B = 61923946258, arrivals 185/185. -/
theorem cell16_arrivals :
    iter 185 61923946258 = 1 ∧ iter 185 557315516321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61923946258 ↔ P 557315516321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 1456265. -/
theorem cell16_meet : iter 55 61923946258 = iter 55 557315516321 := by
  decide +kernel
/-- Cell 17 at j = 820: u = 224419 + 820*262144 = 215182499, B = 123945119506, arrivals 194/175. -/
theorem cell17_arrivals :
    iter 194 123945119506 = 1 ∧ iter 175 1115506075553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123945119506 ↔ P 1115506075553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 123945119506 ≠ iter k 1115506075553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 820: u = 93347 + 820*524288 = 430009507, B = 247685476114, arrivals 157/241. -/
theorem cell18_arrivals :
    iter 157 247685476114 = 1 ∧ iter 241 2229169285025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247685476114 ↔ P 2229169285025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 247685476114 = iter 240 2229169285025 := by
  decide +kernel
/-- Cell 28 at j = 820: u = 409824419 + 820*452984832 = 371857386659, B = 214189854715666, arrivals 181/246. -/
theorem cell28_arrivals :
    iter 181 214189854715666 = 1 ∧ iter 246 1927708692440993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214189854715666 ↔ P 1927708692440993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 214189854715666 ≠ iter k 1927708692440993 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 820: [3, 5, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7563538 ≠ iter k 68071841 ∧
    iter k 30230290 ≠ iter k 272072609 ∧
    iter k 7740354322 ≠ iter k 69663188897 ∧
    iter k 123945119506 ≠ iter k 1115506075553 ∧
    iter k 214189854715666 ≠ iter k 1927708692440993 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ820
