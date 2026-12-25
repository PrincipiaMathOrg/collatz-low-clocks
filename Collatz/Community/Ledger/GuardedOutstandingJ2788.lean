set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2788.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2788, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2788 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2788.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2788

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










/-- Cell 0 at j = 2788: u = 0 + 2788*2 = 5576, B = 3211858, arrivals 174/128. -/
theorem cell0_arrivals :
    iter 174 3211858 = 1 ∧ iter 128 28906721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3211858 ↔ P 28906721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3211858 = iter 173 28906721 := by
  decide +kernel
/-- Cell 1 at j = 2788: u = 1 + 2788*4 = 11153, B = 6424210, arrivals 110/156. -/
theorem cell1_arrivals :
    iter 110 6424210 = 1 ∧ iter 156 57817889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6424210 ↔ P 57817889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 155, value 2. -/
theorem cell1_meet : iter 155 6424210 = iter 155 57817889 := by
  decide +kernel
/-- Cell 2 at j = 2788: u = 7 + 2788*8 = 22311, B = 12851218, arrivals 68/165. -/
theorem cell2_arrivals :
    iter 68 12851218 = 1 ∧ iter 165 115660961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12851218 ↔ P 115660961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12851218 ≠ iter k 115660961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2788: u = 11 + 2788*16 = 44619, B = 25700626, arrivals 196/196. -/
theorem cell3_arrivals :
    iter 196 25700626 = 1 ∧ iter 196 231305633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25700626 ↔ P 231305633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 90, value 134138. -/
theorem cell3_meet : iter 90 25700626 = iter 90 231305633 := by
  decide +kernel
/-- Cell 4 at j = 2788: u = 19 + 2788*32 = 89235, B = 51399442, arrivals 140/140. -/
theorem cell4_arrivals :
    iter 140 51399442 = 1 ∧ iter 140 462594977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51399442 ↔ P 462594977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1929656. -/
theorem cell4_meet : iter 19 51399442 = iter 19 462594977 := by
  decide +kernel
/-- Cell 5 at j = 2788: u = 3 + 2788*64 = 178435, B = 102778642, arrivals 244/71. -/
theorem cell5_arrivals :
    iter 244 102778642 = 1 ∧ iter 71 925007777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102778642 ↔ P 925007777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102778642 ≠ iter k 925007777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2788: u = 99 + 2788*128 = 356963, B = 205610770, arrivals 72/104. -/
theorem cell6_arrivals :
    iter 72 205610770 = 1 ∧ iter 104 1850496929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205610770 ↔ P 1850496929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 2. -/
theorem cell6_meet : iter 103 205610770 = iter 103 1850496929 := by
  decide +kernel
/-- Cell 7 at j = 2788: u = 35 + 2788*256 = 713763, B = 411127570, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 411127570 = 1 ∧ iter 73 3700148129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411127570 ↔ P 3700148129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41159180. -/
theorem cell7_meet : iter 16 411127570 = iter 16 3700148129 := by
  decide +kernel
/-- Cell 8 at j = 2788: u = 419 + 2788*512 = 1427875, B = 822456082, arrivals 144/106. -/
theorem cell8_arrivals :
    iter 144 822456082 = 1 ∧ iter 106 7402104737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822456082 ↔ P 7402104737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 822456082 = iter 143 7402104737 := by
  decide +kernel
/-- Cell 9 at j = 2788: u = 675 + 2788*1024 = 2855587, B = 1644818194, arrivals 145/126. -/
theorem cell9_arrivals :
    iter 145 1644818194 = 1 ∧ iter 126 14803363745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1644818194 ↔ P 14803363745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1644818194 ≠ iter k 14803363745 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2788: u = 163 + 2788*2048 = 5709987, B = 3288952594, arrivals 165/203. -/
theorem cell10_arrivals :
    iter 165 3288952594 = 1 ∧ iter 203 29600573345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3288952594 ↔ P 29600573345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3288952594 = iter 202 29600573345 := by
  decide +kernel
/-- Cell 11 at j = 2788: u = 1187 + 2788*4096 = 11420835, B = 6578401042, arrivals 147/166. -/
theorem cell11_arrivals :
    iter 147 6578401042 = 1 ∧ iter 166 59205609377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6578401042 ↔ P 59205609377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6578401042 ≠ iter k 59205609377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2788: u = 7331 + 2788*8192 = 22846627, B = 13159657234, arrivals 78/175. -/
theorem cell12_arrivals :
    iter 78 13159657234 = 1 ∧ iter 175 118436915105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13159657234 ↔ P 118436915105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13159657234 ≠ iter k 118436915105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2788: u = 3235 + 2788*16384 = 45681827, B = 26312732434, arrivals 298/179. -/
theorem cell13_arrivals :
    iter 298 26312732434 = 1 ∧ iter 179 236814591905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26312732434 ↔ P 236814591905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26312732434 ≠ iter k 236814591905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2788: u = 11427 + 2788*32768 = 91368611, B = 52628320018, arrivals 134/207. -/
theorem cell14_arrivals :
    iter 134 52628320018 = 1 ∧ iter 207 473654880161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52628320018 ↔ P 473654880161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 52628320018 ≠ iter k 473654880161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2788: u = 27811 + 2788*131072 = 365456547, B = 210502971154, arrivals 152/239. -/
theorem cell16_arrivals :
    iter 152 210502971154 = 1 ∧ iter 239 1894526740385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210502971154 ↔ P 1894526740385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 210502971154 ≠ iter k 1894526740385 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2788: u = 224419 + 2788*262144 = 731081891, B = 421103169298, arrivals 210/210. -/
theorem cell17_arrivals :
    iter 210 421103169298 = 1 ∧ iter 210 3789928523681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421103169298 ↔ P 3789928523681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 80, value 4234862. -/
theorem cell17_meet : iter 80 421103169298 = iter 80 3789928523681 := by
  decide +kernel
/-- Cell 18 at j = 2788: u = 93347 + 2788*524288 = 1461808291, B = 842001575698, arrivals 184/184. -/
theorem cell18_arrivals :
    iter 184 842001575698 = 1 ∧ iter 184 7578014181281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842001575698 ↔ P 7578014181281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 78, value 3763406. -/
theorem cell18_meet : iter 78 842001575698 = iter 78 7578014181281 := by
  decide +kernel
/-- Cell 28 at j = 2788: u = 409824419 + 2788*452984832 = 1263331536035, B = 727678964756242, arrivals 243/205. -/
theorem cell28_arrivals :
    iter 243 727678964756242 = 1 ∧ iter 205 6549110682806177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 727678964756242 ↔ P 6549110682806177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 242, value 2. -/
theorem cell28_meet : iter 242 727678964756242 = iter 242 6549110682806177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2788: [2, 5, 9, 11, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12851218 ≠ iter k 115660961 ∧
    iter k 102778642 ≠ iter k 925007777 ∧
    iter k 1644818194 ≠ iter k 14803363745 ∧
    iter k 6578401042 ≠ iter k 59205609377 ∧
    iter k 13159657234 ≠ iter k 118436915105 ∧
    iter k 26312732434 ≠ iter k 236814591905 ∧
    iter k 52628320018 ≠ iter k 473654880161 ∧
    iter k 210502971154 ≠ iter k 1894526740385 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2788
