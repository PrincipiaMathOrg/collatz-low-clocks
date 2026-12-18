set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 508.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 508, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 508 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 508.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ508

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










/-- Cell 0 at j = 508: u = 0 + 508*2 = 1016, B = 585298, arrivals 86/124. -/
theorem cell0_arrivals :
    iter 86 585298 = 1 ∧ iter 124 5267681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585298 ↔ P 5267681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 123, value 2. -/
theorem cell0_meet : iter 123 585298 = iter 123 5267681 := by
  decide +kernel
/-- Cell 1 at j = 508: u = 1 + 508*4 = 2033, B = 1171090, arrivals 87/125. -/
theorem cell1_arrivals :
    iter 87 1171090 = 1 ∧ iter 125 10539809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171090 ↔ P 10539809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 1171090 = iter 124 10539809 := by
  decide +kernel
/-- Cell 2 at j = 508: u = 7 + 508*8 = 4071, B = 2344978, arrivals 72/118. -/
theorem cell2_arrivals :
    iter 72 2344978 = 1 ∧ iter 118 21104801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2344978 ↔ P 21104801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 2344978 = iter 117 21104801 := by
  decide +kernel
/-- Cell 3 at j = 508: u = 11 + 508*16 = 8139, B = 4688146, arrivals 146/103. -/
theorem cell3_arrivals :
    iter 146 4688146 = 1 ∧ iter 103 42193313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4688146 ↔ P 42193313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4688146 ≠ iter k 42193313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 508: u = 19 + 508*32 = 16275, B = 9374482, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 9374482 = 1 ∧ iter 120 84370337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9374482 ↔ P 84370337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 7535. -/
theorem cell4_meet : iter 61 9374482 = iter 61 84370337 := by
  decide +kernel
/-- Cell 5 at j = 508: u = 3 + 508*64 = 32515, B = 18728722, arrivals 91/129. -/
theorem cell5_arrivals :
    iter 91 18728722 = 1 ∧ iter 129 168558497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18728722 ↔ P 168558497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 128, value 2. -/
theorem cell5_meet : iter 128 18728722 = iter 128 168558497 := by
  decide +kernel
/-- Cell 6 at j = 508: u = 99 + 508*128 = 65123, B = 37510930, arrivals 76/298. -/
theorem cell6_arrivals :
    iter 76 37510930 = 1 ∧ iter 298 337598369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37510930 ↔ P 337598369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 297, value 2. -/
theorem cell6_meet : iter 297 37510930 = iter 297 337598369 := by
  decide +kernel
/-- Cell 7 at j = 508: u = 35 + 508*256 = 130083, B = 74927890, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 74927890 = 1 ∧ iter 150 674351009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74927890 ↔ P 674351009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7501250. -/
theorem cell7_meet : iter 16 74927890 = iter 16 674351009 := by
  decide +kernel
/-- Cell 8 at j = 508: u = 419 + 508*512 = 260515, B = 150056722, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 150056722 = 1 ∧ iter 132 1350510497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150056722 ↔ P 1350510497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 93998. -/
theorem cell8_meet : iter 36 150056722 = iter 36 1350510497 := by
  decide +kernel
/-- Cell 9 at j = 508: u = 675 + 508*1024 = 520867, B = 300019474, arrivals 109/198. -/
theorem cell9_arrivals :
    iter 109 300019474 = 1 ∧ iter 198 2700175265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300019474 ↔ P 2700175265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 300019474 ≠ iter k 2700175265 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 508: u = 163 + 508*2048 = 1040547, B = 599355154, arrivals 134/199. -/
theorem cell10_arrivals :
    iter 134 599355154 = 1 ∧ iter 199 5394196385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599355154 ↔ P 5394196385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 599355154 ≠ iter k 5394196385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 508: u = 1187 + 508*4096 = 2081955, B = 1199206162, arrivals 200/143. -/
theorem cell11_arrivals :
    iter 200 1199206162 = 1 ∧ iter 143 10792855457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199206162 ↔ P 10792855457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1199206162 ≠ iter k 10792855457 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 508: u = 7331 + 508*8192 = 4168867, B = 2401267474, arrivals 82/182. -/
theorem cell12_arrivals :
    iter 82 2401267474 = 1 ∧ iter 182 21611407265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2401267474 ↔ P 21611407265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 181, value 2. -/
theorem cell12_meet : iter 181 2401267474 = iter 181 21611407265 := by
  decide +kernel
/-- Cell 13 at j = 508: u = 3235 + 508*16384 = 8326307, B = 4795952914, arrivals 167/164. -/
theorem cell13_arrivals :
    iter 167 4795952914 = 1 ∧ iter 164 43163576225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4795952914 ↔ P 43163576225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4795952914 ≠ iter k 43163576225 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 508: u = 11427 + 508*32768 = 16657571, B = 9594760978, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 9594760978 = 1 ∧ iter 130 86352848801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9594760978 ↔ P 86352848801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 17115200. -/
theorem cell14_meet : iter 44 9594760978 = iter 44 86352848801 := by
  decide +kernel
/-- Cell 16 at j = 508: u = 27811 + 508*131072 = 66612387, B = 38368734994, arrivals 102/148. -/
theorem cell16_arrivals :
    iter 102 38368734994 = 1 ∧ iter 148 345318614945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38368734994 ↔ P 345318614945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 147, value 2. -/
theorem cell16_meet : iter 147 38368734994 = iter 147 345318614945 := by
  decide +kernel
/-- Cell 17 at j = 508: u = 224419 + 508*262144 = 133393571, B = 76834696978, arrivals 149/133. -/
theorem cell17_arrivals :
    iter 149 76834696978 = 1 ∧ iter 133 691512272801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76834696978 ↔ P 691512272801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 148, value 2. -/
theorem cell17_meet : iter 148 76834696978 = iter 148 691512272801 := by
  decide +kernel
/-- Cell 18 at j = 508: u = 93347 + 508*524288 = 266431651, B = 153464631058, arrivals 150/234. -/
theorem cell18_arrivals :
    iter 150 153464631058 = 1 ∧ iter 234 1381181679521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153464631058 ↔ P 1381181679521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 233, value 2. -/
theorem cell18_meet : iter 233 153464631058 = iter 233 1381181679521 := by
  decide +kernel
/-- Cell 28 at j = 508: u = 409824419 + 508*452984832 = 230526119075, B = 132783044587282, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 132783044587282 = 1 ∧ iter 220 1195047401285537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132783044587282 ↔ P 1195047401285537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 236859286664. -/
theorem cell28_meet : iter 44 132783044587282 = iter 44 1195047401285537 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 508: [3, 9, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4688146 ≠ iter k 42193313 ∧
    iter k 300019474 ≠ iter k 2700175265 ∧
    iter k 599355154 ≠ iter k 5394196385 ∧
    iter k 1199206162 ≠ iter k 10792855457 ∧
    iter k 4795952914 ≠ iter k 43163576225 :=
  ⟨cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ508
