set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1591.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1591, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1591 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1591.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1591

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










/-- Cell 0 at j = 1591: u = 0 + 1591*2 = 3182, B = 1832914, arrivals 151/67. -/
theorem cell0_arrivals :
    iter 151 1832914 = 1 ∧ iter 67 16496225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1832914 ↔ P 16496225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 150, value 2. -/
theorem cell0_meet : iter 150 1832914 = iter 150 16496225 := by
  decide +kernel
/-- Cell 1 at j = 1591: u = 1 + 1591*4 = 6365, B = 3666322, arrivals 106/133. -/
theorem cell1_arrivals :
    iter 106 3666322 = 1 ∧ iter 133 32996897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3666322 ↔ P 32996897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3666322 ≠ iter k 32996897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1591: u = 7 + 1591*8 = 12735, B = 7335442, arrivals 153/153. -/
theorem cell2_arrivals :
    iter 153 7335442 = 1 ∧ iter 153 66018977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7335442 ↔ P 66018977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 40, value 69788. -/
theorem cell2_meet : iter 40 7335442 = iter 40 66018977 := by
  decide +kernel
/-- Cell 3 at j = 1591: u = 11 + 1591*16 = 25467, B = 14669074, arrivals 154/154. -/
theorem cell3_arrivals :
    iter 154 14669074 = 1 ∧ iter 154 132021665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14669074 ↔ P 132021665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 33, value 661601. -/
theorem cell3_meet : iter 33 14669074 = iter 33 132021665 := by
  decide +kernel
/-- Cell 4 at j = 1591: u = 19 + 1591*32 = 50931, B = 29336338, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 29336338 = 1 ∧ iter 136 264027041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29336338 ↔ P 264027041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 38, value 41348. -/
theorem cell4_meet : iter 38 29336338 = iter 38 264027041 := by
  decide +kernel
/-- Cell 5 at j = 1591: u = 3 + 1591*64 = 101827, B = 58652434, arrivals 156/118. -/
theorem cell5_arrivals :
    iter 156 58652434 = 1 ∧ iter 118 527871905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58652434 ↔ P 527871905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 155, value 2. -/
theorem cell5_meet : iter 155 58652434 = iter 155 527871905 := by
  decide +kernel
/-- Cell 6 at j = 1591: u = 99 + 1591*128 = 203747, B = 117358354, arrivals 157/81. -/
theorem cell6_arrivals :
    iter 157 117358354 = 1 ∧ iter 81 1056225185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117358354 ↔ P 1056225185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 117358354 = iter 156 1056225185 := by
  decide +kernel
/-- Cell 7 at j = 1591: u = 35 + 1591*256 = 407331, B = 234622738, arrivals 242/120. -/
theorem cell7_arrivals :
    iter 242 234622738 = 1 ∧ iter 120 2111604641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234622738 ↔ P 2111604641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 241, value 2. -/
theorem cell7_meet : iter 241 234622738 = iter 241 2111604641 := by
  decide +kernel
/-- Cell 8 at j = 1591: u = 419 + 1591*512 = 815011, B = 469446418, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 469446418 = 1 ∧ iter 148 4225017761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469446418 ↔ P 4225017761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 14870351. -/
theorem cell8_meet : iter 24 469446418 = iter 24 4225017761 := by
  decide +kernel
/-- Cell 9 at j = 1591: u = 675 + 1591*1024 = 1629859, B = 938798866, arrivals 160/160. -/
theorem cell9_arrivals :
    iter 160 938798866 = 1 ∧ iter 160 8449189793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938798866 ↔ P 8449189793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 9912575. -/
theorem cell9_meet : iter 24 938798866 = iter 24 8449189793 := by
  decide +kernel
/-- Cell 10 at j = 1591: u = 163 + 1591*2048 = 3258531, B = 1876913938, arrivals 123/123. -/
theorem cell10_arrivals :
    iter 123 1876913938 = 1 ∧ iter 123 16892225441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1876913938 ↔ P 16892225441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 53, value 58853. -/
theorem cell10_meet : iter 53 1876913938 = iter 53 16892225441 := by
  decide +kernel
/-- Cell 11 at j = 1591: u = 1187 + 1591*4096 = 6517923, B = 3754323730, arrivals 135/246. -/
theorem cell11_arrivals :
    iter 135 3754323730 = 1 ∧ iter 246 33788913569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3754323730 ↔ P 33788913569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3754323730 ≠ iter k 33788913569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1591: u = 7331 + 1591*8192 = 13040803, B = 7511502610, arrivals 152/163. -/
theorem cell12_arrivals :
    iter 152 7511502610 = 1 ∧ iter 163 67603523489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7511502610 ↔ P 67603523489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7511502610 ≠ iter k 67603523489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1591: u = 3235 + 1591*16384 = 26070179, B = 15016423186, arrivals 183/175. -/
theorem cell13_arrivals :
    iter 183 15016423186 = 1 ∧ iter 175 135147808673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15016423186 ↔ P 135147808673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 182, value 2. -/
theorem cell13_meet : iter 182 15016423186 = iter 182 135147808673 := by
  decide +kernel
/-- Cell 14 at j = 1591: u = 11427 + 1591*32768 = 52145315, B = 30035701522, arrivals 173/138. -/
theorem cell14_arrivals :
    iter 173 30035701522 = 1 ∧ iter 138 270321313697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30035701522 ↔ P 270321313697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30035701522 ≠ iter k 270321313697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1591: u = 27811 + 1591*131072 = 208563363, B = 120132497170, arrivals 232/156. -/
theorem cell16_arrivals :
    iter 232 120132497170 = 1 ∧ iter 156 1081192474529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120132497170 ↔ P 1081192474529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 231, value 2. -/
theorem cell16_meet : iter 231 120132497170 = iter 231 1081192474529 := by
  decide +kernel
/-- Cell 17 at j = 1591: u = 224419 + 1591*262144 = 417295523, B = 240362221330, arrivals 157/168. -/
theorem cell17_arrivals :
    iter 157 240362221330 = 1 ∧ iter 168 2163259991969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240362221330 ↔ P 2163259991969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 240362221330 ≠ iter k 2163259991969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1591: u = 93347 + 1591*524288 = 834235555, B = 480519679762, arrivals 131/145. -/
theorem cell18_arrivals :
    iter 131 480519679762 = 1 ∧ iter 145 4324677117857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480519679762 ↔ P 4324677117857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 480519679762 = iter 144 4324677117857 := by
  decide +kernel
/-- Cell 28 at j = 1591: u = 409824419 + 1591*452984832 = 721108692131, B = 415358606667538, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 415358606667538 = 1 ∧ iter 220 3738227460007841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415358606667538 ↔ P 3738227460007841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 109765847702. -/
theorem cell28_meet : iter 42 415358606667538 = iter 42 3738227460007841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1591: [1, 11, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3666322 ≠ iter k 32996897 ∧
    iter k 3754323730 ≠ iter k 33788913569 ∧
    iter k 7511502610 ≠ iter k 67603523489 ∧
    iter k 30035701522 ≠ iter k 270321313697 ∧
    iter k 240362221330 ≠ iter k 2163259991969 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1591
