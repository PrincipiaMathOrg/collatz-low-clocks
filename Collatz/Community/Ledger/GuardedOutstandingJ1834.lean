set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1834.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1834, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1834 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1834.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1834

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










/-- Cell 0 at j = 1834: u = 0 + 1834*2 = 3668, B = 2112850, arrivals 102/72. -/
theorem cell0_arrivals :
    iter 102 2112850 = 1 ∧ iter 72 19015649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2112850 ↔ P 19015649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 101, value 2. -/
theorem cell0_meet : iter 101 2112850 = iter 101 19015649 := by
  decide +kernel
/-- Cell 1 at j = 1834: u = 1 + 1834*4 = 7337, B = 4226194, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 4226194 = 1 ∧ iter 119 38035745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4226194 ↔ P 38035745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 55, value 2684. -/
theorem cell1_meet : iter 55 4226194 = iter 55 38035745 := by
  decide +kernel
/-- Cell 2 at j = 1834: u = 7 + 1834*8 = 14679, B = 8455186, arrivals 120/169. -/
theorem cell2_arrivals :
    iter 120 8455186 = 1 ∧ iter 169 76096673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8455186 ↔ P 76096673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8455186 ≠ iter k 76096673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1834: u = 11 + 1834*16 = 29355, B = 16908562, arrivals 121/105. -/
theorem cell3_arrivals :
    iter 121 16908562 = 1 ∧ iter 105 152177057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16908562 ↔ P 152177057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 16908562 = iter 120 152177057 := by
  decide +kernel
/-- Cell 4 at j = 1834: u = 19 + 1834*32 = 58707, B = 33815314, arrivals 217/198. -/
theorem cell4_arrivals :
    iter 217 33815314 = 1 ∧ iter 198 304337825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33815314 ↔ P 304337825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33815314 ≠ iter k 304337825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1834: u = 3 + 1834*64 = 117379, B = 67610386, arrivals 134/161. -/
theorem cell5_arrivals :
    iter 134 67610386 = 1 ∧ iter 161 608493473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67610386 ↔ P 608493473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 67610386 ≠ iter k 608493473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1834: u = 99 + 1834*128 = 234851, B = 135274258, arrivals 219/219. -/
theorem cell6_arrivals :
    iter 219 135274258 = 1 ∧ iter 219 1217468321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135274258 ↔ P 1217468321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 11426654. -/
theorem cell6_meet : iter 21 135274258 = iter 21 1217468321 := by
  decide +kernel
/-- Cell 7 at j = 1834: u = 35 + 1834*256 = 469539, B = 270454546, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 270454546 = 1 ∧ iter 125 2434090913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270454546 ↔ P 2434090913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 70, value 3827. -/
theorem cell7_meet : iter 70 270454546 = iter 70 2434090913 := by
  decide +kernel
/-- Cell 8 at j = 1834: u = 419 + 1834*512 = 939427, B = 541110034, arrivals 175/175. -/
theorem cell8_arrivals :
    iter 175 541110034 = 1 ∧ iter 175 4869990305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541110034 ↔ P 4869990305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 137123138. -/
theorem cell8_meet : iter 21 541110034 = iter 21 4869990305 := by
  decide +kernel
/-- Cell 9 at j = 1834: u = 675 + 1834*1024 = 1878691, B = 1082126098, arrivals 195/119. -/
theorem cell9_arrivals :
    iter 195 1082126098 = 1 ∧ iter 119 9739134881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082126098 ↔ P 9739134881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 1082126098 = iter 194 9739134881 := by
  decide +kernel
/-- Cell 10 at j = 1834: u = 163 + 1834*2048 = 3756195, B = 2163568402, arrivals 96/193. -/
theorem cell10_arrivals :
    iter 96 2163568402 = 1 ∧ iter 193 19472115617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2163568402 ↔ P 19472115617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2163568402 ≠ iter k 19472115617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1834: u = 1187 + 1834*4096 = 7513251, B = 4327632658, arrivals 129/151. -/
theorem cell11_arrivals :
    iter 129 4327632658 = 1 ∧ iter 151 38948693921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4327632658 ↔ P 38948693921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 4327632658 = iter 150 38948693921 := by
  decide +kernel
/-- Cell 12 at j = 1834: u = 7331 + 1834*8192 = 15031459, B = 8658120466, arrivals 114/168. -/
theorem cell12_arrivals :
    iter 114 8658120466 = 1 ∧ iter 168 77923084193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8658120466 ↔ P 77923084193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8658120466 = iter 167 77923084193 := by
  decide +kernel
/-- Cell 13 at j = 1834: u = 3235 + 1834*16384 = 30051491, B = 17309658898, arrivals 169/115. -/
theorem cell13_arrivals :
    iter 169 17309658898 = 1 ∧ iter 115 155786930081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17309658898 ↔ P 155786930081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 17309658898 = iter 168 155786930081 := by
  decide +kernel
/-- Cell 14 at j = 1834: u = 11427 + 1834*32768 = 60107939, B = 34622172946, arrivals 227/189. -/
theorem cell14_arrivals :
    iter 227 34622172946 = 1 ∧ iter 189 311599556513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34622172946 ↔ P 311599556513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 34622172946 = iter 226 311599556513 := by
  decide +kernel
/-- Cell 16 at j = 1834: u = 27811 + 1834*131072 = 240413859, B = 138478382866, arrivals 102/172. -/
theorem cell16_arrivals :
    iter 102 138478382866 = 1 ∧ iter 172 1246305445793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138478382866 ↔ P 1246305445793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 138478382866 = iter 171 1246305445793 := by
  decide +kernel
/-- Cell 17 at j = 1834: u = 224419 + 1834*262144 = 480996515, B = 277053992722, arrivals 89/135. -/
theorem cell17_arrivals :
    iter 89 277053992722 = 1 ∧ iter 135 2493485934497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277053992722 ↔ P 2493485934497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 134, value 2. -/
theorem cell17_meet : iter 134 277053992722 = iter 134 2493485934497 := by
  decide +kernel
/-- Cell 18 at j = 1834: u = 93347 + 1834*524288 = 961637539, B = 553903222546, arrivals 174/231. -/
theorem cell18_arrivals :
    iter 174 553903222546 = 1 ∧ iter 231 4985129002913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553903222546 ↔ P 4985129002913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 553903222546 ≠ iter k 4985129002913 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1834: u = 409824419 + 1834*452984832 = 831184006307, B = 478761987632914, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 478761987632914 = 1 ∧ iter 198 4308857888696225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478761987632914 ↔ P 4308857888696225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 5158928. -/
theorem cell28_meet : iter 139 478761987632914 = iter 139 4308857888696225 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1834: [2, 4, 5, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8455186 ≠ iter k 76096673 ∧
    iter k 33815314 ≠ iter k 304337825 ∧
    iter k 67610386 ≠ iter k 608493473 ∧
    iter k 2163568402 ≠ iter k 19472115617 ∧
    iter k 553903222546 ≠ iter k 4985129002913 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1834
