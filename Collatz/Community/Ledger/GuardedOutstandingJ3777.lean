set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3777.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3777, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3777 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3777.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3777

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










/-- Cell 0 at j = 3777: u = 0 + 3777*2 = 7554, B = 4351186, arrivals 176/130. -/
theorem cell0_arrivals :
    iter 176 4351186 = 1 ∧ iter 130 39160673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4351186 ↔ P 39160673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 175, value 2. -/
theorem cell0_meet : iter 175 4351186 = iter 175 39160673 := by
  decide +kernel
/-- Cell 1 at j = 3777: u = 1 + 3777*4 = 15109, B = 8702866, arrivals 66/82. -/
theorem cell1_arrivals :
    iter 66 8702866 = 1 ∧ iter 82 78325793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8702866 ↔ P 78325793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 2. -/
theorem cell1_meet : iter 81 8702866 = iter 81 78325793 := by
  decide +kernel
/-- Cell 2 at j = 3777: u = 7 + 3777*8 = 30223, B = 17408530, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 17408530 = 1 ∧ iter 102 156676769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17408530 ↔ P 156676769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 93161. -/
theorem cell2_meet : iter 44 17408530 = iter 44 156676769 := by
  decide +kernel
/-- Cell 3 at j = 3777: u = 11 + 3777*16 = 60443, B = 34815250, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 34815250 = 1 ∧ iter 133 313337249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34815250 ↔ P 313337249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 7444037. -/
theorem cell3_meet : iter 26 34815250 = iter 26 313337249 := by
  decide +kernel
/-- Cell 4 at j = 3777: u = 19 + 3777*32 = 120883, B = 69628690, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 69628690 = 1 ∧ iter 134 626658209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69628690 ↔ P 626658209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 3308375. -/
theorem cell4_meet : iter 25 69628690 = iter 25 626658209 := by
  decide +kernel
/-- Cell 5 at j = 3777: u = 3 + 3777*64 = 241731, B = 139237138, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 139237138 = 1 ∧ iter 105 1253134241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139237138 ↔ P 1253134241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 35, value 4709873. -/
theorem cell5_meet : iter 35 139237138 = iter 35 1253134241 := by
  decide +kernel
/-- Cell 6 at j = 3777: u = 99 + 3777*128 = 483555, B = 278527762, arrivals 90/125. -/
theorem cell6_arrivals :
    iter 90 278527762 = 1 ∧ iter 125 2506749857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278527762 ↔ P 2506749857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278527762 ≠ iter k 2506749857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3777: u = 35 + 3777*256 = 966947, B = 556961554, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 556961554 = 1 ∧ iter 80 5012653985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556961554 ↔ P 5012653985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83638568. -/
theorem cell7_meet : iter 17 556961554 = iter 17 5012653985 := by
  decide +kernel
/-- Cell 8 at j = 3777: u = 419 + 3777*512 = 1934243, B = 1114124050, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1114124050 = 1 ∧ iter 127 10027116449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1114124050 ↔ P 10027116449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 50420. -/
theorem cell8_meet : iter 81 1114124050 = iter 81 10027116449 := by
  decide +kernel
/-- Cell 9 at j = 3777: u = 675 + 3777*1024 = 3868323, B = 2228154130, arrivals 231/166. -/
theorem cell9_arrivals :
    iter 231 2228154130 = 1 ∧ iter 166 20053387169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2228154130 ↔ P 20053387169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2228154130 ≠ iter k 20053387169 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3777: u = 163 + 3777*2048 = 7735459, B = 4455624466, arrivals 186/129. -/
theorem cell10_arrivals :
    iter 186 4455624466 = 1 ∧ iter 129 40100620193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4455624466 ↔ P 40100620193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4455624466 ≠ iter k 40100620193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3777: u = 1187 + 3777*4096 = 15471779, B = 8911744786, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8911744786 = 1 ∧ iter 130 80205703073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8911744786 ↔ P 80205703073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 119091755. -/
theorem cell11_meet : iter 30 8911744786 = iter 30 80205703073 := by
  decide +kernel
/-- Cell 12 at j = 3777: u = 7331 + 3777*8192 = 30948515, B = 17826344722, arrivals 112/196. -/
theorem cell12_arrivals :
    iter 112 17826344722 = 1 ∧ iter 196 160437102497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17826344722 ↔ P 160437102497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17826344722 = iter 195 160437102497 := by
  decide +kernel
/-- Cell 13 at j = 3777: u = 3235 + 3777*16384 = 61885603, B = 35646107410, arrivals 97/189. -/
theorem cell13_arrivals :
    iter 97 35646107410 = 1 ∧ iter 189 320814966689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35646107410 ↔ P 320814966689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 35646107410 = iter 188 320814966689 := by
  decide +kernel
/-- Cell 14 at j = 3777: u = 11427 + 3777*32768 = 123776163, B = 71295069970, arrivals 171/190. -/
theorem cell14_arrivals :
    iter 171 71295069970 = 1 ∧ iter 190 641655629729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71295069970 ↔ P 641655629729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71295069970 ≠ iter k 641655629729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3777: u = 27811 + 3777*131072 = 495086755, B = 285169970962, arrivals 192/146. -/
theorem cell16_arrivals :
    iter 192 285169970962 = 1 ∧ iter 146 2566529738657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285169970962 ↔ P 2566529738657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 285169970962 = iter 191 2566529738657 := by
  decide +kernel
/-- Cell 17 at j = 3777: u = 224419 + 3777*262144 = 990342307, B = 570437168914, arrivals 212/212. -/
theorem cell17_arrivals :
    iter 212 570437168914 = 1 ∧ iter 212 5133934520225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570437168914 ↔ P 5133934520225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 94, value 255251. -/
theorem cell17_meet : iter 94 570437168914 = iter 94 5133934520225 := by
  decide +kernel
/-- Cell 18 at j = 3777: u = 93347 + 3777*524288 = 1980329123, B = 1140669574930, arrivals 194/221. -/
theorem cell18_arrivals :
    iter 194 1140669574930 = 1 ∧ iter 221 10266026174369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140669574930 ↔ P 10266026174369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1140669574930 ≠ iter k 10266026174369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3777: u = 409824419 + 3777*452984832 = 1711333534883, B = 985728116092690, arrivals 172/245. -/
theorem cell28_arrivals :
    iter 172 985728116092690 = 1 ∧ iter 245 8871553044834209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985728116092690 ↔ P 8871553044834209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 985728116092690 ≠ iter k 8871553044834209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3777: [6, 9, 10, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 278527762 ≠ iter k 2506749857 ∧
    iter k 2228154130 ≠ iter k 20053387169 ∧
    iter k 4455624466 ≠ iter k 40100620193 ∧
    iter k 71295069970 ≠ iter k 641655629729 ∧
    iter k 1140669574930 ≠ iter k 10266026174369 ∧
    iter k 985728116092690 ≠ iter k 8871553044834209 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3777
