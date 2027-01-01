set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4034.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4034, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4034 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4034.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4034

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










/-- Cell 0 at j = 4034: u = 0 + 4034*2 = 8068, B = 4647250, arrivals 173/119. -/
theorem cell0_arrivals :
    iter 173 4647250 = 1 ∧ iter 119 41825249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4647250 ↔ P 41825249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4647250 = iter 172 41825249 := by
  decide +kernel
/-- Cell 1 at j = 4034: u = 1 + 4034*4 = 16137, B = 9294994, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9294994 = 1 ∧ iter 90 83654945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9294994 ↔ P 83654945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 465275. -/
theorem cell1_meet : iter 17 9294994 = iter 17 83654945 := by
  decide +kernel
/-- Cell 2 at j = 4034: u = 7 + 4034*8 = 32279, B = 18592786, arrivals 129/175. -/
theorem cell2_arrivals :
    iter 129 18592786 = 1 ∧ iter 175 167335073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18592786 ↔ P 167335073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 18592786 = iter 174 167335073 := by
  decide +kernel
/-- Cell 3 at j = 4034: u = 11 + 4034*16 = 64555, B = 37183762, arrivals 111/130. -/
theorem cell3_arrivals :
    iter 111 37183762 = 1 ∧ iter 130 334653857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37183762 ↔ P 334653857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37183762 ≠ iter k 334653857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4034: u = 19 + 4034*32 = 129107, B = 74365714, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 74365714 = 1 ∧ iter 112 669291425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74365714 ↔ P 669291425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 71, value 127637. -/
theorem cell4_meet : iter 71 74365714 = iter 71 669291425 := by
  decide +kernel
/-- Cell 5 at j = 4034: u = 3 + 4034*64 = 258179, B = 148711186, arrivals 197/132. -/
theorem cell5_arrivals :
    iter 197 148711186 = 1 ∧ iter 132 1338400673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148711186 ↔ P 1338400673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148711186 ≠ iter k 1338400673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4034: u = 99 + 4034*128 = 516451, B = 297475858, arrivals 179/190. -/
theorem cell6_arrivals :
    iter 179 297475858 = 1 ∧ iter 190 2677282721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297475858 ↔ P 2677282721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 297475858 ≠ iter k 2677282721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4034: u = 35 + 4034*256 = 1032739, B = 594857746, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 594857746 = 1 ∧ iter 115 5353719713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594857746 ↔ P 5353719713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 93, value 533. -/
theorem cell7_meet : iter 93 594857746 = iter 93 5353719713 := by
  decide +kernel
/-- Cell 8 at j = 4034: u = 419 + 4034*512 = 2065827, B = 1189916434, arrivals 181/116. -/
theorem cell8_arrivals :
    iter 181 1189916434 = 1 ∧ iter 116 10709247905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1189916434 ↔ P 10709247905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1189916434 ≠ iter k 10709247905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4034: u = 675 + 4034*1024 = 4131491, B = 2379738898, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 2379738898 = 1 ∧ iter 128 21417650081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2379738898 ↔ P 21417650081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 190809290. -/
theorem cell9_meet : iter 29 2379738898 = iter 29 21417650081 := by
  decide +kernel
/-- Cell 10 at j = 4034: u = 163 + 4034*2048 = 8261795, B = 4758794002, arrivals 129/118. -/
theorem cell10_arrivals :
    iter 129 4758794002 = 1 ∧ iter 118 42829146017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4758794002 ↔ P 42829146017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4758794002 ≠ iter k 42829146017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4034: u = 1187 + 4034*4096 = 16524451, B = 9518083858, arrivals 195/184. -/
theorem cell11_arrivals :
    iter 195 9518083858 = 1 ∧ iter 184 85662754721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9518083858 ↔ P 85662754721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9518083858 ≠ iter k 85662754721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4034: u = 7331 + 4034*8192 = 33053859, B = 19039022866, arrivals 185/185. -/
theorem cell12_arrivals :
    iter 185 19039022866 = 1 ∧ iter 185 171351205793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19039022866 ↔ P 171351205793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 95735. -/
theorem cell12_meet : iter 81 19039022866 = iter 81 171351205793 := by
  decide +kernel
/-- Cell 13 at j = 4034: u = 3235 + 4034*16384 = 66096291, B = 38071463698, arrivals 121/186. -/
theorem cell13_arrivals :
    iter 121 38071463698 = 1 ∧ iter 186 342643173281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38071463698 ↔ P 342643173281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38071463698 ≠ iter k 342643173281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4034: u = 11427 + 4034*32768 = 132197539, B = 76145782546, arrivals 133/198. -/
theorem cell14_arrivals :
    iter 133 76145782546 = 1 ∧ iter 198 685312042913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76145782546 ↔ P 685312042913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76145782546 ≠ iter k 685312042913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4034: u = 27811 + 4034*131072 = 528772259, B = 304572821266, arrivals 124/189. -/
theorem cell16_arrivals :
    iter 124 304572821266 = 1 ∧ iter 189 2741155391393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304572821266 ↔ P 2741155391393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 304572821266 ≠ iter k 2741155391393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4034: u = 224419 + 4034*262144 = 1057713315, B = 609242869522, arrivals 190/266. -/
theorem cell17_arrivals :
    iter 190 609242869522 = 1 ∧ iter 266 5483185825697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609242869522 ↔ P 5483185825697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 265, value 2. -/
theorem cell17_meet : iter 265 609242869522 = iter 265 5483185825697 := by
  decide +kernel
/-- Cell 18 at j = 4034: u = 93347 + 4034*524288 = 2115071139, B = 1218280976146, arrivals 210/210. -/
theorem cell18_arrivals :
    iter 210 1218280976146 = 1 ∧ iter 210 10964528785313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218280976146 ↔ P 10964528785313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 496195733. -/
theorem cell18_meet : iter 81 1218280976146 = iter 81 10964528785313 := by
  decide +kernel
/-- Cell 28 at j = 4034: u = 409824419 + 4034*452984832 = 1827750636707, B = 1052784366743314, arrivals 318/215. -/
theorem cell28_arrivals :
    iter 318 1052784366743314 = 1 ∧ iter 215 9475059300689825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052784366743314 ↔ P 9475059300689825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1052784366743314 ≠ iter k 9475059300689825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 4034: [3, 5, 6, 8, 10, 11, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 37183762 ≠ iter k 334653857 ∧
    iter k 148711186 ≠ iter k 1338400673 ∧
    iter k 297475858 ≠ iter k 2677282721 ∧
    iter k 1189916434 ≠ iter k 10709247905 ∧
    iter k 4758794002 ≠ iter k 42829146017 ∧
    iter k 9518083858 ≠ iter k 85662754721 ∧
    iter k 38071463698 ≠ iter k 342643173281 ∧
    iter k 76145782546 ≠ iter k 685312042913 ∧
    iter k 304572821266 ≠ iter k 2741155391393 ∧
    iter k 1052784366743314 ≠ iter k 9475059300689825 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4034
