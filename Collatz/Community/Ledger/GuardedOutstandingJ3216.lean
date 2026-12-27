set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3216.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3216, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3216 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3216.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3216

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










/-- Cell 0 at j = 3216: u = 0 + 3216*2 = 6432, B = 3704914, arrivals 152/152. -/
theorem cell0_arrivals :
    iter 152 3704914 = 1 ∧ iter 152 33344225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3704914 ↔ P 33344225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 62, value 40196. -/
theorem cell0_meet : iter 62 3704914 = iter 62 33344225 := by
  decide +kernel
/-- Cell 1 at j = 3216: u = 1 + 3216*4 = 12865, B = 7410322, arrivals 61/61. -/
theorem cell1_arrivals :
    iter 61 7410322 = 1 ∧ iter 61 66692897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7410322 ↔ P 66692897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 37136. -/
theorem cell1_meet : iter 33 7410322 = iter 33 66692897 := by
  decide +kernel
/-- Cell 2 at j = 3216: u = 7 + 3216*8 = 25735, B = 14823442, arrivals 81/143. -/
theorem cell2_arrivals :
    iter 81 14823442 = 1 ∧ iter 143 133410977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14823442 ↔ P 133410977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 14823442 = iter 142 133410977 := by
  decide +kernel
/-- Cell 3 at j = 3216: u = 11 + 3216*16 = 51467, B = 29645074, arrivals 128/112. -/
theorem cell3_arrivals :
    iter 128 29645074 = 1 ∧ iter 112 266805665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29645074 ↔ P 266805665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 29645074 = iter 127 266805665 := by
  decide +kernel
/-- Cell 4 at j = 3216: u = 19 + 3216*32 = 102931, B = 59288338, arrivals 129/129. -/
theorem cell4_arrivals :
    iter 129 59288338 = 1 ∧ iter 129 533595041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59288338 ↔ P 533595041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 127055. -/
theorem cell4_meet : iter 58 59288338 = iter 58 533595041 := by
  decide +kernel
/-- Cell 5 at j = 3216: u = 3 + 3216*64 = 205827, B = 118556434, arrivals 84/203. -/
theorem cell5_arrivals :
    iter 84 118556434 = 1 ∧ iter 203 1067007905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118556434 ↔ P 1067007905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118556434 ≠ iter k 1067007905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3216: u = 99 + 3216*128 = 411747, B = 237166354, arrivals 307/85. -/
theorem cell6_arrivals :
    iter 307 237166354 = 1 ∧ iter 85 2134497185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237166354 ↔ P 2134497185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 306, value 2. -/
theorem cell6_meet : iter 306 237166354 = iter 306 2134497185 := by
  decide +kernel
/-- Cell 7 at j = 3216: u = 35 + 3216*256 = 823331, B = 474238738, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 474238738 = 1 ∧ iter 102 4268148641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474238738 ↔ P 4268148641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47477423. -/
theorem cell7_meet : iter 16 474238738 = iter 16 4268148641 := by
  decide +kernel
/-- Cell 8 at j = 3216: u = 419 + 3216*512 = 1647011, B = 948678418, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 948678418 = 1 ∧ iter 149 8538105761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948678418 ↔ P 8538105761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 71231222. -/
theorem cell8_meet : iter 18 948678418 = iter 18 8538105761 := by
  decide +kernel
/-- Cell 9 at j = 3216: u = 675 + 3216*1024 = 3293859, B = 1897262866, arrivals 88/134. -/
theorem cell9_arrivals :
    iter 88 1897262866 = 1 ∧ iter 134 17075365793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1897262866 ↔ P 17075365793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 1897262866 = iter 133 17075365793 := by
  decide +kernel
/-- Cell 10 at j = 3216: u = 163 + 3216*2048 = 6586531, B = 3793841938, arrivals 227/151. -/
theorem cell10_arrivals :
    iter 227 3793841938 = 1 ∧ iter 151 34144577441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3793841938 ↔ P 34144577441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3793841938 = iter 226 34144577441 := by
  decide +kernel
/-- Cell 11 at j = 3216: u = 1187 + 3216*4096 = 13173923, B = 7588179730, arrivals 90/120. -/
theorem cell11_arrivals :
    iter 90 7588179730 = 1 ∧ iter 120 68293617569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7588179730 ↔ P 68293617569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 119, value 2. -/
theorem cell11_meet : iter 119 7588179730 = iter 119 68293617569 := by
  decide +kernel
/-- Cell 12 at j = 3216: u = 7331 + 3216*8192 = 26352803, B = 15179214610, arrivals 145/153. -/
theorem cell12_arrivals :
    iter 145 15179214610 = 1 ∧ iter 153 136612931489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15179214610 ↔ P 136612931489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 15179214610 = iter 152 136612931489 := by
  decide +kernel
/-- Cell 13 at j = 3216: u = 3235 + 3216*16384 = 52694179, B = 30351847186, arrivals 219/230. -/
theorem cell13_arrivals :
    iter 219 30351847186 = 1 ∧ iter 230 273166624673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30351847186 ↔ P 273166624673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30351847186 ≠ iter k 273166624673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3216: u = 11427 + 3216*32768 = 105393315, B = 60706549522, arrivals 123/166. -/
theorem cell14_arrivals :
    iter 123 60706549522 = 1 ∧ iter 166 546358945697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60706549522 ↔ P 546358945697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 60706549522 ≠ iter k 546358945697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3216: u = 27811 + 3216*131072 = 421555363, B = 242815889170, arrivals 125/168. -/
theorem cell16_arrivals :
    iter 125 242815889170 = 1 ∧ iter 168 2185343002529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242815889170 ↔ P 2185343002529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 242815889170 ≠ iter k 2185343002529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3216: u = 224419 + 3216*262144 = 843279523, B = 485729005330, arrivals 142/196. -/
theorem cell17_arrivals :
    iter 142 485729005330 = 1 ∧ iter 196 4371561047969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485729005330 ↔ P 4371561047969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 485729005330 = iter 195 4371561047969 := by
  decide +kernel
/-- Cell 18 at j = 3216: u = 93347 + 3216*524288 = 1686203555, B = 971253247762, arrivals 127/181. -/
theorem cell18_arrivals :
    iter 127 971253247762 = 1 ∧ iter 181 8741279229857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971253247762 ↔ P 8741279229857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 971253247762 = iter 180 8741279229857 := by
  decide +kernel
/-- Cell 28 at j = 3216: u = 409824419 + 3216*452984832 = 1457209044131, B = 839352409419538, arrivals 202/232. -/
theorem cell28_arrivals :
    iter 202 839352409419538 = 1 ∧ iter 232 7554171684775841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839352409419538 ↔ P 7554171684775841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 231, value 2. -/
theorem cell28_meet : iter 231 839352409419538 = iter 231 7554171684775841 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3216: [5, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118556434 ≠ iter k 1067007905 ∧
    iter k 30351847186 ≠ iter k 273166624673 ∧
    iter k 60706549522 ≠ iter k 546358945697 ∧
    iter k 242815889170 ≠ iter k 2185343002529 :=
  ⟨cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3216
