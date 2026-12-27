set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3519.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3519, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3519 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3519.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3519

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










/-- Cell 0 at j = 3519: u = 0 + 3519*2 = 7038, B = 4053970, arrivals 130/60. -/
theorem cell0_arrivals :
    iter 130 4053970 = 1 ∧ iter 60 36485729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4053970 ↔ P 36485729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 4053970 = iter 129 36485729 := by
  decide +kernel
/-- Cell 1 at j = 3519: u = 1 + 3519*4 = 14077, B = 8108434, arrivals 131/145. -/
theorem cell1_arrivals :
    iter 131 8108434 = 1 ∧ iter 145 72975905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8108434 ↔ P 72975905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 8108434 = iter 144 72975905 := by
  decide +kernel
/-- Cell 2 at j = 3519: u = 7 + 3519*8 = 28159, B = 16219666, arrivals 94/151. -/
theorem cell2_arrivals :
    iter 94 16219666 = 1 ∧ iter 151 145976993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16219666 ↔ P 145976993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16219666 ≠ iter k 145976993 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3519: u = 11 + 3519*16 = 56315, B = 32437522, arrivals 163/152. -/
theorem cell3_arrivals :
    iter 163 32437522 = 1 ∧ iter 152 291937697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32437522 ↔ P 291937697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32437522 ≠ iter k 291937697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3519: u = 19 + 3519*32 = 112627, B = 64873234, arrivals 153/164. -/
theorem cell4_arrivals :
    iter 153 64873234 = 1 ∧ iter 164 583859105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64873234 ↔ P 583859105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64873234 ≠ iter k 583859105 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3519: u = 3 + 3519*64 = 225219, B = 129726226, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 129726226 = 1 ∧ iter 135 1167536033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129726226 ↔ P 1167536033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 556004. -/
theorem cell5_meet : iter 57 129726226 = iter 57 1167536033 := by
  decide +kernel
/-- Cell 6 at j = 3519: u = 99 + 3519*128 = 450531, B = 259505938, arrivals 174/166. -/
theorem cell6_arrivals :
    iter 174 259505938 = 1 ∧ iter 166 2335553441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259505938 ↔ P 2335553441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 173, value 2. -/
theorem cell6_meet : iter 173 259505938 = iter 173 2335553441 := by
  decide +kernel
/-- Cell 7 at j = 3519: u = 35 + 3519*256 = 900899, B = 518917906, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 518917906 = 1 ∧ iter 118 4670261153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518917906 ↔ P 4670261153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 116888366. -/
theorem cell7_meet : iter 18 518917906 = iter 18 4670261153 := by
  decide +kernel
/-- Cell 8 at j = 3519: u = 419 + 3519*512 = 1802147, B = 1038036754, arrivals 168/157. -/
theorem cell8_arrivals :
    iter 168 1038036754 = 1 ∧ iter 157 9342330785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038036754 ↔ P 9342330785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1038036754 ≠ iter k 9342330785 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3519: u = 675 + 3519*1024 = 3604131, B = 2075979538, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 2075979538 = 1 ∧ iter 158 18683815841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075979538 ↔ P 18683815841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 85, value 218. -/
theorem cell9_meet : iter 85 2075979538 = iter 85 18683815841 := by
  decide +kernel
/-- Cell 10 at j = 3519: u = 163 + 3519*2048 = 7207075, B = 4151275282, arrivals 140/154. -/
theorem cell10_arrivals :
    iter 140 4151275282 = 1 ∧ iter 154 37361477537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4151275282 ↔ P 37361477537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 4151275282 = iter 153 37361477537 := by
  decide +kernel
/-- Cell 11 at j = 3519: u = 1187 + 3519*4096 = 14415011, B = 8303046418, arrivals 155/141. -/
theorem cell11_arrivals :
    iter 155 8303046418 = 1 ∧ iter 141 74727417761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8303046418 ↔ P 74727417761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 8303046418 = iter 154 74727417761 := by
  decide +kernel
/-- Cell 12 at j = 3519: u = 7331 + 3519*8192 = 28834979, B = 16608947986, arrivals 161/180. -/
theorem cell12_arrivals :
    iter 161 16608947986 = 1 ∧ iter 180 149480531873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16608947986 ↔ P 149480531873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16608947986 ≠ iter k 149480531873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3519: u = 3235 + 3519*16384 = 57658531, B = 33211313938, arrivals 143/284. -/
theorem cell13_arrivals :
    iter 143 33211313938 = 1 ∧ iter 284 298901825441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33211313938 ↔ P 298901825441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33211313938 ≠ iter k 298901825441 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3519: u = 11427 + 3519*32768 = 115322019, B = 66425483026, arrivals 144/258. -/
theorem cell14_arrivals :
    iter 144 66425483026 = 1 ∧ iter 258 597829347233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66425483026 ↔ P 597829347233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 257, value 2. -/
theorem cell14_meet : iter 257 66425483026 = iter 257 597829347233 := by
  decide +kernel
/-- Cell 16 at j = 3519: u = 27811 + 3519*131072 = 461270179, B = 265691623186, arrivals 92/146. -/
theorem cell16_arrivals :
    iter 92 265691623186 = 1 ∧ iter 146 2391224608673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265691623186 ↔ P 2391224608673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 265691623186 = iter 145 2391224608673 := by
  decide +kernel
/-- Cell 17 at j = 3519: u = 224419 + 3519*262144 = 922709155, B = 531480473362, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 531480473362 = 1 ∧ iter 147 4783324260257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531480473362 ↔ P 4783324260257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 236. -/
theorem cell17_meet : iter 123 531480473362 = iter 123 4783324260257 := by
  decide +kernel
/-- Cell 18 at j = 3519: u = 93347 + 3519*524288 = 1845062819, B = 1062756183826, arrivals 94/289. -/
theorem cell18_arrivals :
    iter 94 1062756183826 = 1 ∧ iter 289 9564805654433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062756183826 ↔ P 9564805654433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1062756183826 ≠ iter k 9564805654433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3519: u = 409824419 + 3519*452984832 = 1594463448227, B = 918410946178834, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 918410946178834 = 1 ∧ iter 199 8265698515609505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918410946178834 ↔ P 8265698515609505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 10874. -/
theorem cell28_meet : iter 152 918410946178834 = iter 152 8265698515609505 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3519: [2, 3, 4, 8, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16219666 ≠ iter k 145976993 ∧
    iter k 32437522 ≠ iter k 291937697 ∧
    iter k 64873234 ≠ iter k 583859105 ∧
    iter k 1038036754 ≠ iter k 9342330785 ∧
    iter k 16608947986 ≠ iter k 149480531873 ∧
    iter k 33211313938 ≠ iter k 298901825441 ∧
    iter k 1062756183826 ≠ iter k 9564805654433 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3519
