set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3109.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3109, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3109 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3109.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3109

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










/-- Cell 0 at j = 3109: u = 0 + 3109*2 = 6218, B = 3581650, arrivals 49/133. -/
theorem cell0_arrivals :
    iter 49 3581650 = 1 ∧ iter 133 32234849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3581650 ↔ P 32234849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 3581650 = iter 132 32234849 := by
  decide +kernel
/-- Cell 1 at j = 3109: u = 1 + 3109*4 = 12437, B = 7163794, arrivals 134/134. -/
theorem cell1_arrivals :
    iter 134 7163794 = 1 ∧ iter 134 64474145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7163794 ↔ P 64474145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 27, value 85097. -/
theorem cell1_meet : iter 27 7163794 = iter 27 64474145 := by
  decide +kernel
/-- Cell 2 at j = 3109: u = 7 + 3109*8 = 24879, B = 14330386, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14330386 = 1 ∧ iter 135 128973473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14330386 ↔ P 128973473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 209. -/
theorem cell2_meet : iter 108 14330386 = iter 108 128973473 := by
  decide +kernel
/-- Cell 3 at j = 3109: u = 11 + 3109*16 = 49755, B = 28658962, arrivals 147/147. -/
theorem cell3_arrivals :
    iter 147 28658962 = 1 ∧ iter 147 257930657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28658962 ↔ P 257930657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 2420831. -/
theorem cell3_meet : iter 21 28658962 = iter 21 257930657 := by
  decide +kernel
/-- Cell 4 at j = 3109: u = 19 + 3109*32 = 99507, B = 57316114, arrivals 137/175. -/
theorem cell4_arrivals :
    iter 137 57316114 = 1 ∧ iter 175 515845025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57316114 ↔ P 515845025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 57316114 = iter 174 515845025 := by
  decide +kernel
/-- Cell 5 at j = 3109: u = 3 + 3109*64 = 198979, B = 114611986, arrivals 130/76. -/
theorem cell5_arrivals :
    iter 130 114611986 = 1 ∧ iter 76 1031507873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114611986 ↔ P 1031507873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 114611986 = iter 129 1031507873 := by
  decide +kernel
/-- Cell 6 at j = 3109: u = 99 + 3109*128 = 398051, B = 229277458, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 229277458 = 1 ∧ iter 139 2063497121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229277458 ↔ P 2063497121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 102, value 2630. -/
theorem cell6_meet : iter 102 229277458 = iter 102 2063497121 := by
  decide +kernel
/-- Cell 7 at j = 3109: u = 35 + 3109*256 = 795939, B = 458460946, arrivals 151/178. -/
theorem cell7_arrivals :
    iter 151 458460946 = 1 ∧ iter 178 4126148513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458460946 ↔ P 4126148513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 458460946 ≠ iter k 4126148513 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3109: u = 419 + 3109*512 = 1592227, B = 917122834, arrivals 103/133. -/
theorem cell8_arrivals :
    iter 103 917122834 = 1 ∧ iter 133 8254105505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917122834 ↔ P 8254105505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 132, value 2. -/
theorem cell8_meet : iter 132 917122834 = iter 132 8254105505 := by
  decide +kernel
/-- Cell 9 at j = 3109: u = 675 + 3109*1024 = 3184291, B = 1834151698, arrivals 104/218. -/
theorem cell9_arrivals :
    iter 104 1834151698 = 1 ∧ iter 218 16507365281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1834151698 ↔ P 16507365281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 217, value 2. -/
theorem cell9_meet : iter 217 1834151698 = iter 217 16507365281 := by
  decide +kernel
/-- Cell 10 at j = 3109: u = 163 + 3109*2048 = 6367395, B = 3667619602, arrivals 265/181. -/
theorem cell10_arrivals :
    iter 265 3667619602 = 1 ∧ iter 181 33008576417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3667619602 ↔ P 33008576417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 264, value 2. -/
theorem cell10_meet : iter 264 3667619602 = iter 264 33008576417 := by
  decide +kernel
/-- Cell 11 at j = 3109: u = 1187 + 3109*4096 = 12735651, B = 7335735058, arrivals 155/117. -/
theorem cell11_arrivals :
    iter 155 7335735058 = 1 ∧ iter 117 66021615521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7335735058 ↔ P 66021615521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 7335735058 = iter 154 66021615521 := by
  decide +kernel
/-- Cell 12 at j = 3109: u = 7331 + 3109*8192 = 25476259, B = 14674325266, arrivals 107/305. -/
theorem cell12_arrivals :
    iter 107 14674325266 = 1 ∧ iter 305 132068927393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14674325266 ↔ P 132068927393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 304, value 2. -/
theorem cell12_meet : iter 304 14674325266 = iter 304 132068927393 := by
  decide +kernel
/-- Cell 13 at j = 3109: u = 3235 + 3109*16384 = 50941091, B = 29342068498, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 29342068498 = 1 ∧ iter 184 264078616481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29342068498 ↔ P 264078616481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 29342068498 = iter 183 264078616481 := by
  decide +kernel
/-- Cell 14 at j = 3109: u = 11427 + 3109*32768 = 101887139, B = 58686992146, arrivals 193/147. -/
theorem cell14_arrivals :
    iter 193 58686992146 = 1 ∧ iter 147 528182929313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58686992146 ↔ P 528182929313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 58686992146 = iter 192 528182929313 := by
  decide +kernel
/-- Cell 16 at j = 3109: u = 27811 + 3109*131072 = 407530659, B = 234737659666, arrivals 160/252. -/
theorem cell16_arrivals :
    iter 160 234737659666 = 1 ∧ iter 252 2112638936993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234737659666 ↔ P 2112638936993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 251, value 2. -/
theorem cell16_meet : iter 251 234737659666 = iter 251 2112638936993 := by
  decide +kernel
/-- Cell 17 at j = 3109: u = 224419 + 3109*262144 = 815230115, B = 469572546322, arrivals 188/161. -/
theorem cell17_arrivals :
    iter 188 469572546322 = 1 ∧ iter 161 4226152916897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469572546322 ↔ P 4226152916897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 469572546322 ≠ iter k 4226152916897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3109: u = 93347 + 3109*524288 = 1630104739, B = 938940329746, arrivals 273/254. -/
theorem cell18_arrivals :
    iter 273 938940329746 = 1 ∧ iter 254 8450462967713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938940329746 ↔ P 8450462967713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 938940329746 ≠ iter k 8450462967713 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3109: u = 409824419 + 3109*452984832 = 1408739667107, B = 811434048253714, arrivals 240/232. -/
theorem cell28_arrivals :
    iter 240 811434048253714 = 1 ∧ iter 232 7302906434283425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811434048253714 ↔ P 7302906434283425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 811434048253714 = iter 239 7302906434283425 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3109: [7, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 458460946 ≠ iter k 4126148513 ∧
    iter k 469572546322 ≠ iter k 4226152916897 ∧
    iter k 938940329746 ≠ iter k 8450462967713 :=
  ⟨cell7_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3109
