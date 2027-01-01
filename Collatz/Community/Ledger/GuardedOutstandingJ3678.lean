set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3678.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3678, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3678 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3678.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3678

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










/-- Cell 0 at j = 3678: u = 0 + 3678*2 = 7356, B = 4237138, arrivals 103/157. -/
theorem cell0_arrivals :
    iter 103 4237138 = 1 ∧ iter 157 38134241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4237138 ↔ P 38134241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4237138 = iter 156 38134241 := by
  decide +kernel
/-- Cell 1 at j = 3678: u = 1 + 3678*4 = 14713, B = 8474770, arrivals 123/196. -/
theorem cell1_arrivals :
    iter 123 8474770 = 1 ∧ iter 196 76272929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8474770 ↔ P 76272929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8474770 ≠ iter k 76272929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3678: u = 7 + 3678*8 = 29431, B = 16952338, arrivals 113/113. -/
theorem cell2_arrivals :
    iter 113 16952338 = 1 ∧ iter 113 152571041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16952338 ↔ P 152571041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 77, value 110474. -/
theorem cell2_meet : iter 77 16952338 = iter 77 152571041 := by
  decide +kernel
/-- Cell 3 at j = 3678: u = 11 + 3678*16 = 58859, B = 33902866, arrivals 179/160. -/
theorem cell3_arrivals :
    iter 179 33902866 = 1 ∧ iter 160 305125793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33902866 ↔ P 305125793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33902866 ≠ iter k 305125793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3678: u = 19 + 3678*32 = 117715, B = 67803922, arrivals 188/104. -/
theorem cell4_arrivals :
    iter 188 67803922 = 1 ∧ iter 104 610235297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67803922 ↔ P 610235297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 187, value 2. -/
theorem cell4_meet : iter 187 67803922 = iter 187 610235297 := by
  decide +kernel
/-- Cell 5 at j = 3678: u = 3 + 3678*64 = 235395, B = 135587602, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 135587602 = 1 ∧ iter 108 1220288417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135587602 ↔ P 1220288417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 6442382. -/
theorem cell5_meet : iter 25 135587602 = iter 25 1220288417 := by
  decide +kernel
/-- Cell 6 at j = 3678: u = 99 + 3678*128 = 470883, B = 271228690, arrivals 117/163. -/
theorem cell6_arrivals :
    iter 117 271228690 = 1 ∧ iter 163 2441058209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271228690 ↔ P 2441058209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 271228690 = iter 162 2441058209 := by
  decide +kernel
/-- Cell 7 at j = 3678: u = 35 + 3678*256 = 941603, B = 542363410, arrivals 164/110. -/
theorem cell7_arrivals :
    iter 164 542363410 = 1 ∧ iter 110 4881270689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542363410 ↔ P 4881270689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 542363410 = iter 163 4881270689 := by
  decide +kernel
/-- Cell 8 at j = 3678: u = 419 + 3678*512 = 1883555, B = 1084927762, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1084927762 = 1 ∧ iter 108 9764349857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084927762 ↔ P 9764349857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 122192192. -/
theorem cell8_meet : iter 19 1084927762 = iter 19 9764349857 := by
  decide +kernel
/-- Cell 9 at j = 3678: u = 675 + 3678*1024 = 3766947, B = 2169761554, arrivals 166/185. -/
theorem cell9_arrivals :
    iter 166 2169761554 = 1 ∧ iter 185 19527853985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2169761554 ↔ P 19527853985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2169761554 ≠ iter k 19527853985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3678: u = 163 + 3678*2048 = 7532707, B = 4338839314, arrivals 113/167. -/
theorem cell10_arrivals :
    iter 113 4338839314 = 1 ∧ iter 167 39049553825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4338839314 ↔ P 39049553825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4338839314 = iter 166 39049553825 := by
  decide +kernel
/-- Cell 11 at j = 3678: u = 1187 + 3678*4096 = 15066275, B = 8678174482, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 8678174482 = 1 ∧ iter 133 78103570337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8678174482 ↔ P 78103570337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 68723228. -/
theorem cell11_meet : iter 26 8678174482 = iter 26 78103570337 := by
  decide +kernel
/-- Cell 12 at j = 3678: u = 7331 + 3678*8192 = 30137507, B = 17359204114, arrivals 134/169. -/
theorem cell12_arrivals :
    iter 134 17359204114 = 1 ∧ iter 169 156232837025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17359204114 ↔ P 156232837025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17359204114 ≠ iter k 156232837025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3678: u = 3235 + 3678*16384 = 60263587, B = 34711826194, arrivals 143/170. -/
theorem cell13_arrivals :
    iter 143 34711826194 = 1 ∧ iter 170 312406435745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34711826194 ↔ P 312406435745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34711826194 ≠ iter k 312406435745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3678: u = 11427 + 3678*32768 = 120532131, B = 69426507538, arrivals 133/174. -/
theorem cell14_arrivals :
    iter 133 69426507538 = 1 ∧ iter 174 624838567841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69426507538 ↔ P 624838567841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69426507538 ≠ iter k 624838567841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3678: u = 27811 + 3678*131072 = 482110627, B = 277695721234, arrivals 192/119. -/
theorem cell16_arrivals :
    iter 192 277695721234 = 1 ∧ iter 119 2499261491105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277695721234 ↔ P 2499261491105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277695721234 ≠ iter k 2499261491105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3678: u = 224419 + 3678*262144 = 964390051, B = 555488669458, arrivals 136/201. -/
theorem cell17_arrivals :
    iter 136 555488669458 = 1 ∧ iter 201 4999398025121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555488669458 ↔ P 4999398025121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 555488669458 ≠ iter k 4999398025121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3678: u = 93347 + 3678*524288 = 1928424611, B = 1110772576018, arrivals 175/175. -/
theorem cell18_arrivals :
    iter 175 1110772576018 = 1 ∧ iter 175 9996953184161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110772576018 ↔ P 9996953184161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 101. -/
theorem cell18_meet : iter 157 1110772576018 = iter 157 9996953184161 := by
  decide +kernel
/-- Cell 28 at j = 3678: u = 409824419 + 3678*452984832 = 1666488036515, B = 959897109032722, arrivals 180/321. -/
theorem cell28_arrivals :
    iter 180 959897109032722 = 1 ∧ iter 321 8639073981294497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959897109032722 ↔ P 8639073981294497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 959897109032722 ≠ iter k 8639073981294497 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3678: [1, 3, 9, 12, 13, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8474770 ≠ iter k 76272929 ∧
    iter k 33902866 ≠ iter k 305125793 ∧
    iter k 2169761554 ≠ iter k 19527853985 ∧
    iter k 17359204114 ≠ iter k 156232837025 ∧
    iter k 34711826194 ≠ iter k 312406435745 ∧
    iter k 69426507538 ≠ iter k 624838567841 ∧
    iter k 277695721234 ≠ iter k 2499261491105 ∧
    iter k 555488669458 ≠ iter k 4999398025121 ∧
    iter k 959897109032722 ≠ iter k 8639073981294497 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3678
