set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3178.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3178, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3178 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3178.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3178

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










/-- Cell 0 at j = 3178: u = 0 + 3178*2 = 6356, B = 3661138, arrivals 160/152. -/
theorem cell0_arrivals :
    iter 160 3661138 = 1 ∧ iter 152 32950241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3661138 ↔ P 32950241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3661138 = iter 159 32950241 := by
  decide +kernel
/-- Cell 1 at j = 3178: u = 1 + 3178*4 = 12713, B = 7322770, arrivals 134/161. -/
theorem cell1_arrivals :
    iter 134 7322770 = 1 ∧ iter 161 65904929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7322770 ↔ P 65904929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7322770 ≠ iter k 65904929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3178: u = 7 + 3178*8 = 25431, B = 14648338, arrivals 173/162. -/
theorem cell2_arrivals :
    iter 173 14648338 = 1 ∧ iter 162 131835041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14648338 ↔ P 131835041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14648338 ≠ iter k 131835041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3178: u = 11 + 3178*16 = 50859, B = 29294866, arrivals 144/117. -/
theorem cell3_arrivals :
    iter 144 29294866 = 1 ∧ iter 117 263653793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29294866 ↔ P 263653793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29294866 ≠ iter k 263653793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3178: u = 19 + 3178*32 = 101715, B = 58587922, arrivals 80/148. -/
theorem cell4_arrivals :
    iter 80 58587922 = 1 ∧ iter 148 527291297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58587922 ↔ P 527291297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 58587922 = iter 147 527291297 := by
  decide +kernel
/-- Cell 5 at j = 3178: u = 3 + 3178*64 = 203395, B = 117155602, arrivals 138/222. -/
theorem cell5_arrivals :
    iter 138 117155602 = 1 ∧ iter 222 1054400417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117155602 ↔ P 1054400417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 221, value 2. -/
theorem cell5_meet : iter 221 117155602 = iter 221 1054400417 := by
  decide +kernel
/-- Cell 6 at j = 3178: u = 99 + 3178*128 = 406883, B = 234364690, arrivals 147/147. -/
theorem cell6_arrivals :
    iter 147 234364690 = 1 ∧ iter 147 2109282209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234364690 ↔ P 2109282209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 96, value 2126. -/
theorem cell6_meet : iter 96 234364690 = iter 96 2109282209 := by
  decide +kernel
/-- Cell 7 at j = 3178: u = 35 + 3178*256 = 813603, B = 468635410, arrivals 151/178. -/
theorem cell7_arrivals :
    iter 151 468635410 = 1 ∧ iter 178 4217718689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468635410 ↔ P 4217718689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 468635410 ≠ iter k 4217718689 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3178: u = 419 + 3178*512 = 1627555, B = 937471762, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 937471762 = 1 ∧ iter 160 8437245857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 937471762 ↔ P 8437245857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 237565487. -/
theorem cell8_meet : iter 21 937471762 = iter 21 8437245857 := by
  decide +kernel
/-- Cell 9 at j = 3178: u = 675 + 3178*1024 = 3254947, B = 1874849554, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1874849554 = 1 ∧ iter 123 16873645985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1874849554 ↔ P 16873645985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 76448. -/
theorem cell9_meet : iter 97 1874849554 = iter 97 16873645985 := by
  decide +kernel
/-- Cell 10 at j = 3178: u = 163 + 3178*2048 = 6508707, B = 3749015314, arrivals 143/170. -/
theorem cell10_arrivals :
    iter 143 3749015314 = 1 ∧ iter 170 33741137825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3749015314 ↔ P 33741137825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3749015314 ≠ iter k 33741137825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3178: u = 1187 + 3178*4096 = 13018275, B = 7498526482, arrivals 209/152. -/
theorem cell11_arrivals :
    iter 209 7498526482 = 1 ∧ iter 152 67486738337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7498526482 ↔ P 67486738337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7498526482 ≠ iter k 67486738337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3178: u = 7331 + 3178*8192 = 26041507, B = 14999908114, arrivals 172/191. -/
theorem cell12_arrivals :
    iter 172 14999908114 = 1 ∧ iter 191 134999173025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14999908114 ↔ P 134999173025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14999908114 ≠ iter k 134999173025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3178: u = 3235 + 3178*16384 = 52071587, B = 29993234194, arrivals 141/230. -/
theorem cell13_arrivals :
    iter 141 29993234194 = 1 ∧ iter 230 269939107745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29993234194 ↔ P 269939107745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29993234194 ≠ iter k 269939107745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3178: u = 11427 + 3178*32768 = 104148131, B = 59989323538, arrivals 147/174. -/
theorem cell14_arrivals :
    iter 147 59989323538 = 1 ∧ iter 174 539903911841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59989323538 ↔ P 539903911841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59989323538 ≠ iter k 539903911841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3178: u = 27811 + 3178*131072 = 416574627, B = 239946985234, arrivals 233/157. -/
theorem cell16_arrivals :
    iter 233 239946985234 = 1 ∧ iter 157 2159522867105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239946985234 ↔ P 2159522867105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 239946985234 = iter 232 2159522867105 := by
  decide +kernel
/-- Cell 17 at j = 3178: u = 224419 + 3178*262144 = 833318051, B = 479991197458, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 479991197458 = 1 ∧ iter 177 4319920777121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479991197458 ↔ P 4319920777121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 137, value 767. -/
theorem cell17_meet : iter 137 479991197458 = iter 137 4319920777121 := by
  decide +kernel
/-- Cell 18 at j = 3178: u = 93347 + 3178*524288 = 1666280611, B = 959777632018, arrivals 178/216. -/
theorem cell18_arrivals :
    iter 178 959777632018 = 1 ∧ iter 216 8637998688161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959777632018 ↔ P 8637998688161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 959777632018 = iter 215 8637998688161 := by
  decide +kernel
/-- Cell 28 at j = 3178: u = 409824419 + 3178*452984832 = 1439995620515, B = 829437477416722, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 829437477416722 = 1 ∧ iter 164 7464937296750497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 829437477416722 ↔ P 7464937296750497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 18515334800. -/
theorem cell28_meet : iter 63 829437477416722 = iter 63 7464937296750497 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3178: [1, 2, 3, 7, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7322770 ≠ iter k 65904929 ∧
    iter k 14648338 ≠ iter k 131835041 ∧
    iter k 29294866 ≠ iter k 263653793 ∧
    iter k 468635410 ≠ iter k 4217718689 ∧
    iter k 3749015314 ≠ iter k 33741137825 ∧
    iter k 7498526482 ≠ iter k 67486738337 ∧
    iter k 14999908114 ≠ iter k 134999173025 ∧
    iter k 29993234194 ≠ iter k 269939107745 ∧
    iter k 59989323538 ≠ iter k 539903911841 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3178
