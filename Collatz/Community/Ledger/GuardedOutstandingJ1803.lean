set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1803.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1803, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1803 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1803.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1803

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










/-- Cell 0 at j = 1803: u = 0 + 1803*2 = 3606, B = 2077138, arrivals 102/148. -/
theorem cell0_arrivals :
    iter 102 2077138 = 1 ∧ iter 148 18694241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2077138 ↔ P 18694241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2077138 = iter 147 18694241 := by
  decide +kernel
/-- Cell 1 at j = 1803: u = 1 + 1803*4 = 7213, B = 4154770, arrivals 130/195. -/
theorem cell1_arrivals :
    iter 130 4154770 = 1 ∧ iter 195 37392929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4154770 ↔ P 37392929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4154770 ≠ iter k 37392929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1803: u = 7 + 1803*8 = 14431, B = 8312338, arrivals 158/196. -/
theorem cell2_arrivals :
    iter 158 8312338 = 1 ∧ iter 196 74811041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8312338 ↔ P 74811041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 195, value 2. -/
theorem cell2_meet : iter 195 8312338 = iter 195 74811041 := by
  decide +kernel
/-- Cell 3 at j = 1803: u = 11 + 1803*16 = 28859, B = 16622866, arrivals 151/216. -/
theorem cell3_arrivals :
    iter 151 16622866 = 1 ∧ iter 216 149605793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16622866 ↔ P 149605793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16622866 ≠ iter k 149605793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1803: u = 19 + 1803*32 = 57715, B = 33243922, arrivals 133/179. -/
theorem cell4_arrivals :
    iter 133 33243922 = 1 ∧ iter 179 299195297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33243922 ↔ P 299195297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 33243922 = iter 178 299195297 := by
  decide +kernel
/-- Cell 5 at j = 1803: u = 3 + 1803*64 = 115395, B = 66467602, arrivals 153/153. -/
theorem cell5_arrivals :
    iter 153 66467602 = 1 ∧ iter 153 598208417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66467602 ↔ P 598208417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 182. -/
theorem cell5_meet : iter 93 66467602 = iter 93 598208417 := by
  decide +kernel
/-- Cell 6 at j = 1803: u = 99 + 1803*128 = 230883, B = 132988690, arrivals 162/143. -/
theorem cell6_arrivals :
    iter 162 132988690 = 1 ∧ iter 143 1196898209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132988690 ↔ P 1196898209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 132988690 ≠ iter k 1196898209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1803: u = 35 + 1803*256 = 461603, B = 265883410, arrivals 112/155. -/
theorem cell7_arrivals :
    iter 112 265883410 = 1 ∧ iter 155 2392950689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265883410 ↔ P 2392950689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 265883410 ≠ iter k 2392950689 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1803: u = 419 + 1803*512 = 923555, B = 531967762, arrivals 129/113. -/
theorem cell8_arrivals :
    iter 129 531967762 = 1 ∧ iter 113 4787709857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531967762 ↔ P 4787709857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 128, value 2. -/
theorem cell8_meet : iter 128 531967762 = iter 128 4787709857 := by
  decide +kernel
/-- Cell 9 at j = 1803: u = 675 + 1803*1024 = 1846947, B = 1063841554, arrivals 138/157. -/
theorem cell9_arrivals :
    iter 138 1063841554 = 1 ∧ iter 157 9574573985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063841554 ↔ P 9574573985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1063841554 ≠ iter k 9574573985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1803: u = 163 + 1803*2048 = 3692707, B = 2126999314, arrivals 288/131. -/
theorem cell10_arrivals :
    iter 288 2126999314 = 1 ∧ iter 131 19142993825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126999314 ↔ P 19142993825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2126999314 ≠ iter k 19142993825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1803: u = 1187 + 1803*4096 = 7386275, B = 4254494482, arrivals 232/205. -/
theorem cell11_arrivals :
    iter 232 4254494482 = 1 ∧ iter 205 38290450337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4254494482 ↔ P 38290450337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4254494482 ≠ iter k 38290450337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1803: u = 7331 + 1803*8192 = 14777507, B = 8511844114, arrivals 206/187. -/
theorem cell12_arrivals :
    iter 206 8511844114 = 1 ∧ iter 187 76606597025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8511844114 ↔ P 76606597025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8511844114 ≠ iter k 76606597025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1803: u = 3235 + 1803*16384 = 29543587, B = 17017106194, arrivals 161/169. -/
theorem cell13_arrivals :
    iter 161 17017106194 = 1 ∧ iter 169 153153955745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17017106194 ↔ P 153153955745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 17017106194 = iter 168 153153955745 := by
  decide +kernel
/-- Cell 14 at j = 1803: u = 11427 + 1803*32768 = 59092131, B = 34037067538, arrivals 135/181. -/
theorem cell14_arrivals :
    iter 135 34037067538 = 1 ∧ iter 181 306333607841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34037067538 ↔ P 306333607841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 34037067538 = iter 180 306333607841 := by
  decide +kernel
/-- Cell 16 at j = 1803: u = 27811 + 1803*131072 = 236350627, B = 136137961234, arrivals 210/210. -/
theorem cell16_arrivals :
    iter 210 136137961234 = 1 ∧ iter 210 1225241651105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136137961234 ↔ P 1225241651105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 42788. -/
theorem cell16_meet : iter 85 136137961234 = iter 85 1225241651105 := by
  decide +kernel
/-- Cell 17 at j = 1803: u = 224419 + 1803*262144 = 472870051, B = 272373149458, arrivals 157/222. -/
theorem cell17_arrivals :
    iter 157 272373149458 = 1 ∧ iter 222 2451358345121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272373149458 ↔ P 2451358345121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 272373149458 ≠ iter k 2451358345121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1803: u = 93347 + 1803*524288 = 945384611, B = 544541536018, arrivals 174/166. -/
theorem cell18_arrivals :
    iter 174 544541536018 = 1 ∧ iter 166 4900873824161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544541536018 ↔ P 4900873824161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 544541536018 = iter 173 4900873824161 := by
  decide +kernel
/-- Cell 28 at j = 1803: u = 409824419 + 1803*452984832 = 817141476515, B = 470673490472722, arrivals 228/212. -/
theorem cell28_arrivals :
    iter 228 470673490472722 = 1 ∧ iter 212 4236061414254497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470673490472722 ↔ P 4236061414254497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 227, value 2. -/
theorem cell28_meet : iter 227 470673490472722 = iter 227 4236061414254497 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1803: [1, 3, 6, 7, 9, 10, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4154770 ≠ iter k 37392929 ∧
    iter k 16622866 ≠ iter k 149605793 ∧
    iter k 132988690 ≠ iter k 1196898209 ∧
    iter k 265883410 ≠ iter k 2392950689 ∧
    iter k 1063841554 ≠ iter k 9574573985 ∧
    iter k 2126999314 ≠ iter k 19142993825 ∧
    iter k 4254494482 ≠ iter k 38290450337 ∧
    iter k 8511844114 ≠ iter k 76606597025 ∧
    iter k 272373149458 ≠ iter k 2451358345121 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1803
