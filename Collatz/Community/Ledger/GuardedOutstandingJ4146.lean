set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4146.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4146, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4146 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4146.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4146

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










/-- Cell 0 at j = 4146: u = 0 + 4146*2 = 8292, B = 4776274, arrivals 146/135. -/
theorem cell0_arrivals :
    iter 146 4776274 = 1 ∧ iter 135 42986465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4776274 ↔ P 42986465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4776274 ≠ iter k 42986465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4146: u = 1 + 4146*4 = 16585, B = 9553042, arrivals 98/128. -/
theorem cell1_arrivals :
    iter 98 9553042 = 1 ∧ iter 128 85977377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9553042 ↔ P 85977377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9553042 = iter 127 85977377 := by
  decide +kernel
/-- Cell 2 at j = 4146: u = 7 + 4146*8 = 33175, B = 19108882, arrivals 72/99. -/
theorem cell2_arrivals :
    iter 72 19108882 = 1 ∧ iter 99 171979937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19108882 ↔ P 171979937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19108882 ≠ iter k 171979937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4146: u = 11 + 4146*16 = 66347, B = 38215954, arrivals 149/100. -/
theorem cell3_arrivals :
    iter 149 38215954 = 1 ∧ iter 100 343943585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38215954 ↔ P 343943585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38215954 ≠ iter k 343943585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4146: u = 19 + 4146*32 = 132691, B = 76430098, arrivals 77/139. -/
theorem cell4_arrivals :
    iter 77 76430098 = 1 ∧ iter 139 687870881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76430098 ↔ P 687870881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 76430098 = iter 138 687870881 := by
  decide +kernel
/-- Cell 5 at j = 4146: u = 3 + 4146*64 = 265347, B = 152839954, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 152839954 = 1 ∧ iter 151 1375559585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152839954 ↔ P 1375559585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 77726. -/
theorem cell5_meet : iter 68 152839954 = iter 68 1375559585 := by
  decide +kernel
/-- Cell 6 at j = 4146: u = 99 + 4146*128 = 530787, B = 305733394, arrivals 171/171. -/
theorem cell6_arrivals :
    iter 171 305733394 = 1 ∧ iter 171 2751600545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305733394 ↔ P 2751600545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 105, value 11834. -/
theorem cell6_meet : iter 105 305733394 = iter 105 2751600545 := by
  decide +kernel
/-- Cell 7 at j = 4146: u = 35 + 4146*256 = 1061411, B = 611372818, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 611372818 = 1 ∧ iter 142 5502355361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611372818 ↔ P 5502355361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 115, value 209. -/
theorem cell7_meet : iter 115 611372818 = iter 115 5502355361 := by
  decide +kernel
/-- Cell 8 at j = 4146: u = 419 + 4146*512 = 2123171, B = 1222946578, arrivals 219/219. -/
theorem cell8_arrivals :
    iter 219 1222946578 = 1 ∧ iter 219 11006519201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222946578 ↔ P 11006519201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 206605262. -/
theorem cell8_meet : iter 20 1222946578 = iter 20 11006519201 := by
  decide +kernel
/-- Cell 9 at j = 4146: u = 675 + 4146*1024 = 4246179, B = 2445799186, arrivals 174/201. -/
theorem cell9_arrivals :
    iter 174 2445799186 = 1 ∧ iter 201 22012192673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2445799186 ↔ P 22012192673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2445799186 ≠ iter k 22012192673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4146: u = 163 + 4146*2048 = 8491171, B = 4890914578, arrivals 118/164. -/
theorem cell10_arrivals :
    iter 118 4890914578 = 1 ∧ iter 164 44018231201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4890914578 ↔ P 44018231201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 4890914578 = iter 163 44018231201 := by
  decide +kernel
/-- Cell 11 at j = 4146: u = 1187 + 4146*4096 = 16983203, B = 9782325010, arrivals 138/146. -/
theorem cell11_arrivals :
    iter 138 9782325010 = 1 ∧ iter 146 88040925089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9782325010 ↔ P 88040925089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 9782325010 = iter 145 88040925089 := by
  decide +kernel
/-- Cell 12 at j = 4146: u = 7331 + 4146*8192 = 33971363, B = 19567505170, arrivals 177/112. -/
theorem cell12_arrivals :
    iter 177 19567505170 = 1 ∧ iter 112 176107546529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19567505170 ↔ P 176107546529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19567505170 ≠ iter k 176107546529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4146: u = 3235 + 4146*16384 = 67931299, B = 39128428306, arrivals 86/86. -/
theorem cell13_arrivals :
    iter 86 39128428306 = 1 ∧ iter 86 352155854753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39128428306 ↔ P 352155854753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 496338158. -/
theorem cell13_meet : iter 38 39128428306 = iter 38 352155854753 := by
  decide +kernel
/-- Cell 14 at j = 4146: u = 11427 + 4146*32768 = 135867555, B = 78259711762, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 78259711762 = 1 ∧ iter 187 704337405857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78259711762 ↔ P 704337405857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 24511421. -/
theorem cell14_meet : iter 37 78259711762 = iter 37 704337405857 := by
  decide +kernel
/-- Cell 16 at j = 4146: u = 27811 + 4146*131072 = 543452323, B = 313028538130, arrivals 113/254. -/
theorem cell16_arrivals :
    iter 113 313028538130 = 1 ∧ iter 254 2817256843169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313028538130 ↔ P 2817256843169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 313028538130 ≠ iter k 2817256843169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4146: u = 224419 + 4146*262144 = 1087073443, B = 626154303250, arrivals 117/250. -/
theorem cell17_arrivals :
    iter 117 626154303250 = 1 ∧ iter 250 5635388729249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626154303250 ↔ P 5635388729249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 626154303250 ≠ iter k 5635388729249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4146: u = 93347 + 4146*524288 = 2173791395, B = 1252103843602, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 1252103843602 = 1 ∧ iter 153 11268934592417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252103843602 ↔ P 11268934592417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 209. -/
theorem cell18_meet : iter 126 1252103843602 = iter 126 11268934592417 := by
  decide +kernel
/-- Cell 28 at j = 4146: u = 409824419 + 4146*452984832 = 1878484937891, B = 1082007324225298, arrivals 242/261. -/
theorem cell28_arrivals :
    iter 242 1082007324225298 = 1 ∧ iter 261 9738065918027681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082007324225298 ↔ P 9738065918027681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1082007324225298 ≠ iter k 9738065918027681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 4146: [0, 2, 3, 9, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4776274 ≠ iter k 42986465 ∧
    iter k 19108882 ≠ iter k 171979937 ∧
    iter k 38215954 ≠ iter k 343943585 ∧
    iter k 2445799186 ≠ iter k 22012192673 ∧
    iter k 19567505170 ≠ iter k 176107546529 ∧
    iter k 313028538130 ≠ iter k 2817256843169 ∧
    iter k 626154303250 ≠ iter k 5635388729249 ∧
    iter k 1082007324225298 ≠ iter k 9738065918027681 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4146
