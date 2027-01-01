set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2932.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2932, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2932 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2932.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2932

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










/-- Cell 0 at j = 2932: u = 0 + 2932*2 = 5864, B = 3377746, arrivals 63/163. -/
theorem cell0_arrivals :
    iter 63 3377746 = 1 ∧ iter 163 30399713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3377746 ↔ P 30399713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 162, value 2. -/
theorem cell0_meet : iter 162 3377746 = iter 162 30399713 := by
  decide +kernel
/-- Cell 1 at j = 2932: u = 1 + 2932*4 = 11729, B = 6755986, arrivals 64/64. -/
theorem cell1_arrivals :
    iter 64 6755986 = 1 ∧ iter 64 60803873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6755986 ↔ P 60803873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 51, value 848. -/
theorem cell1_meet : iter 51 6755986 = iter 51 60803873 := by
  decide +kernel
/-- Cell 2 at j = 2932: u = 7 + 2932*8 = 23463, B = 13514770, arrivals 108/127. -/
theorem cell2_arrivals :
    iter 108 13514770 = 1 ∧ iter 127 121632929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13514770 ↔ P 121632929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13514770 ≠ iter k 121632929 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2932: u = 11 + 2932*16 = 46923, B = 27027730, arrivals 158/166. -/
theorem cell3_arrivals :
    iter 158 27027730 = 1 ∧ iter 166 243249569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27027730 ↔ P 243249569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27027730 = iter 165 243249569 := by
  decide +kernel
/-- Cell 4 at j = 2932: u = 19 + 2932*32 = 93843, B = 54053650, arrivals 167/162. -/
theorem cell4_arrivals :
    iter 167 54053650 = 1 ∧ iter 162 486482849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54053650 ↔ P 486482849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54053650 ≠ iter k 486482849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2932: u = 3 + 2932*64 = 187651, B = 108087058, arrivals 187/111. -/
theorem cell5_arrivals :
    iter 187 108087058 = 1 ∧ iter 111 972783521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108087058 ↔ P 972783521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 186, value 2. -/
theorem cell5_meet : iter 186 108087058 = iter 186 972783521 := by
  decide +kernel
/-- Cell 6 at j = 2932: u = 99 + 2932*128 = 375395, B = 216227602, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 216227602 = 1 ∧ iter 169 1946048417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216227602 ↔ P 1946048417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 32582. -/
theorem cell6_meet : iter 65 216227602 = iter 65 1946048417 := by
  decide +kernel
/-- Cell 7 at j = 2932: u = 35 + 2932*256 = 750627, B = 432361234, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 432361234 = 1 ∧ iter 105 3891251105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432361234 ↔ P 3891251105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43284944. -/
theorem cell7_meet : iter 16 432361234 = iter 16 3891251105 := by
  decide +kernel
/-- Cell 8 at j = 2932: u = 419 + 2932*512 = 1501603, B = 864923410, arrivals 82/68. -/
theorem cell8_arrivals :
    iter 82 864923410 = 1 ∧ iter 68 7784310689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864923410 ↔ P 7784310689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 2. -/
theorem cell8_meet : iter 81 864923410 = iter 81 7784310689 := by
  decide +kernel
/-- Cell 9 at j = 2932: u = 675 + 2932*1024 = 3003043, B = 1729752850, arrivals 115/115. -/
theorem cell9_arrivals :
    iter 115 1729752850 = 1 ∧ iter 115 15567775649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1729752850 ↔ P 15567775649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 2742707. -/
theorem cell9_meet : iter 41 1729752850 = iter 41 15567775649 := by
  decide +kernel
/-- Cell 10 at j = 2932: u = 163 + 2932*2048 = 6004899, B = 3458821906, arrivals 200/200. -/
theorem cell10_arrivals :
    iter 200 3458821906 = 1 ∧ iter 200 31129397153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3458821906 ↔ P 31129397153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 173. -/
theorem cell10_meet : iter 178 3458821906 = iter 178 31129397153 := by
  decide +kernel
/-- Cell 11 at j = 2932: u = 1187 + 2932*4096 = 12010659, B = 6918139666, arrivals 174/174. -/
theorem cell11_arrivals :
    iter 174 6918139666 = 1 ∧ iter 174 62263256993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6918139666 ↔ P 62263256993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 73047143. -/
theorem cell11_meet : iter 24 6918139666 = iter 24 62263256993 := by
  decide +kernel
/-- Cell 12 at j = 2932: u = 7331 + 2932*8192 = 24026275, B = 13839134482, arrivals 175/240. -/
theorem cell12_arrivals :
    iter 175 13839134482 = 1 ∧ iter 240 124552210337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13839134482 ↔ P 124552210337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13839134482 ≠ iter k 124552210337 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2932: u = 3235 + 2932*16384 = 48041123, B = 27671686930, arrivals 203/176. -/
theorem cell13_arrivals :
    iter 203 27671686930 = 1 ∧ iter 176 249045182369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27671686930 ↔ P 249045182369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27671686930 ≠ iter k 249045182369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2932: u = 11427 + 2932*32768 = 96087203, B = 55346229010, arrivals 272/261. -/
theorem cell14_arrivals :
    iter 272 55346229010 = 1 ∧ iter 261 498116061089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55346229010 ↔ P 498116061089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 55346229010 ≠ iter k 498116061089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2932: u = 27811 + 2932*131072 = 384330915, B = 221374607122, arrivals 125/206. -/
theorem cell16_arrivals :
    iter 125 221374607122 = 1 ∧ iter 206 1992371464097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221374607122 ↔ P 1992371464097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221374607122 ≠ iter k 1992371464097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2932: u = 224419 + 2932*262144 = 768830627, B = 442846441234, arrivals 218/172. -/
theorem cell17_arrivals :
    iter 218 442846441234 = 1 ∧ iter 172 3985617971105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442846441234 ↔ P 3985617971105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 442846441234 = iter 217 3985617971105 := by
  decide +kernel
/-- Cell 18 at j = 2932: u = 93347 + 2932*524288 = 1537305763, B = 885488119570, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 885488119570 = 1 ∧ iter 181 7969393076129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885488119570 ↔ P 7969393076129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 39000980. -/
theorem cell18_meet : iter 43 885488119570 = iter 43 7969393076129 := by
  decide +kernel
/-- Cell 28 at j = 2932: u = 409824419 + 2932*452984832 = 1328561351843, B = 765251338661650, arrivals 205/278. -/
theorem cell28_arrivals :
    iter 205 765251338661650 = 1 ∧ iter 278 6887262047954849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765251338661650 ↔ P 6887262047954849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 765251338661650 ≠ iter k 6887262047954849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2932: [2, 4, 12, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13514770 ≠ iter k 121632929 ∧
    iter k 54053650 ≠ iter k 486482849 ∧
    iter k 13839134482 ≠ iter k 124552210337 ∧
    iter k 27671686930 ≠ iter k 249045182369 ∧
    iter k 55346229010 ≠ iter k 498116061089 ∧
    iter k 221374607122 ≠ iter k 1992371464097 ∧
    iter k 765251338661650 ≠ iter k 6887262047954849 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2932
