set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1601.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1601, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1601 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1601.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1601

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










/-- Cell 0 at j = 1601: u = 0 + 1601*2 = 3202, B = 1844434, arrivals 132/170. -/
theorem cell0_arrivals :
    iter 132 1844434 = 1 ∧ iter 170 16599905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1844434 ↔ P 16599905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 169, value 2. -/
theorem cell0_meet : iter 169 1844434 = iter 169 16599905 := by
  decide +kernel
/-- Cell 1 at j = 1601: u = 1 + 1601*4 = 6405, B = 3689362, arrivals 133/133. -/
theorem cell1_arrivals :
    iter 133 3689362 = 1 ∧ iter 133 33204257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3689362 ↔ P 33204257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 52, value 695. -/
theorem cell1_meet : iter 52 3689362 = iter 52 33204257 := by
  decide +kernel
/-- Cell 2 at j = 1601: u = 7 + 1601*8 = 12815, B = 7381522, arrivals 58/180. -/
theorem cell2_arrivals :
    iter 58 7381522 = 1 ∧ iter 180 66433697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7381522 ↔ P 66433697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 179, value 2. -/
theorem cell2_meet : iter 179 7381522 = iter 179 66433697 := by
  decide +kernel
/-- Cell 3 at j = 1601: u = 11 + 1601*16 = 25627, B = 14761234, arrivals 89/143. -/
theorem cell3_arrivals :
    iter 89 14761234 = 1 ∧ iter 143 132851105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14761234 ↔ P 132851105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 14761234 = iter 142 132851105 := by
  decide +kernel
/-- Cell 4 at j = 1601: u = 19 + 1601*32 = 51251, B = 29520658, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 29520658 = 1 ∧ iter 136 265685921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29520658 ↔ P 265685921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 56, value 3125. -/
theorem cell4_meet : iter 56 29520658 = iter 56 265685921 := by
  decide +kernel
/-- Cell 5 at j = 1601: u = 3 + 1601*64 = 102467, B = 59021074, arrivals 175/99. -/
theorem cell5_arrivals :
    iter 175 59021074 = 1 ∧ iter 99 531189665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59021074 ↔ P 531189665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 174, value 2. -/
theorem cell5_meet : iter 174 59021074 = iter 174 531189665 := by
  decide +kernel
/-- Cell 6 at j = 1601: u = 99 + 1601*128 = 205027, B = 118095634, arrivals 157/176. -/
theorem cell6_arrivals :
    iter 157 118095634 = 1 ∧ iter 176 1062860705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118095634 ↔ P 1062860705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 118095634 ≠ iter k 1062860705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1601: u = 35 + 1601*256 = 409891, B = 236097298, arrivals 177/177. -/
theorem cell7_arrivals :
    iter 177 236097298 = 1 ∧ iter 177 2124875681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236097298 ↔ P 2124875681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 35454584. -/
theorem cell7_meet : iter 17 236097298 = iter 17 2124875681 := by
  decide +kernel
/-- Cell 8 at j = 1601: u = 419 + 1601*512 = 820131, B = 472395538, arrivals 197/197. -/
theorem cell8_arrivals :
    iter 197 472395538 = 1 ∧ iter 197 4251559841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472395538 ↔ P 4251559841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 89782607. -/
theorem cell8_meet : iter 23 472395538 = iter 23 4251559841 := by
  decide +kernel
/-- Cell 9 at j = 1601: u = 675 + 1601*1024 = 1640099, B = 944697106, arrivals 179/179. -/
theorem cell9_arrivals :
    iter 179 944697106 = 1 ∧ iter 179 8502273953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944697106 ↔ P 8502273953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 201990773. -/
theorem cell9_meet : iter 26 944697106 = iter 26 8502273953 := by
  decide +kernel
/-- Cell 10 at j = 1601: u = 163 + 1601*2048 = 3279011, B = 1888710418, arrivals 142/188. -/
theorem cell10_arrivals :
    iter 142 1888710418 = 1 ∧ iter 188 16998393761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1888710418 ↔ P 16998393761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 1888710418 = iter 187 16998393761 := by
  decide +kernel
/-- Cell 11 at j = 1601: u = 1187 + 1601*4096 = 6558883, B = 3777916690, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 3777916690 = 1 ∧ iter 189 34001250209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3777916690 ↔ P 34001250209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 179, value 11. -/
theorem cell11_meet : iter 179 3777916690 = iter 179 34001250209 := by
  decide +kernel
/-- Cell 12 at j = 1601: u = 7331 + 1601*8192 = 13122723, B = 7558688530, arrivals 68/209. -/
theorem cell12_arrivals :
    iter 68 7558688530 = 1 ∧ iter 209 68028196769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7558688530 ↔ P 68028196769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7558688530 ≠ iter k 68028196769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1601: u = 3235 + 1601*16384 = 26234019, B = 15110795026, arrivals 191/137. -/
theorem cell13_arrivals :
    iter 191 15110795026 = 1 ∧ iter 137 135997155233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15110795026 ↔ P 135997155233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 15110795026 = iter 190 135997155233 := by
  decide +kernel
/-- Cell 14 at j = 1601: u = 11427 + 1601*32768 = 52472995, B = 30224445202, arrivals 184/222. -/
theorem cell14_arrivals :
    iter 184 30224445202 = 1 ∧ iter 222 272020006817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30224445202 ↔ P 272020006817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 221, value 2. -/
theorem cell14_meet : iter 221 30224445202 = iter 221 272020006817 := by
  decide +kernel
/-- Cell 16 at j = 1601: u = 27811 + 1601*131072 = 209874083, B = 120887471890, arrivals 205/140. -/
theorem cell16_arrivals :
    iter 205 120887471890 = 1 ∧ iter 140 1087987247009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120887471890 ↔ P 1087987247009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 120887471890 ≠ iter k 1087987247009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1601: u = 224419 + 1601*262144 = 419916963, B = 241872170770, arrivals 103/168. -/
theorem cell17_arrivals :
    iter 103 241872170770 = 1 ∧ iter 168 2176849536929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241872170770 ↔ P 2176849536929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 241872170770 ≠ iter k 2176849536929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1601: u = 93347 + 1601*524288 = 839478435, B = 483539578642, arrivals 112/158. -/
theorem cell18_arrivals :
    iter 112 483539578642 = 1 ∧ iter 158 4351856207777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483539578642 ↔ P 4351856207777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 157, value 2. -/
theorem cell18_meet : iter 157 483539578642 = iter 157 4351856207777 := by
  decide +kernel
/-- Cell 28 at j = 1601: u = 409824419 + 1601*452984832 = 725638540451, B = 417967799299858, arrivals 331/331. -/
theorem cell28_arrivals :
    iter 331 417967799299858 = 1 ∧ iter 331 3761710193698721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417967799299858 ↔ P 3761710193698721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 5266034. -/
theorem cell28_meet : iter 115 417967799299858 = iter 115 3761710193698721 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1601: [6, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 118095634 ≠ iter k 1062860705 ∧
    iter k 7558688530 ≠ iter k 68028196769 ∧
    iter k 120887471890 ≠ iter k 1087987247009 ∧
    iter k 241872170770 ≠ iter k 2176849536929 :=
  ⟨cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1601
