set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 32768.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 32768, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 32768 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 32768.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ32768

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










/-- Cell 0 at j = 32768: u = 0 + 32768*2 = 65536, B = 37748818, arrivals 119/157. -/
theorem cell0_arrivals :
    iter 119 37748818 = 1 ∧ iter 157 339739361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37748818 ↔ P 339739361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 37748818 = iter 156 339739361 := by
  decide +kernel
/-- Cell 1 at j = 32768: u = 1 + 32768*4 = 131073, B = 75498130, arrivals 93/196. -/
theorem cell1_arrivals :
    iter 93 75498130 = 1 ∧ iter 196 679483169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75498130 ↔ P 679483169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 75498130 ≠ iter k 679483169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 32768: u = 7 + 32768*8 = 262151, B = 150999058, arrivals 151/178. -/
theorem cell2_arrivals :
    iter 151 150999058 = 1 ∧ iter 178 1358991521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150999058 ↔ P 1358991521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 150999058 ≠ iter k 1358991521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 32768: u = 11 + 32768*16 = 524299, B = 301996306, arrivals 125/190. -/
theorem cell3_arrivals :
    iter 125 301996306 = 1 ∧ iter 190 2717966753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301996306 ↔ P 2717966753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 301996306 ≠ iter k 2717966753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 32768: u = 19 + 32768*32 = 1048595, B = 603990802, arrivals 153/175. -/
theorem cell4_arrivals :
    iter 153 603990802 = 1 ∧ iter 175 5435917217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603990802 ↔ P 5435917217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 174, value 2. -/
theorem cell4_meet : iter 174 603990802 = iter 174 5435917217 := by
  decide +kernel
/-- Cell 5 at j = 32768: u = 3 + 32768*64 = 2097155, B = 1207961362, arrivals 200/116. -/
theorem cell5_arrivals :
    iter 200 1207961362 = 1 ∧ iter 116 10871652257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207961362 ↔ P 10871652257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 1207961362 = iter 199 10871652257 := by
  decide +kernel
/-- Cell 6 at j = 32768: u = 99 + 32768*128 = 4194403, B = 2415976210, arrivals 182/128. -/
theorem cell6_arrivals :
    iter 182 2415976210 = 1 ∧ iter 128 21743785889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2415976210 ↔ P 21743785889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 2415976210 = iter 181 21743785889 := by
  decide +kernel
/-- Cell 7 at j = 32768: u = 35 + 32768*256 = 8388643, B = 4831858450, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 4831858450 = 1 ∧ iter 126 43486726049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4831858450 ↔ P 43486726049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 483731435. -/
theorem cell7_meet : iter 16 4831858450 = iter 16 43486726049 := by
  decide +kernel
/-- Cell 8 at j = 32768: u = 419 + 32768*512 = 16777635, B = 9663917842, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 9663917842 = 1 ∧ iter 184 86975260577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9663917842 ↔ P 86975260577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 725612240. -/
theorem cell8_meet : iter 18 9663917842 = iter 18 86975260577 := by
  decide +kernel
/-- Cell 9 at j = 32768: u = 675 + 32768*1024 = 33555107, B = 19327741714, arrivals 120/158. -/
theorem cell9_arrivals :
    iter 120 19327741714 = 1 ∧ iter 158 173949675425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19327741714 ↔ P 173949675425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 19327741714 = iter 157 173949675425 := by
  decide +kernel
/-- Cell 10 at j = 32768: u = 163 + 32768*2048 = 67109027, B = 38654799634, arrivals 186/159. -/
theorem cell10_arrivals :
    iter 186 38654799634 = 1 ∧ iter 159 347893196705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38654799634 ↔ P 347893196705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 38654799634 ≠ iter k 347893196705 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 32768: u = 1187 + 32768*4096 = 134218915, B = 77310095122, arrivals 133/133. -/
theorem cell11_arrivals :
    iter 133 77310095122 = 1 ∧ iter 133 695790856097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77310095122 ↔ P 695790856097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 58, value 497023148. -/
theorem cell11_meet : iter 58 77310095122 = iter 58 695790856097 := by
  decide +kernel
/-- Cell 12 at j = 32768: u = 7331 + 32768*8192 = 268442787, B = 154623045394, arrivals 123/188. -/
theorem cell12_arrivals :
    iter 123 154623045394 = 1 ∧ iter 188 1391607408545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154623045394 ↔ P 1391607408545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 154623045394 ≠ iter k 1391607408545 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 32768: u = 3235 + 32768*16384 = 536874147, B = 309239508754, arrivals 292/170. -/
theorem cell13_arrivals :
    iter 292 309239508754 = 1 ∧ iter 170 2783155578785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309239508754 ↔ P 2783155578785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 291, value 2. -/
theorem cell13_meet : iter 291 309239508754 = iter 291 2783155578785 := by
  decide +kernel
/-- Cell 14 at j = 32768: u = 11427 + 32768*32768 = 1073753251, B = 618481872658, arrivals 133/220. -/
theorem cell14_arrivals :
    iter 133 618481872658 = 1 ∧ iter 220 5566336853921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618481872658 ↔ P 5566336853921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 618481872658 ≠ iter k 5566336853921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 32768: u = 27811 + 32768*131072 = 4294995107, B = 2473917181714, arrivals 165/192. -/
theorem cell16_arrivals :
    iter 165 2473917181714 = 1 ∧ iter 192 22265254635425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2473917181714 ↔ P 22265254635425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 2473917181714 ≠ iter k 22265254635425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 32768: u = 224419 + 32768*262144 = 8590159011, B = 4947931590418, arrivals 193/166. -/
theorem cell17_arrivals :
    iter 193 4947931590418 = 1 ∧ iter 166 44531384313761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4947931590418 ↔ P 44531384313761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 4947931590418 ≠ iter k 44531384313761 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 32768: u = 93347 + 32768*524288 = 17179962531, B = 9895658417938, arrivals 167/140. -/
theorem cell18_arrivals :
    iter 167 9895658417938 = 1 ∧ iter 140 89060925761441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9895658417938 ↔ P 89060925761441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 9895658417938 ≠ iter k 89060925761441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 32768: u = 409824419 + 32768*452984832 = 14843816799395, B = 8550038476451602, arrivals 199/264. -/
theorem cell28_arrivals :
    iter 199 8550038476451602 = 1 ∧ iter 264 76950346288064417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8550038476451602 ↔ P 76950346288064417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 8550038476451602 ≠ iter k 76950346288064417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 32768: [1, 2, 3, 10, 12, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 75498130 ≠ iter k 679483169 ∧
    iter k 150999058 ≠ iter k 1358991521 ∧
    iter k 301996306 ≠ iter k 2717966753 ∧
    iter k 38654799634 ≠ iter k 347893196705 ∧
    iter k 154623045394 ≠ iter k 1391607408545 ∧
    iter k 618481872658 ≠ iter k 5566336853921 ∧
    iter k 2473917181714 ≠ iter k 22265254635425 ∧
    iter k 4947931590418 ≠ iter k 44531384313761 ∧
    iter k 9895658417938 ≠ iter k 89060925761441 ∧
    iter k 8550038476451602 ≠ iter k 76950346288064417 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ32768
