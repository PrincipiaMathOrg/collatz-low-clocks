set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1642.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1642, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1642 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1642.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1642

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










/-- Cell 0 at j = 1642: u = 0 + 1642*2 = 3284, B = 1891666, arrivals 178/159. -/
theorem cell0_arrivals :
    iter 178 1891666 = 1 ∧ iter 159 17024993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1891666 ↔ P 17024993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1891666 ≠ iter k 17024993 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1642: u = 1 + 1642*4 = 6569, B = 3783826, arrivals 133/198. -/
theorem cell1_arrivals :
    iter 133 3783826 = 1 ∧ iter 198 34054433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3783826 ↔ P 34054433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3783826 ≠ iter k 34054433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1642: u = 7 + 1642*8 = 13143, B = 7570450, arrivals 96/172. -/
theorem cell2_arrivals :
    iter 96 7570450 = 1 ∧ iter 172 68134049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7570450 ↔ P 68134049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 7570450 = iter 171 68134049 := by
  decide +kernel
/-- Cell 3 at j = 1642: u = 11 + 1642*16 = 26283, B = 15139090, arrivals 105/135. -/
theorem cell3_arrivals :
    iter 105 15139090 = 1 ∧ iter 135 136251809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15139090 ↔ P 136251809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 15139090 = iter 134 136251809 := by
  decide +kernel
/-- Cell 4 at j = 1642: u = 19 + 1642*32 = 52563, B = 30276370, arrivals 136/182. -/
theorem cell4_arrivals :
    iter 136 30276370 = 1 ∧ iter 182 272487329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30276370 ↔ P 272487329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 30276370 = iter 181 272487329 := by
  decide +kernel
/-- Cell 5 at j = 1642: u = 3 + 1642*64 = 105091, B = 60532498, arrivals 91/107. -/
theorem cell5_arrivals :
    iter 91 60532498 = 1 ∧ iter 107 544792481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60532498 ↔ P 544792481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 2. -/
theorem cell5_meet : iter 106 60532498 = iter 106 544792481 := by
  decide +kernel
/-- Cell 6 at j = 1642: u = 99 + 1642*128 = 210275, B = 121118482, arrivals 184/184. -/
theorem cell6_arrivals :
    iter 184 121118482 = 1 ∧ iter 184 1090066337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121118482 ↔ P 1090066337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 93334457. -/
theorem cell6_meet : iter 40 121118482 = iter 40 1090066337 := by
  decide +kernel
/-- Cell 7 at j = 1642: u = 35 + 1642*256 = 420387, B = 242142994, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 242142994 = 1 ∧ iter 166 2179286945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242142994 ↔ P 2179286945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 70, value 3422. -/
theorem cell7_meet : iter 70 242142994 = iter 70 2179286945 := by
  decide +kernel
/-- Cell 8 at j = 1642: u = 419 + 1642*512 = 841123, B = 484486930, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 484486930 = 1 ∧ iter 186 4360382369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 484486930 ↔ P 4360382369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 122774231. -/
theorem cell8_meet : iter 21 484486930 = iter 21 4360382369 := by
  decide +kernel
/-- Cell 9 at j = 1642: u = 675 + 1642*1024 = 1682083, B = 968879890, arrivals 103/163. -/
theorem cell9_arrivals :
    iter 103 968879890 = 1 ∧ iter 163 8719919009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968879890 ↔ P 8719919009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 968879890 = iter 162 8719919009 := by
  decide +kernel
/-- Cell 10 at j = 1642: u = 163 + 1642*2048 = 3362979, B = 1937075986, arrivals 112/215. -/
theorem cell10_arrivals :
    iter 112 1937075986 = 1 ∧ iter 215 17433683873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937075986 ↔ P 17433683873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1937075986 ≠ iter k 17433683873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1642: u = 1187 + 1642*4096 = 6726819, B = 3874647826, arrivals 189/208. -/
theorem cell11_arrivals :
    iter 189 3874647826 = 1 ∧ iter 208 34871830433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3874647826 ↔ P 34871830433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3874647826 ≠ iter k 34871830433 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1642: u = 7331 + 1642*8192 = 13458595, B = 7752150802, arrivals 209/209. -/
theorem cell12_arrivals :
    iter 209 7752150802 = 1 ∧ iter 209 69769357217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7752150802 ↔ P 69769357217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 182. -/
theorem cell12_meet : iter 149 7752150802 = iter 149 69769357217 := by
  decide +kernel
/-- Cell 13 at j = 1642: u = 3235 + 1642*16384 = 26905763, B = 15497719570, arrivals 118/145. -/
theorem cell13_arrivals :
    iter 118 15497719570 = 1 ∧ iter 145 139479476129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15497719570 ↔ P 139479476129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15497719570 ≠ iter k 139479476129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1642: u = 11427 + 1642*32768 = 53816483, B = 30998294290, arrivals 211/211. -/
theorem cell14_arrivals :
    iter 211 30998294290 = 1 ∧ iter 211 278984648609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30998294290 ↔ P 278984648609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 46655129. -/
theorem cell14_meet : iter 49 30998294290 = iter 49 278984648609 := by
  decide +kernel
/-- Cell 16 at j = 1642: u = 27811 + 1642*131072 = 215248035, B = 123982868242, arrivals 213/118. -/
theorem cell16_arrivals :
    iter 213 123982868242 = 1 ∧ iter 118 1115845814177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123982868242 ↔ P 1115845814177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 123982868242 ≠ iter k 1115845814177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1642: u = 224419 + 1642*262144 = 430664867, B = 248062963474, arrivals 122/119. -/
theorem cell17_arrivals :
    iter 122 248062963474 = 1 ∧ iter 119 2232566671265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248062963474 ↔ P 2232566671265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 248062963474 ≠ iter k 2232566671265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1642: u = 93347 + 1642*524288 = 860974243, B = 495921164050, arrivals 253/196. -/
theorem cell18_arrivals :
    iter 253 495921164050 = 1 ∧ iter 196 4463290476449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495921164050 ↔ P 4463290476449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 495921164050 ≠ iter k 4463290476449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1642: u = 409824419 + 1642*452984832 = 744210918563, B = 428665489092370, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 428665489092370 = 1 ∧ iter 177 3857989401831329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428665489092370 ↔ P 3857989401831329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 1498535. -/
theorem cell28_meet : iter 101 428665489092370 = iter 101 3857989401831329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1642: [0, 1, 10, 11, 13, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1891666 ≠ iter k 17024993 ∧
    iter k 3783826 ≠ iter k 34054433 ∧
    iter k 1937075986 ≠ iter k 17433683873 ∧
    iter k 3874647826 ≠ iter k 34871830433 ∧
    iter k 15497719570 ≠ iter k 139479476129 ∧
    iter k 123982868242 ≠ iter k 1115845814177 ∧
    iter k 248062963474 ≠ iter k 2232566671265 ∧
    iter k 495921164050 ≠ iter k 4463290476449 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1642
