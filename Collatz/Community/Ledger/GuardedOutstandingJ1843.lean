set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1843.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1843, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1843 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1843.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1843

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










/-- Cell 0 at j = 1843: u = 0 + 1843*2 = 3686, B = 2123218, arrivals 75/75. -/
theorem cell0_arrivals :
    iter 75 2123218 = 1 ∧ iter 75 19108961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2123218 ↔ P 19108961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 55, value 12134. -/
theorem cell0_meet : iter 55 2123218 = iter 55 19108961 := by
  decide +kernel
/-- Cell 1 at j = 1843: u = 1 + 1843*4 = 7373, B = 4246930, arrivals 73/176. -/
theorem cell1_arrivals :
    iter 73 4246930 = 1 ∧ iter 176 38222369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4246930 ↔ P 38222369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4246930 ≠ iter k 38222369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1843: u = 7 + 1843*8 = 14751, B = 8496658, arrivals 215/139. -/
theorem cell2_arrivals :
    iter 215 8496658 = 1 ∧ iter 139 76469921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8496658 ↔ P 76469921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 214, value 2. -/
theorem cell2_meet : iter 214 8496658 = iter 214 76469921 := by
  decide +kernel
/-- Cell 3 at j = 1843: u = 11 + 1843*16 = 29499, B = 16991506, arrivals 159/159. -/
theorem cell3_arrivals :
    iter 159 16991506 = 1 ∧ iter 159 152923553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16991506 ↔ P 152923553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 1293209. -/
theorem cell3_meet : iter 37 16991506 = iter 37 152923553 := by
  decide +kernel
/-- Cell 4 at j = 1843: u = 19 + 1843*32 = 58995, B = 33981202, arrivals 103/263. -/
theorem cell4_arrivals :
    iter 103 33981202 = 1 ∧ iter 263 305830817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33981202 ↔ P 305830817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 262, value 2. -/
theorem cell4_meet : iter 262 33981202 = iter 262 305830817 := by
  decide +kernel
/-- Cell 5 at j = 1843: u = 3 + 1843*64 = 117955, B = 67942162, arrivals 80/226. -/
theorem cell5_arrivals :
    iter 80 67942162 = 1 ∧ iter 226 611479457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67942162 ↔ P 611479457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 225, value 2. -/
theorem cell5_meet : iter 225 67942162 = iter 225 611479457 := by
  decide +kernel
/-- Cell 6 at j = 1843: u = 99 + 1843*128 = 236003, B = 135937810, arrivals 105/78. -/
theorem cell6_arrivals :
    iter 105 135937810 = 1 ∧ iter 78 1223440289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135937810 ↔ P 1223440289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 135937810 ≠ iter k 1223440289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1843: u = 35 + 1843*256 = 471843, B = 271781650, arrivals 182/182. -/
theorem cell7_arrivals :
    iter 182 271781650 = 1 ∧ iter 182 2446034849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271781650 ↔ P 2446034849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 91829882. -/
theorem cell7_meet : iter 19 271781650 = iter 19 2446034849 := by
  decide +kernel
/-- Cell 8 at j = 1843: u = 419 + 1843*512 = 944035, B = 543764242, arrivals 80/107. -/
theorem cell8_arrivals :
    iter 80 543764242 = 1 ∧ iter 107 4893878177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543764242 ↔ P 4893878177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 543764242 ≠ iter k 4893878177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1843: u = 675 + 1843*1024 = 1887907, B = 1087434514, arrivals 81/222. -/
theorem cell9_arrivals :
    iter 81 1087434514 = 1 ∧ iter 222 9786910625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1087434514 ↔ P 9786910625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1087434514 ≠ iter k 9786910625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1843: u = 163 + 1843*2048 = 3774627, B = 2174185234, arrivals 204/109. -/
theorem cell10_arrivals :
    iter 204 2174185234 = 1 ∧ iter 109 19567667105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2174185234 ↔ P 19567667105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2174185234 ≠ iter k 19567667105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1843: u = 1187 + 1843*4096 = 7550115, B = 4348866322, arrivals 148/186. -/
theorem cell11_arrivals :
    iter 148 4348866322 = 1 ∧ iter 186 39139796897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4348866322 ↔ P 39139796897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4348866322 = iter 185 39139796897 := by
  decide +kernel
/-- Cell 12 at j = 1843: u = 7331 + 1843*8192 = 15105187, B = 8700587794, arrivals 225/233. -/
theorem cell12_arrivals :
    iter 225 8700587794 = 1 ∧ iter 233 78305290145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8700587794 ↔ P 78305290145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 8700587794 = iter 232 78305290145 := by
  decide +kernel
/-- Cell 13 at j = 1843: u = 3235 + 1843*16384 = 30198947, B = 17394593554, arrivals 112/253. -/
theorem cell13_arrivals :
    iter 112 17394593554 = 1 ∧ iter 253 156551341985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17394593554 ↔ P 156551341985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17394593554 ≠ iter k 156551341985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1843: u = 11427 + 1843*32768 = 60402851, B = 34792042258, arrivals 254/227. -/
theorem cell14_arrivals :
    iter 254 34792042258 = 1 ∧ iter 227 313128380321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34792042258 ↔ P 313128380321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34792042258 ≠ iter k 313128380321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1843: u = 27811 + 1843*131072 = 241593507, B = 139157860114, arrivals 229/229. -/
theorem cell16_arrivals :
    iter 229 139157860114 = 1 ∧ iter 229 1252420741025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139157860114 ↔ P 1252420741025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 1394722982. -/
theorem cell16_meet : iter 32 139157860114 = iter 32 1252420741025 := by
  decide +kernel
/-- Cell 17 at j = 1843: u = 224419 + 1843*262144 = 483355811, B = 278412947218, arrivals 154/146. -/
theorem cell17_arrivals :
    iter 154 278412947218 = 1 ∧ iter 146 2505716524961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278412947218 ↔ P 2505716524961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 153, value 2. -/
theorem cell17_meet : iter 153 278412947218 = iter 153 2505716524961 := by
  decide +kernel
/-- Cell 18 at j = 1843: u = 93347 + 1843*524288 = 966356131, B = 556621131538, arrivals 117/120. -/
theorem cell18_arrivals :
    iter 117 556621131538 = 1 ∧ iter 120 5009590183841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556621131538 ↔ P 5009590183841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 556621131538 ≠ iter k 5009590183841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1843: u = 409824419 + 1843*452984832 = 835260869795, B = 481110261002002, arrivals 236/301. -/
theorem cell28_arrivals :
    iter 236 481110261002002 = 1 ∧ iter 301 4329992349018017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481110261002002 ↔ P 4329992349018017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 481110261002002 ≠ iter k 4329992349018017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1843: [1, 6, 8, 9, 10, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4246930 ≠ iter k 38222369 ∧
    iter k 135937810 ≠ iter k 1223440289 ∧
    iter k 543764242 ≠ iter k 4893878177 ∧
    iter k 1087434514 ≠ iter k 9786910625 ∧
    iter k 2174185234 ≠ iter k 19567667105 ∧
    iter k 17394593554 ≠ iter k 156551341985 ∧
    iter k 34792042258 ≠ iter k 313128380321 ∧
    iter k 556621131538 ≠ iter k 5009590183841 ∧
    iter k 481110261002002 ≠ iter k 4329992349018017 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1843
