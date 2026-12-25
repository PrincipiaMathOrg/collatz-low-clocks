set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 12288.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 12288, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 12288 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 12288.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ12288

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










/-- Cell 0 at j = 12288: u = 0 + 12288*2 = 24576, B = 14155858, arrivals 116/146. -/
theorem cell0_arrivals :
    iter 116 14155858 = 1 ∧ iter 146 127402721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14155858 ↔ P 127402721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 14155858 = iter 145 127402721 := by
  decide +kernel
/-- Cell 1 at j = 12288: u = 1 + 12288*4 = 49153, B = 28312210, arrivals 90/174. -/
theorem cell1_arrivals :
    iter 90 28312210 = 1 ∧ iter 174 254809889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28312210 ↔ P 254809889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 28312210 = iter 173 254809889 := by
  decide +kernel
/-- Cell 2 at j = 12288: u = 7 + 12288*8 = 98311, B = 56627218, arrivals 91/148. -/
theorem cell2_arrivals :
    iter 91 56627218 = 1 ∧ iter 148 509644961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56627218 ↔ P 509644961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 56627218 ≠ iter k 509644961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 12288: u = 11 + 12288*16 = 196619, B = 113252626, arrivals 111/111. -/
theorem cell3_arrivals :
    iter 111 113252626 = 1 ∧ iter 111 1019273633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113252626 ↔ P 1019273633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 49, value 56819. -/
theorem cell3_meet : iter 49 113252626 = iter 49 1019273633 := by
  decide +kernel
/-- Cell 4 at j = 12288: u = 19 + 12288*32 = 393235, B = 226503442, arrivals 93/158. -/
theorem cell4_arrivals :
    iter 93 226503442 = 1 ∧ iter 158 2038530977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226503442 ↔ P 2038530977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 226503442 ≠ iter k 2038530977 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 12288: u = 3 + 12288*64 = 786435, B = 452986642, arrivals 124/113. -/
theorem cell5_arrivals :
    iter 124 452986642 = 1 ∧ iter 113 4076879777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452986642 ↔ P 4076879777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 452986642 ≠ iter k 4076879777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 12288: u = 99 + 12288*128 = 1572963, B = 906026770, arrivals 114/160. -/
theorem cell6_arrivals :
    iter 114 906026770 = 1 ∧ iter 160 8154240929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906026770 ↔ P 8154240929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 906026770 = iter 159 8154240929 := by
  decide +kernel
/-- Cell 7 at j = 12288: u = 35 + 12288*256 = 3145763, B = 1811959570, arrivals 126/126. -/
theorem cell7_arrivals :
    iter 126 1811959570 = 1 ∧ iter 126 16307636129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811959570 ↔ P 16307636129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 181400555. -/
theorem cell7_meet : iter 16 1811959570 = iter 16 16307636129 := by
  decide +kernel
/-- Cell 8 at j = 12288: u = 419 + 12288*512 = 6291875, B = 3624120082, arrivals 62/62. -/
theorem cell8_arrivals :
    iter 62 3624120082 = 1 ∧ iter 62 32617080737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3624120082 ↔ P 32617080737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 272115920. -/
theorem cell8_meet : iter 18 3624120082 = iter 18 32617080737 := by
  decide +kernel
/-- Cell 9 at j = 12288: u = 675 + 12288*1024 = 12583587, B = 7248146194, arrivals 163/239. -/
theorem cell9_arrivals :
    iter 163 7248146194 = 1 ∧ iter 239 65233315745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7248146194 ↔ P 65233315745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 238, value 2. -/
theorem cell9_meet : iter 238 7248146194 = iter 238 65233315745 := by
  decide +kernel
/-- Cell 10 at j = 12288: u = 163 + 12288*2048 = 25165987, B = 14495608594, arrivals 194/129. -/
theorem cell10_arrivals :
    iter 194 14495608594 = 1 ∧ iter 129 130460477345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14495608594 ↔ P 130460477345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 14495608594 ≠ iter k 130460477345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 12288: u = 1187 + 12288*4096 = 50332835, B = 28991713042, arrivals 119/195. -/
theorem cell11_arrivals :
    iter 119 28991713042 = 1 ∧ iter 195 260925417377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28991713042 ↔ P 260925417377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 194, value 2. -/
theorem cell11_meet : iter 194 28991713042 = iter 194 260925417377 := by
  decide +kernel
/-- Cell 12 at j = 12288: u = 7331 + 12288*8192 = 100670627, B = 57986281234, arrivals 196/131. -/
theorem cell12_arrivals :
    iter 196 57986281234 = 1 ∧ iter 131 521876531105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57986281234 ↔ P 521876531105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 57986281234 ≠ iter k 521876531105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 12288: u = 3235 + 12288*16384 = 201329827, B = 115965980434, arrivals 186/197. -/
theorem cell13_arrivals :
    iter 186 115965980434 = 1 ∧ iter 197 1043693823905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115965980434 ↔ P 1043693823905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 115965980434 ≠ iter k 1043693823905 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 12288: u = 11427 + 12288*32768 = 402664611, B = 231934816018, arrivals 252/133. -/
theorem cell14_arrivals :
    iter 252 231934816018 = 1 ∧ iter 133 2087413344161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231934816018 ↔ P 2087413344161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 231934816018 ≠ iter k 2087413344161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 12288: u = 27811 + 12288*131072 = 1610640547, B = 927728955154, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 927728955154 = 1 ∧ iter 162 8349560596385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927728955154 ↔ P 8349560596385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 9362. -/
theorem cell16_meet : iter 128 927728955154 = iter 128 8349560596385 := by
  decide +kernel
/-- Cell 17 at j = 12288: u = 224419 + 12288*262144 = 3221449891, B = 1855555137298, arrivals 125/171. -/
theorem cell17_arrivals :
    iter 125 1855555137298 = 1 ∧ iter 171 16699996235681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855555137298 ↔ P 16699996235681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 170, value 2. -/
theorem cell17_meet : iter 170 1855555137298 = iter 170 16699996235681 := by
  decide +kernel
/-- Cell 18 at j = 12288: u = 93347 + 12288*524288 = 6442544291, B = 3710905511698, arrivals 191/256. -/
theorem cell18_arrivals :
    iter 191 3710905511698 = 1 ∧ iter 256 33398149605281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3710905511698 ↔ P 33398149605281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 3710905511698 ≠ iter k 33398149605281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 12288: u = 409824419 + 12288*452984832 = 5566687440035, B = 3206411965460242, arrivals 307/307. -/
theorem cell28_arrivals :
    iter 307 3206411965460242 = 1 ∧ iter 307 28857707689142177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3206411965460242 ↔ P 28857707689142177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 78, value 128982219977. -/
theorem cell28_meet : iter 78 3206411965460242 = iter 78 28857707689142177 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 12288: [2, 4, 5, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56627218 ≠ iter k 509644961 ∧
    iter k 226503442 ≠ iter k 2038530977 ∧
    iter k 452986642 ≠ iter k 4076879777 ∧
    iter k 14495608594 ≠ iter k 130460477345 ∧
    iter k 57986281234 ≠ iter k 521876531105 ∧
    iter k 115965980434 ≠ iter k 1043693823905 ∧
    iter k 231934816018 ≠ iter k 2087413344161 ∧
    iter k 3710905511698 ≠ iter k 33398149605281 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ12288
