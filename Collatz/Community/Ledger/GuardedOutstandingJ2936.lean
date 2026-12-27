set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2936.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2936, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2936 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2936.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2936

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










/-- Cell 0 at j = 2936: u = 0 + 2936*2 = 5872, B = 3382354, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3382354 = 1 ∧ iter 106 30441185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3382354 ↔ P 30441185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 380945. -/
theorem cell0_meet : iter 19 3382354 = iter 19 30441185 := by
  decide +kernel
/-- Cell 1 at j = 2936: u = 1 + 2936*4 = 11745, B = 6765202, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 6765202 = 1 ∧ iter 80 60886817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6765202 ↔ P 60886817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 857189. -/
theorem cell1_meet : iter 22 6765202 = iter 22 60886817 := by
  decide +kernel
/-- Cell 2 at j = 2936: u = 7 + 2936*8 = 23495, B = 13533202, arrivals 76/138. -/
theorem cell2_arrivals :
    iter 76 13533202 = 1 ∧ iter 138 121798817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13533202 ↔ P 121798817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13533202 = iter 137 121798817 := by
  decide +kernel
/-- Cell 3 at j = 2936: u = 11 + 2936*16 = 46987, B = 27064594, arrivals 109/174. -/
theorem cell3_arrivals :
    iter 109 27064594 = 1 ∧ iter 174 243581345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27064594 ↔ P 243581345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 27064594 ≠ iter k 243581345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2936: u = 19 + 2936*32 = 93971, B = 54127378, arrivals 78/78. -/
theorem cell4_arrivals :
    iter 78 54127378 = 1 ∧ iter 78 487146401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54127378 ↔ P 487146401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 40, value 171650. -/
theorem cell4_meet : iter 40 54127378 = iter 40 487146401 := by
  decide +kernel
/-- Cell 5 at j = 2936: u = 3 + 2936*64 = 187907, B = 108234514, arrivals 206/111. -/
theorem cell5_arrivals :
    iter 206 108234514 = 1 ∧ iter 111 974110625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108234514 ↔ P 974110625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 108234514 ≠ iter k 974110625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2936: u = 99 + 2936*128 = 375907, B = 216522514, arrivals 112/253. -/
theorem cell6_arrivals :
    iter 112 216522514 = 1 ∧ iter 253 1948702625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216522514 ↔ P 1948702625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 216522514 ≠ iter k 1948702625 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2936: u = 35 + 2936*256 = 751651, B = 432951058, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 432951058 = 1 ∧ iter 178 3896559521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432951058 ↔ P 3896559521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43343993. -/
theorem cell7_meet : iter 16 432951058 = iter 16 3896559521 := by
  decide +kernel
/-- Cell 8 at j = 2936: u = 419 + 2936*512 = 1503651, B = 866103058, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 866103058 = 1 ∧ iter 117 7794927521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866103058 ↔ P 7794927521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 65031077. -/
theorem cell8_meet : iter 18 866103058 = iter 18 7794927521 := by
  decide +kernel
/-- Cell 9 at j = 2936: u = 675 + 2936*1024 = 3007139, B = 1732112146, arrivals 115/180. -/
theorem cell9_arrivals :
    iter 115 1732112146 = 1 ∧ iter 180 15589009313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1732112146 ↔ P 15589009313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1732112146 ≠ iter k 15589009313 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2936: u = 163 + 2936*2048 = 6013091, B = 3463540498, arrivals 116/173. -/
theorem cell10_arrivals :
    iter 116 3463540498 = 1 ∧ iter 173 31171864481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3463540498 ↔ P 31171864481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3463540498 ≠ iter k 31171864481 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2936: u = 1187 + 2936*4096 = 12027043, B = 6927576850, arrivals 155/201. -/
theorem cell11_arrivals :
    iter 155 6927576850 = 1 ∧ iter 201 62348191649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6927576850 ↔ P 62348191649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 6927576850 = iter 200 62348191649 := by
  decide +kernel
/-- Cell 12 at j = 2936: u = 7331 + 2936*8192 = 24059043, B = 13858008850, arrivals 186/186. -/
theorem cell12_arrivals :
    iter 186 13858008850 = 1 ∧ iter 186 124722079649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13858008850 ↔ P 124722079649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 76, value 60205376. -/
theorem cell12_meet : iter 76 13858008850 = iter 76 124722079649 := by
  decide +kernel
/-- Cell 13 at j = 2936: u = 3235 + 2936*16384 = 48106659, B = 27709435666, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 27709435666 = 1 ∧ iter 184 249384920993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27709435666 ↔ P 249384920993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 120, value 23861. -/
theorem cell13_meet : iter 120 27709435666 = iter 120 249384920993 := by
  decide +kernel
/-- Cell 14 at j = 2936: u = 11427 + 2936*32768 = 96218275, B = 55421726482, arrivals 93/177. -/
theorem cell14_arrivals :
    iter 93 55421726482 = 1 ∧ iter 177 498795538337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55421726482 ↔ P 498795538337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 55421726482 = iter 176 498795538337 := by
  decide +kernel
/-- Cell 16 at j = 2936: u = 27811 + 2936*131072 = 384855203, B = 221676597010, arrivals 179/141. -/
theorem cell16_arrivals :
    iter 179 221676597010 = 1 ∧ iter 141 1995089373089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221676597010 ↔ P 1995089373089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 221676597010 = iter 178 1995089373089 := by
  decide +kernel
/-- Cell 17 at j = 2936: u = 224419 + 2936*262144 = 769879203, B = 443450421010, arrivals 153/248. -/
theorem cell17_arrivals :
    iter 153 443450421010 = 1 ∧ iter 248 3991053789089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443450421010 ↔ P 3991053789089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 443450421010 ≠ iter k 3991053789089 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2936: u = 93347 + 2936*524288 = 1539402915, B = 886696079122, arrivals 265/265. -/
theorem cell18_arrivals :
    iter 265 886696079122 = 1 ∧ iter 265 7980264712097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886696079122 ↔ P 7980264712097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 139331. -/
theorem cell18_meet : iter 86 886696079122 = iter 86 7980264712097 := by
  decide +kernel
/-- Cell 28 at j = 2936: u = 409824419 + 2936*452984832 = 1330373291171, B = 766295015714578, arrivals 270/194. -/
theorem cell28_arrivals :
    iter 270 766295015714578 = 1 ∧ iter 194 6896655141431201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 766295015714578 ↔ P 6896655141431201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 766295015714578 = iter 269 6896655141431201 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2936: [3, 5, 6, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 27064594 ≠ iter k 243581345 ∧
    iter k 108234514 ≠ iter k 974110625 ∧
    iter k 216522514 ≠ iter k 1948702625 ∧
    iter k 1732112146 ≠ iter k 15589009313 ∧
    iter k 3463540498 ≠ iter k 31171864481 ∧
    iter k 443450421010 ≠ iter k 3991053789089 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2936
