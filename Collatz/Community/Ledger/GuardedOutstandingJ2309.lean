set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2309.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2309, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2309 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2309.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2309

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










/-- Cell 0 at j = 2309: u = 0 + 2309*2 = 4618, B = 2660050, arrivals 96/80. -/
theorem cell0_arrivals :
    iter 96 2660050 = 1 ∧ iter 80 23940449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2660050 ↔ P 23940449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 95, value 2. -/
theorem cell0_meet : iter 95 2660050 = iter 95 23940449 := by
  decide +kernel
/-- Cell 1 at j = 2309: u = 1 + 2309*4 = 9237, B = 5320594, arrivals 59/162. -/
theorem cell1_arrivals :
    iter 59 5320594 = 1 ∧ iter 162 47885345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5320594 ↔ P 47885345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5320594 ≠ iter k 47885345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2309: u = 7 + 2309*8 = 18479, B = 10643986, arrivals 144/163. -/
theorem cell2_arrivals :
    iter 144 10643986 = 1 ∧ iter 163 95795873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10643986 ↔ P 95795873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10643986 ≠ iter k 95795873 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2309: u = 11 + 2309*16 = 36955, B = 21286162, arrivals 118/118. -/
theorem cell3_arrivals :
    iter 118 21286162 = 1 ∧ iter 118 191575457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21286162 ↔ P 191575457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 2189567. -/
theorem cell3_meet : iter 54 21286162 = iter 54 191575457 := by
  decide +kernel
/-- Cell 4 at j = 2309: u = 19 + 2309*32 = 73907, B = 42570514, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 42570514 = 1 ∧ iter 84 383134625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42570514 ↔ P 383134625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 22808. -/
theorem cell4_meet : iter 60 42570514 = iter 60 383134625 := by
  decide +kernel
/-- Cell 5 at j = 2309: u = 3 + 2309*64 = 147779, B = 85120786, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 85120786 = 1 ∧ iter 117 766087073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85120786 ↔ P 766087073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 17102. -/
theorem cell5_meet : iter 63 85120786 = iter 63 766087073 := by
  decide +kernel
/-- Cell 6 at j = 2309: u = 99 + 2309*128 = 295651, B = 170295058, arrivals 86/86. -/
theorem cell6_arrivals :
    iter 86 170295058 = 1 ∧ iter 86 1532655521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170295058 ↔ P 1532655521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 24274469. -/
theorem cell6_meet : iter 25 170295058 = iter 25 1532655521 := by
  decide +kernel
/-- Cell 7 at j = 2309: u = 35 + 2309*256 = 591139, B = 340496146, arrivals 176/87. -/
theorem cell7_arrivals :
    iter 176 340496146 = 1 ∧ iter 87 3064465313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340496146 ↔ P 3064465313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 340496146 ≠ iter k 3064465313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2309: u = 419 + 2309*512 = 1182627, B = 681193234, arrivals 131/215. -/
theorem cell8_arrivals :
    iter 131 681193234 = 1 ∧ iter 215 6130739105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681193234 ↔ P 6130739105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 214, value 2. -/
theorem cell8_meet : iter 214 681193234 = iter 214 6130739105 := by
  decide +kernel
/-- Cell 9 at j = 2309: u = 675 + 2309*1024 = 2365091, B = 1362292498, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 1362292498 = 1 ∧ iter 170 12260632481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1362292498 ↔ P 12260632481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 2315. -/
theorem cell9_meet : iter 100 1362292498 = iter 100 12260632481 := by
  decide +kernel
/-- Cell 10 at j = 2309: u = 163 + 2309*2048 = 4728995, B = 2723901202, arrivals 179/206. -/
theorem cell10_arrivals :
    iter 179 2723901202 = 1 ∧ iter 206 24515110817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2723901202 ↔ P 24515110817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2723901202 ≠ iter k 24515110817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2309: u = 1187 + 2309*4096 = 9458851, B = 5448298258, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 5448298258 = 1 ∧ iter 172 49034684321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5448298258 ↔ P 49034684321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 1025021. -/
theorem cell11_meet : iter 52 5448298258 = iter 52 49034684321 := by
  decide +kernel
/-- Cell 12 at j = 2309: u = 7331 + 2309*8192 = 18922659, B = 10899451666, arrivals 124/192. -/
theorem cell12_arrivals :
    iter 124 10899451666 = 1 ∧ iter 192 98095064993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10899451666 ↔ P 98095064993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 191, value 2. -/
theorem cell12_meet : iter 191 10899451666 = iter 191 98095064993 := by
  decide +kernel
/-- Cell 13 at j = 2309: u = 3235 + 2309*16384 = 37833891, B = 21792321298, arrivals 201/182. -/
theorem cell13_arrivals :
    iter 201 21792321298 = 1 ∧ iter 182 196130891681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21792321298 ↔ P 196130891681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21792321298 ≠ iter k 196130891681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2309: u = 11427 + 2309*32768 = 75672739, B = 43587497746, arrivals 202/126. -/
theorem cell14_arrivals :
    iter 202 43587497746 = 1 ∧ iter 126 392287479713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43587497746 ↔ P 392287479713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 43587497746 = iter 201 392287479713 := by
  decide +kernel
/-- Cell 16 at j = 2309: u = 27811 + 2309*131072 = 302673059, B = 174339682066, arrivals 128/212. -/
theorem cell16_arrivals :
    iter 128 174339682066 = 1 ∧ iter 212 1569057138593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174339682066 ↔ P 1569057138593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 174339682066 = iter 211 1569057138593 := by
  decide +kernel
/-- Cell 17 at j = 2309: u = 224419 + 2309*262144 = 605514915, B = 348776591122, arrivals 178/281. -/
theorem cell17_arrivals :
    iter 178 348776591122 = 1 ∧ iter 281 3138989320097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348776591122 ↔ P 3138989320097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 348776591122 ≠ iter k 3138989320097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2309: u = 93347 + 2309*524288 = 1210674339, B = 697348419346, arrivals 233/206. -/
theorem cell18_arrivals :
    iter 233 697348419346 = 1 ∧ iter 206 6276135774113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 697348419346 ↔ P 6276135774113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 697348419346 ≠ iter k 6276135774113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2309: u = 409824419 + 2309*452984832 = 1046351801507, B = 602698637668114, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 602698637668114 = 1 ∧ iter 257 5424287739013025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602698637668114 ↔ P 5424287739013025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 1278511211. -/
theorem cell28_meet : iter 87 602698637668114 = iter 87 5424287739013025 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2309: [1, 2, 7, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5320594 ≠ iter k 47885345 ∧
    iter k 10643986 ≠ iter k 95795873 ∧
    iter k 340496146 ≠ iter k 3064465313 ∧
    iter k 2723901202 ≠ iter k 24515110817 ∧
    iter k 21792321298 ≠ iter k 196130891681 ∧
    iter k 348776591122 ≠ iter k 3138989320097 ∧
    iter k 697348419346 ≠ iter k 6276135774113 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2309
