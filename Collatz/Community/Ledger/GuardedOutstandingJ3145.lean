set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3145.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3145, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3145 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3145.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3145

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










/-- Cell 0 at j = 3145: u = 0 + 3145*2 = 6290, B = 3623122, arrivals 106/98. -/
theorem cell0_arrivals :
    iter 106 3623122 = 1 ∧ iter 98 32608097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3623122 ↔ P 32608097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 3623122 = iter 105 32608097 := by
  decide +kernel
/-- Cell 1 at j = 3145: u = 1 + 3145*4 = 12581, B = 7246738, arrivals 126/153. -/
theorem cell1_arrivals :
    iter 126 7246738 = 1 ∧ iter 153 65220641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7246738 ↔ P 65220641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7246738 ≠ iter k 65220641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3145: u = 7 + 3145*8 = 25167, B = 14496274, arrivals 100/135. -/
theorem cell2_arrivals :
    iter 100 14496274 = 1 ∧ iter 135 130466465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14496274 ↔ P 130466465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14496274 ≠ iter k 130466465 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3145: u = 11 + 3145*16 = 50331, B = 28990738, arrivals 98/136. -/
theorem cell3_arrivals :
    iter 98 28990738 = 1 ∧ iter 136 260916641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28990738 ↔ P 260916641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 28990738 = iter 135 260916641 := by
  decide +kernel
/-- Cell 4 at j = 3145: u = 19 + 3145*32 = 100659, B = 57979666, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 57979666 = 1 ∧ iter 102 521816993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57979666 ↔ P 521816993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 137900. -/
theorem cell4_meet : iter 42 57979666 = iter 42 521816993 := by
  decide +kernel
/-- Cell 5 at j = 3145: u = 3 + 3145*64 = 201283, B = 115939090, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 115939090 = 1 ∧ iter 157 1043451809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115939090 ↔ P 1043451809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 66105497. -/
theorem cell5_meet : iter 23 115939090 = iter 23 1043451809 := by
  decide +kernel
/-- Cell 6 at j = 3145: u = 99 + 3145*128 = 402659, B = 231931666, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 231931666 = 1 ∧ iter 139 2087384993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231931666 ↔ P 2087384993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 39182663. -/
theorem cell6_meet : iter 20 231931666 = iter 20 2087384993 := by
  decide +kernel
/-- Cell 7 at j = 3145: u = 35 + 3145*256 = 805155, B = 463769362, arrivals 216/216. -/
theorem cell7_arrivals :
    iter 216 463769362 = 1 ∧ iter 216 4173924257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463769362 ↔ P 4173924257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 69643955. -/
theorem cell7_meet : iter 17 463769362 = iter 17 4173924257 := by
  decide +kernel
/-- Cell 8 at j = 3145: u = 419 + 3145*512 = 1610659, B = 927739666, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 927739666 = 1 ∧ iter 160 8349656993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927739666 ↔ P 8349656993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 52244282. -/
theorem cell8_meet : iter 20 927739666 = iter 20 8349656993 := by
  decide +kernel
/-- Cell 9 at j = 3145: u = 675 + 3145*1024 = 3221155, B = 1855385362, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1855385362 = 1 ∧ iter 104 16698468257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855385362 ↔ P 16698468257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 52241636. -/
theorem cell9_meet : iter 21 1855385362 = iter 21 16698468257 := by
  decide +kernel
/-- Cell 10 at j = 3145: u = 163 + 3145*2048 = 6441123, B = 3710086930, arrivals 162/162. -/
theorem cell10_arrivals :
    iter 162 3710086930 = 1 ∧ iter 162 33390782369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3710086930 ↔ P 33390782369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 47. -/
theorem cell10_meet : iter 96 3710086930 = iter 96 33390782369 := by
  decide +kernel
/-- Cell 11 at j = 3145: u = 1187 + 3145*4096 = 12883107, B = 7420669714, arrivals 144/155. -/
theorem cell11_arrivals :
    iter 144 7420669714 = 1 ∧ iter 155 66786027425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7420669714 ↔ P 66786027425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7420669714 ≠ iter k 66786027425 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3145: u = 7331 + 3145*8192 = 25771171, B = 14844194578, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 14844194578 = 1 ∧ iter 172 133597751201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14844194578 ↔ P 133597751201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 641. -/
theorem cell12_meet : iter 137 14844194578 = iter 137 133597751201 := by
  decide +kernel
/-- Cell 13 at j = 3145: u = 3235 + 3145*16384 = 51530915, B = 29681807122, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 29681807122 = 1 ∧ iter 146 267136264097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29681807122 ↔ P 267136264097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 41978. -/
theorem cell13_meet : iter 86 29681807122 = iter 86 267136264097 := by
  decide +kernel
/-- Cell 14 at j = 3145: u = 11427 + 3145*32768 = 103066787, B = 59366469394, arrivals 196/139. -/
theorem cell14_arrivals :
    iter 196 59366469394 = 1 ∧ iter 139 534298224545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59366469394 ↔ P 534298224545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59366469394 ≠ iter k 534298224545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3145: u = 27811 + 3145*131072 = 412249251, B = 237455568658, arrivals 168/168. -/
theorem cell16_arrivals :
    iter 168 237455568658 = 1 ∧ iter 168 2137100117921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237455568658 ↔ P 2137100117921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 102, value 47. -/
theorem cell16_meet : iter 102 237455568658 = iter 102 2137100117921 := by
  decide +kernel
/-- Cell 17 at j = 3145: u = 224419 + 3145*262144 = 824667299, B = 475008364306, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 475008364306 = 1 ∧ iter 169 4275075278753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475008364306 ↔ P 4275075278753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 20. -/
theorem cell17_meet : iter 163 475008364306 = iter 163 4275075278753 := by
  decide +kernel
/-- Cell 18 at j = 3145: u = 93347 + 3145*524288 = 1648979107, B = 949811965714, arrivals 170/162. -/
theorem cell18_arrivals :
    iter 170 949811965714 = 1 ∧ iter 162 8548307691425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 949811965714 ↔ P 8548307691425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 949811965714 = iter 169 8548307691425 := by
  decide +kernel
/-- Cell 28 at j = 3145: u = 409824419 + 3145*452984832 = 1425047121059, B = 820827141730066, arrivals 221/183. -/
theorem cell28_arrivals :
    iter 221 820827141730066 = 1 ∧ iter 183 7387444275570593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820827141730066 ↔ P 7387444275570593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 820827141730066 = iter 220 7387444275570593 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3145: [1, 2, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7246738 ≠ iter k 65220641 ∧
    iter k 14496274 ≠ iter k 130466465 ∧
    iter k 7420669714 ≠ iter k 66786027425 ∧
    iter k 59366469394 ≠ iter k 534298224545 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3145
