set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 671.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 671, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 671 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 671.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ671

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










/-- Cell 0 at j = 671: u = 0 + 671*2 = 1342, B = 773074, arrivals 69/137. -/
theorem cell0_arrivals :
    iter 69 773074 = 1 ∧ iter 137 6957665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773074 ↔ P 6957665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 773074 = iter 136 6957665 := by
  decide +kernel
/-- Cell 1 at j = 671: u = 1 + 671*4 = 2685, B = 1546642, arrivals 100/135. -/
theorem cell1_arrivals :
    iter 100 1546642 = 1 ∧ iter 135 13919777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1546642 ↔ P 13919777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1546642 ≠ iter k 13919777 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 671: u = 7 + 671*8 = 5375, B = 3096082, arrivals 128/147. -/
theorem cell2_arrivals :
    iter 128 3096082 = 1 ∧ iter 147 27864737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3096082 ↔ P 27864737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3096082 ≠ iter k 27864737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 671: u = 11 + 671*16 = 10747, B = 6190354, arrivals 72/110. -/
theorem cell3_arrivals :
    iter 72 6190354 = 1 ∧ iter 110 55713185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6190354 ↔ P 55713185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 6190354 = iter 109 55713185 := by
  decide +kernel
/-- Cell 4 at j = 671: u = 19 + 671*32 = 21491, B = 12378898, arrivals 92/111. -/
theorem cell4_arrivals :
    iter 92 12378898 = 1 ∧ iter 111 111410081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12378898 ↔ P 111410081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 12378898 ≠ iter k 111410081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 671: u = 3 + 671*64 = 42947, B = 24737554, arrivals 112/74. -/
theorem cell5_arrivals :
    iter 112 24737554 = 1 ∧ iter 74 222637985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24737554 ↔ P 222637985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 111, value 2. -/
theorem cell5_meet : iter 111 24737554 = iter 111 222637985 := by
  decide +kernel
/-- Cell 6 at j = 671: u = 99 + 671*128 = 85987, B = 49528594, arrivals 113/132. -/
theorem cell6_arrivals :
    iter 113 49528594 = 1 ∧ iter 132 445757345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49528594 ↔ P 445757345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 49528594 ≠ iter k 445757345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 671: u = 35 + 671*256 = 171811, B = 98963218, arrivals 152/152. -/
theorem cell7_arrivals :
    iter 152 98963218 = 1 ∧ iter 152 890668961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98963218 ↔ P 890668961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 22291868. -/
theorem cell7_meet : iter 18 98963218 = iter 18 890668961 := by
  decide +kernel
/-- Cell 8 at j = 671: u = 419 + 671*512 = 343971, B = 198127378, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 198127378 = 1 ∧ iter 161 1783146401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198127378 ↔ P 1783146401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 39, value 418871. -/
theorem cell8_meet : iter 39 198127378 = iter 39 1783146401 := by
  decide +kernel
/-- Cell 9 at j = 671: u = 675 + 671*1024 = 687779, B = 396160786, arrivals 116/78. -/
theorem cell9_arrivals :
    iter 116 396160786 = 1 ∧ iter 78 3565447073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396160786 ↔ P 3565447073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 2. -/
theorem cell9_meet : iter 115 396160786 = iter 115 3565447073 := by
  decide +kernel
/-- Cell 10 at j = 671: u = 163 + 671*2048 = 1374371, B = 791637778, arrivals 147/117. -/
theorem cell10_arrivals :
    iter 147 791637778 = 1 ∧ iter 117 7124740001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 791637778 ↔ P 7124740001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 791637778 = iter 146 7124740001 := by
  decide +kernel
/-- Cell 11 at j = 671: u = 1187 + 671*4096 = 2749603, B = 1583771410, arrivals 145/118. -/
theorem cell11_arrivals :
    iter 145 1583771410 = 1 ∧ iter 118 14253942689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1583771410 ↔ P 14253942689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1583771410 ≠ iter k 14253942689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 671: u = 7331 + 671*8192 = 5504163, B = 3170397970, arrivals 138/119. -/
theorem cell12_arrivals :
    iter 138 3170397970 = 1 ∧ iter 119 28533581729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3170397970 ↔ P 28533581729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3170397970 ≠ iter k 28533581729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 671: u = 3235 + 671*16384 = 10996899, B = 6334213906, arrivals 120/204. -/
theorem cell13_arrivals :
    iter 120 6334213906 = 1 ∧ iter 204 57007925153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6334213906 ↔ P 57007925153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 203, value 2. -/
theorem cell13_meet : iter 203 6334213906 = iter 203 57007925153 := by
  decide +kernel
/-- Cell 14 at j = 671: u = 11427 + 671*32768 = 21998755, B = 12671282962, arrivals 132/224. -/
theorem cell14_arrivals :
    iter 132 12671282962 = 1 ∧ iter 224 114041546657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12671282962 ↔ P 114041546657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 12671282962 = iter 223 114041546657 := by
  decide +kernel
/-- Cell 16 at j = 671: u = 27811 + 671*131072 = 87977123, B = 50674822930, arrivals 123/207. -/
theorem cell16_arrivals :
    iter 123 50674822930 = 1 ∧ iter 207 456073406369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50674822930 ↔ P 456073406369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 206, value 2. -/
theorem cell16_meet : iter 206 50674822930 = iter 206 456073406369 := by
  decide +kernel
/-- Cell 17 at j = 671: u = 224419 + 671*262144 = 176123043, B = 101446872850, arrivals 200/154. -/
theorem cell17_arrivals :
    iter 200 101446872850 = 1 ∧ iter 154 913021855649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101446872850 ↔ P 913021855649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 101446872850 = iter 199 913021855649 := by
  decide +kernel
/-- Cell 18 at j = 671: u = 93347 + 671*524288 = 351890595, B = 202688982802, arrivals 87/155. -/
theorem cell18_arrivals :
    iter 87 202688982802 = 1 ∧ iter 155 1824200845217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202688982802 ↔ P 1824200845217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 2. -/
theorem cell18_meet : iter 154 202688982802 = iter 154 1824200845217 := by
  decide +kernel
/-- Cell 28 at j = 671: u = 409824419 + 671*452984832 = 304362646691, B = 175312884494098, arrivals 187/271. -/
theorem cell28_arrivals :
    iter 187 175312884494098 = 1 ∧ iter 271 1577815960446881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175312884494098 ↔ P 1577815960446881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 175312884494098 = iter 270 1577815960446881 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 671: [1, 2, 4, 6, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1546642 ≠ iter k 13919777 ∧
    iter k 3096082 ≠ iter k 27864737 ∧
    iter k 12378898 ≠ iter k 111410081 ∧
    iter k 49528594 ≠ iter k 445757345 ∧
    iter k 1583771410 ≠ iter k 14253942689 ∧
    iter k 3170397970 ≠ iter k 28533581729 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ671
