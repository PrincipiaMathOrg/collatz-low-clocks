set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3048.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3048, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3048 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3048.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3048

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










/-- Cell 0 at j = 3048: u = 0 + 3048*2 = 6096, B = 3511378, arrivals 52/133. -/
theorem cell0_arrivals :
    iter 52 3511378 = 1 ∧ iter 133 31602401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3511378 ↔ P 31602401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3511378 ≠ iter k 31602401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3048: u = 1 + 3048*4 = 12193, B = 7023250, arrivals 88/126. -/
theorem cell1_arrivals :
    iter 88 7023250 = 1 ∧ iter 126 63209249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7023250 ↔ P 63209249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 125, value 2. -/
theorem cell1_meet : iter 125 7023250 = iter 125 63209249 := by
  decide +kernel
/-- Cell 2 at j = 3048: u = 7 + 3048*8 = 24391, B = 14049298, arrivals 103/92. -/
theorem cell2_arrivals :
    iter 103 14049298 = 1 ∧ iter 92 126443681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14049298 ↔ P 126443681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14049298 ≠ iter k 126443681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3048: u = 11 + 3048*16 = 48779, B = 28096786, arrivals 128/104. -/
theorem cell3_arrivals :
    iter 128 28096786 = 1 ∧ iter 104 252871073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28096786 ↔ P 252871073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 28096786 = iter 127 252871073 := by
  decide +kernel
/-- Cell 4 at j = 3048: u = 19 + 3048*32 = 97555, B = 56191762, arrivals 194/156. -/
theorem cell4_arrivals :
    iter 194 56191762 = 1 ∧ iter 156 505725857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56191762 ↔ P 505725857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 56191762 = iter 193 505725857 := by
  decide +kernel
/-- Cell 5 at j = 3048: u = 3 + 3048*64 = 195075, B = 112363282, arrivals 92/106. -/
theorem cell5_arrivals :
    iter 92 112363282 = 1 ∧ iter 106 1011269537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112363282 ↔ P 1011269537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 112363282 = iter 105 1011269537 := by
  decide +kernel
/-- Cell 6 at j = 3048: u = 99 + 3048*128 = 390243, B = 224780050, arrivals 150/196. -/
theorem cell6_arrivals :
    iter 150 224780050 = 1 ∧ iter 196 2023020449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224780050 ↔ P 2023020449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 224780050 = iter 195 2023020449 := by
  decide +kernel
/-- Cell 7 at j = 3048: u = 35 + 3048*256 = 780323, B = 449466130, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 449466130 = 1 ∧ iter 197 4045195169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449466130 ↔ P 4045195169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44997365. -/
theorem cell7_meet : iter 16 449466130 = iter 16 4045195169 := by
  decide +kernel
/-- Cell 8 at j = 3048: u = 419 + 3048*512 = 1560995, B = 899133202, arrivals 236/236. -/
theorem cell8_arrivals :
    iter 236 899133202 = 1 ∧ iter 236 8092198817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 899133202 ↔ P 8092198817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 67511135. -/
theorem cell8_meet : iter 18 899133202 = iter 18 8092198817 := by
  decide +kernel
/-- Cell 9 at j = 3048: u = 675 + 3048*1024 = 3121827, B = 1798172434, arrivals 237/237. -/
theorem cell9_arrivals :
    iter 237 1798172434 = 1 ∧ iter 237 16183551905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1798172434 ↔ P 16183551905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 56959544. -/
theorem cell9_meet : iter 24 1798172434 = iter 24 16183551905 := by
  decide +kernel
/-- Cell 10 at j = 3048: u = 163 + 3048*2048 = 6242467, B = 3595661074, arrivals 200/181. -/
theorem cell10_arrivals :
    iter 200 3595661074 = 1 ∧ iter 181 32360949665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3595661074 ↔ P 32360949665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3595661074 ≠ iter k 32360949665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3048: u = 1187 + 3048*4096 = 12485795, B = 7191818002, arrivals 128/98. -/
theorem cell11_arrivals :
    iter 128 7191818002 = 1 ∧ iter 98 64726362017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7191818002 ↔ P 64726362017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 7191818002 = iter 127 64726362017 := by
  decide +kernel
/-- Cell 12 at j = 3048: u = 7331 + 3048*8192 = 24976547, B = 14386491154, arrivals 102/164. -/
theorem cell12_arrivals :
    iter 102 14386491154 = 1 ∧ iter 164 129478420385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14386491154 ↔ P 129478420385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14386491154 = iter 163 129478420385 := by
  decide +kernel
/-- Cell 13 at j = 3048: u = 3235 + 3048*16384 = 49941667, B = 28766400274, arrivals 195/195. -/
theorem cell13_arrivals :
    iter 195 28766400274 = 1 ∧ iter 195 258897602465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28766400274 ↔ P 258897602465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 111088037. -/
theorem cell13_meet : iter 73 28766400274 = iter 73 258897602465 := by
  decide +kernel
/-- Cell 14 at j = 3048: u = 11427 + 3048*32768 = 99888291, B = 57535655698, arrivals 204/204. -/
theorem cell14_arrivals :
    iter 204 57535655698 = 1 ∧ iter 204 517820901281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57535655698 ↔ P 517820901281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 10172. -/
theorem cell14_meet : iter 89 57535655698 = iter 89 517820901281 := by
  decide +kernel
/-- Cell 16 at j = 3048: u = 27811 + 3048*131072 = 399535267, B = 230132313874, arrivals 168/206. -/
theorem cell16_arrivals :
    iter 168 230132313874 = 1 ∧ iter 206 2071190824865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230132313874 ↔ P 2071190824865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 230132313874 = iter 205 2071190824865 := by
  decide +kernel
/-- Cell 17 at j = 3048: u = 224419 + 3048*262144 = 799239331, B = 460361854738, arrivals 234/245. -/
theorem cell17_arrivals :
    iter 234 460361854738 = 1 ∧ iter 245 4143256692641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460361854738 ↔ P 4143256692641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 460361854738 ≠ iter k 4143256692641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3048: u = 93347 + 3048*524288 = 1598123171, B = 920518946578, arrivals 246/246. -/
theorem cell18_arrivals :
    iter 246 920518946578 = 1 ∧ iter 246 8284670519201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 920518946578 ↔ P 8284670519201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 1352990. -/
theorem cell18_meet : iter 59 920518946578 = iter 59 8284670519201 := by
  decide +kernel
/-- Cell 28 at j = 3048: u = 409824419 + 3048*452984832 = 1381107592355, B = 795517973196562, arrivals 194/194. -/
theorem cell28_arrivals :
    iter 194 795517973196562 = 1 ∧ iter 194 7159661758769057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795517973196562 ↔ P 7159661758769057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 399107897723. -/
theorem cell28_meet : iter 49 795517973196562 = iter 49 7159661758769057 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3048: [0, 2, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3511378 ≠ iter k 31602401 ∧
    iter k 14049298 ≠ iter k 126443681 ∧
    iter k 3595661074 ≠ iter k 32360949665 ∧
    iter k 460361854738 ≠ iter k 4143256692641 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3048
