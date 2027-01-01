set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2020.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2020, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2020 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2020.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2020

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










/-- Cell 0 at j = 2020: u = 0 + 2020*2 = 4040, B = 2327122, arrivals 69/134. -/
theorem cell0_arrivals :
    iter 69 2327122 = 1 ∧ iter 134 20944097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2327122 ↔ P 20944097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2327122 ≠ iter k 20944097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2020: u = 1 + 2020*4 = 8081, B = 4654738, arrivals 38/108. -/
theorem cell1_arrivals :
    iter 38 4654738 = 1 ∧ iter 108 41892641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4654738 ↔ P 41892641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 107, value 2. -/
theorem cell1_meet : iter 107 4654738 = iter 107 41892641 := by
  decide +kernel
/-- Cell 2 at j = 2020: u = 7 + 2020*8 = 16167, B = 9312274, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 9312274 = 1 ∧ iter 90 83810465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9312274 ↔ P 83810465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 560000. -/
theorem cell2_meet : iter 31 9312274 = iter 31 83810465 := by
  decide +kernel
/-- Cell 3 at j = 2020: u = 11 + 2020*16 = 32331, B = 18622738, arrivals 129/129. -/
theorem cell3_arrivals :
    iter 129 18622738 = 1 ∧ iter 129 167604641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18622738 ↔ P 167604641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 20. -/
theorem cell3_meet : iter 123 18622738 = iter 123 167604641 := by
  decide +kernel
/-- Cell 4 at j = 2020: u = 19 + 2020*32 = 64659, B = 37243666, arrivals 92/92. -/
theorem cell4_arrivals :
    iter 92 37243666 = 1 ∧ iter 92 335192993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37243666 ↔ P 335192993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1398215. -/
theorem cell4_meet : iter 19 37243666 = iter 19 335192993 := by
  decide +kernel
/-- Cell 5 at j = 2020: u = 3 + 2020*64 = 129283, B = 74467090, arrivals 142/139. -/
theorem cell5_arrivals :
    iter 142 74467090 = 1 ∧ iter 139 670203809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74467090 ↔ P 670203809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74467090 ≠ iter k 670203809 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2020: u = 99 + 2020*128 = 258659, B = 148987666, arrivals 170/113. -/
theorem cell6_arrivals :
    iter 170 148987666 = 1 ∧ iter 113 1340888993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148987666 ↔ P 1340888993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 148987666 ≠ iter k 1340888993 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2020: u = 35 + 2020*256 = 517155, B = 297881362, arrivals 179/179. -/
theorem cell7_arrivals :
    iter 179 297881362 = 1 ∧ iter 179 2680932257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297881362 ↔ P 2680932257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29821772. -/
theorem cell7_meet : iter 16 297881362 = iter 16 2680932257 := by
  decide +kernel
/-- Cell 8 at j = 2020: u = 419 + 2020*512 = 1034659, B = 595963666, arrivals 172/96. -/
theorem cell8_arrivals :
    iter 172 595963666 = 1 ∧ iter 96 5363672993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595963666 ↔ P 5363672993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 171, value 2. -/
theorem cell8_meet : iter 171 595963666 = iter 171 5363672993 := by
  decide +kernel
/-- Cell 9 at j = 2020: u = 675 + 2020*1024 = 2069155, B = 1191833362, arrivals 116/116. -/
theorem cell9_arrivals :
    iter 116 1191833362 = 1 ∧ iter 116 10726500257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191833362 ↔ P 10726500257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 10618013. -/
theorem cell9_meet : iter 29 1191833362 = iter 29 10726500257 := by
  decide +kernel
/-- Cell 10 at j = 2020: u = 163 + 2020*2048 = 4137123, B = 2382982930, arrivals 128/82. -/
theorem cell10_arrivals :
    iter 128 2382982930 = 1 ∧ iter 82 21446846369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2382982930 ↔ P 21446846369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 127, value 2. -/
theorem cell10_meet : iter 127 2382982930 = iter 127 21446846369 := by
  decide +kernel
/-- Cell 11 at j = 2020: u = 1187 + 2020*4096 = 8275107, B = 4766461714, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 4766461714 = 1 ∧ iter 137 42898155425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4766461714 ↔ P 42898155425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 60, value 31529. -/
theorem cell11_meet : iter 60 4766461714 = iter 60 42898155425 := by
  decide +kernel
/-- Cell 12 at j = 2020: u = 7331 + 2020*8192 = 16555171, B = 9535778578, arrivals 222/203. -/
theorem cell12_arrivals :
    iter 222 9535778578 = 1 ∧ iter 203 85822007201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9535778578 ↔ P 85822007201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9535778578 ≠ iter k 85822007201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2020: u = 3235 + 2020*16384 = 33098915, B = 19064975122, arrivals 177/204. -/
theorem cell13_arrivals :
    iter 177 19064975122 = 1 ∧ iter 204 171584776097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19064975122 ↔ P 171584776097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19064975122 ≠ iter k 171584776097 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2020: u = 11427 + 2020*32768 = 66202787, B = 38132805394, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 38132805394 = 1 ∧ iter 151 343195248545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38132805394 ↔ P 343195248545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 75, value 12271547. -/
theorem cell14_meet : iter 75 38132805394 = iter 75 343195248545 := by
  decide +kernel
/-- Cell 16 at j = 2020: u = 27811 + 2020*131072 = 264793251, B = 152520912658, arrivals 150/207. -/
theorem cell16_arrivals :
    iter 150 152520912658 = 1 ∧ iter 207 1372688213921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152520912658 ↔ P 1372688213921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 152520912658 ≠ iter k 1372688213921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2020: u = 224419 + 2020*262144 = 529755299, B = 305139052306, arrivals 189/227. -/
theorem cell17_arrivals :
    iter 189 305139052306 = 1 ∧ iter 227 2746251470753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305139052306 ↔ P 2746251470753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 226, value 2. -/
theorem cell17_meet : iter 226 305139052306 = iter 226 2746251470753 := by
  decide +kernel
/-- Cell 18 at j = 2020: u = 93347 + 2020*524288 = 1059155107, B = 610073341714, arrivals 125/182. -/
theorem cell18_arrivals :
    iter 125 610073341714 = 1 ∧ iter 182 5490660075425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610073341714 ↔ P 5490660075425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 610073341714 ≠ iter k 5490660075425 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2020: u = 409824419 + 2020*452984832 = 915439185059, B = 527292970594066, arrivals 160/241. -/
theorem cell28_arrivals :
    iter 160 527292970594066 = 1 ∧ iter 241 4745636735346593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527292970594066 ↔ P 4745636735346593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 527292970594066 ≠ iter k 4745636735346593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2020: [0, 5, 6, 12, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2327122 ≠ iter k 20944097 ∧
    iter k 74467090 ≠ iter k 670203809 ∧
    iter k 148987666 ≠ iter k 1340888993 ∧
    iter k 9535778578 ≠ iter k 85822007201 ∧
    iter k 19064975122 ≠ iter k 171584776097 ∧
    iter k 152520912658 ≠ iter k 1372688213921 ∧
    iter k 610073341714 ≠ iter k 5490660075425 ∧
    iter k 527292970594066 ≠ iter k 4745636735346593 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2020
