set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1005.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1005, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1005 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1005.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1005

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










/-- Cell 0 at j = 1005: u = 0 + 1005*2 = 2010, B = 1157842, arrivals 52/106. -/
theorem cell0_arrivals :
    iter 52 1157842 = 1 ∧ iter 106 10420577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157842 ↔ P 10420577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1157842 = iter 105 10420577 := by
  decide +kernel
/-- Cell 1 at j = 1005: u = 1 + 1005*4 = 4021, B = 2316178, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 2316178 = 1 ∧ iter 145 20845601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2316178 ↔ P 20845601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 1550. -/
theorem cell1_meet : iter 47 2316178 = iter 47 20845601 := by
  decide +kernel
/-- Cell 2 at j = 1005: u = 7 + 1005*8 = 8047, B = 4635154, arrivals 73/135. -/
theorem cell2_arrivals :
    iter 73 4635154 = 1 ∧ iter 135 41716385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4635154 ↔ P 41716385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 4635154 = iter 134 41716385 := by
  decide +kernel
/-- Cell 3 at j = 1005: u = 11 + 1005*16 = 16091, B = 9268498, arrivals 128/166. -/
theorem cell3_arrivals :
    iter 128 9268498 = 1 ∧ iter 166 83416481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9268498 ↔ P 83416481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 9268498 = iter 165 83416481 := by
  decide +kernel
/-- Cell 4 at j = 1005: u = 19 + 1005*32 = 32179, B = 18535186, arrivals 137/137. -/
theorem cell4_arrivals :
    iter 137 18535186 = 1 ∧ iter 137 166816673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18535186 ↔ P 166816673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 99191. -/
theorem cell4_meet : iter 44 18535186 = iter 44 166816673 := by
  decide +kernel
/-- Cell 5 at j = 1005: u = 3 + 1005*64 = 64323, B = 37050130, arrivals 138/168. -/
theorem cell5_arrivals :
    iter 138 37050130 = 1 ∧ iter 168 333451169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37050130 ↔ P 333451169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 167, value 2. -/
theorem cell5_meet : iter 167 37050130 = iter 167 333451169 := by
  decide +kernel
/-- Cell 6 at j = 1005: u = 99 + 1005*128 = 128739, B = 74153746, arrivals 131/131. -/
theorem cell6_arrivals :
    iter 131 74153746 = 1 ∧ iter 131 667383713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74153746 ↔ P 667383713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 10570142. -/
theorem cell6_meet : iter 25 74153746 = iter 25 667383713 := by
  decide +kernel
/-- Cell 7 at j = 1005: u = 35 + 1005*256 = 257315, B = 148213522, arrivals 132/94. -/
theorem cell7_arrivals :
    iter 132 148213522 = 1 ∧ iter 94 1333921697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148213522 ↔ P 1333921697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 148213522 = iter 131 1333921697 := by
  decide +kernel
/-- Cell 8 at j = 1005: u = 419 + 1005*512 = 514979, B = 296627986, arrivals 217/141. -/
theorem cell8_arrivals :
    iter 217 296627986 = 1 ∧ iter 141 2669651873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296627986 ↔ P 2669651873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 216, value 2. -/
theorem cell8_meet : iter 216 296627986 = iter 216 2669651873 := by
  decide +kernel
/-- Cell 9 at j = 1005: u = 675 + 1005*1024 = 1029795, B = 593162002, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 593162002 = 1 ∧ iter 172 5338458017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593162002 ↔ P 5338458017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 182. -/
theorem cell9_meet : iter 112 593162002 = iter 112 5338458017 := by
  decide +kernel
/-- Cell 10 at j = 1005: u = 163 + 1005*2048 = 2058403, B = 1185640210, arrivals 116/211. -/
theorem cell10_arrivals :
    iter 116 1185640210 = 1 ∧ iter 211 10670761889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1185640210 ↔ P 10670761889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1185640210 ≠ iter k 10670761889 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1005: u = 1187 + 1005*4096 = 4117667, B = 2371776274, arrivals 239/155. -/
theorem cell11_arrivals :
    iter 239 2371776274 = 1 ∧ iter 155 21345986465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2371776274 ↔ P 21345986465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 2371776274 = iter 238 21345986465 := by
  decide +kernel
/-- Cell 12 at j = 1005: u = 7331 + 1005*8192 = 8240291, B = 4746407698, arrivals 83/221. -/
theorem cell12_arrivals :
    iter 83 4746407698 = 1 ∧ iter 221 42717669281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4746407698 ↔ P 42717669281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 4746407698 = iter 220 42717669281 := by
  decide +kernel
/-- Cell 13 at j = 1005: u = 3235 + 1005*16384 = 16469155, B = 9486233362, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 9486233362 = 1 ∧ iter 165 85376100257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9486233362 ↔ P 85376100257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 173. -/
theorem cell13_meet : iter 143 9486233362 = iter 143 85376100257 := by
  decide +kernel
/-- Cell 14 at j = 1005: u = 11427 + 1005*32768 = 32943267, B = 18975321874, arrivals 101/204. -/
theorem cell14_arrivals :
    iter 101 18975321874 = 1 ∧ iter 204 170777896865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18975321874 ↔ P 170777896865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18975321874 ≠ iter k 170777896865 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1005: u = 27811 + 1005*131072 = 131755171, B = 75890978578, arrivals 122/122. -/
theorem cell16_arrivals :
    iter 122 75890978578 = 1 ∧ iter 122 683018807201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75890978578 ↔ P 683018807201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 61, value 752933. -/
theorem cell16_meet : iter 61 75890978578 = iter 61 683018807201 := by
  decide +kernel
/-- Cell 17 at j = 1005: u = 224419 + 1005*262144 = 263679139, B = 151879184146, arrivals 153/283. -/
theorem cell17_arrivals :
    iter 153 151879184146 = 1 ∧ iter 283 1366912657313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151879184146 ↔ P 1366912657313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 151879184146 = iter 282 1366912657313 := by
  decide +kernel
/-- Cell 18 at j = 1005: u = 93347 + 1005*524288 = 527002787, B = 303553605394, arrivals 105/143. -/
theorem cell18_arrivals :
    iter 105 303553605394 = 1 ∧ iter 143 2731982448545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303553605394 ↔ P 2731982448545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 303553605394 = iter 142 2731982448545 := by
  decide +kernel
/-- Cell 28 at j = 1005: u = 409824419 + 1005*452984832 = 455659580579, B = 262459918413586, arrivals 213/227. -/
theorem cell28_arrivals :
    iter 213 262459918413586 = 1 ∧ iter 227 2362139265722273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262459918413586 ↔ P 2362139265722273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 262459918413586 = iter 226 2362139265722273 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1005: [10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1185640210 ≠ iter k 10670761889 ∧
    iter k 18975321874 ≠ iter k 170777896865 :=
  ⟨cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1005
