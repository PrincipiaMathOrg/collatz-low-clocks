set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1218.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1218, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1218 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1218.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1218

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










/-- Cell 0 at j = 1218: u = 0 + 1218*2 = 2436, B = 1403218, arrivals 260/176. -/
theorem cell0_arrivals :
    iter 260 1403218 = 1 ∧ iter 176 12628961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1403218 ↔ P 12628961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 259, value 2. -/
theorem cell0_meet : iter 259 1403218 = iter 259 12628961 := by
  decide +kernel
/-- Cell 1 at j = 1218: u = 1 + 1218*4 = 4873, B = 2806930, arrivals 112/88. -/
theorem cell1_arrivals :
    iter 112 2806930 = 1 ∧ iter 88 25262369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2806930 ↔ P 25262369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2806930 = iter 111 25262369 := by
  decide +kernel
/-- Cell 2 at j = 1218: u = 7 + 1218*8 = 9751, B = 5616658, arrivals 89/132. -/
theorem cell2_arrivals :
    iter 89 5616658 = 1 ∧ iter 132 50549921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5616658 ↔ P 50549921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5616658 ≠ iter k 50549921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1218: u = 11 + 1218*16 = 19499, B = 11231506, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 11231506 = 1 ∧ iter 106 101083553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11231506 ↔ P 101083553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 2134640. -/
theorem cell3_meet : iter 23 11231506 = iter 23 101083553 := by
  decide +kernel
/-- Cell 4 at j = 1218: u = 19 + 1218*32 = 38995, B = 22461202, arrivals 153/142. -/
theorem cell4_arrivals :
    iter 153 22461202 = 1 ∧ iter 142 202150817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22461202 ↔ P 202150817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22461202 ≠ iter k 202150817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1218: u = 3 + 1218*64 = 77955, B = 44902162, arrivals 70/70. -/
theorem cell5_arrivals :
    iter 70 44902162 = 1 ∧ iter 70 404119457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44902162 ↔ P 404119457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 45056. -/
theorem cell5_meet : iter 48 44902162 = iter 48 404119457 := by
  decide +kernel
/-- Cell 6 at j = 1218: u = 99 + 1218*128 = 156003, B = 89857810, arrivals 177/182. -/
theorem cell6_arrivals :
    iter 177 89857810 = 1 ∧ iter 182 808720289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89857810 ↔ P 808720289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 89857810 ≠ iter k 808720289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1218: u = 35 + 1218*256 = 311843, B = 179621650, arrivals 137/94. -/
theorem cell7_arrivals :
    iter 137 179621650 = 1 ∧ iter 94 1616594849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179621650 ↔ P 1616594849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 179621650 ≠ iter k 1616594849 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1218: u = 419 + 1218*512 = 624035, B = 359444242, arrivals 211/203. -/
theorem cell8_arrivals :
    iter 211 359444242 = 1 ∧ iter 203 3234998177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359444242 ↔ P 3234998177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 210, value 2. -/
theorem cell8_meet : iter 210 359444242 = iter 210 3234998177 := by
  decide +kernel
/-- Cell 9 at j = 1218: u = 675 + 1218*1024 = 1247907, B = 718794514, arrivals 185/185. -/
theorem cell9_arrivals :
    iter 185 718794514 = 1 ∧ iter 185 6469150625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718794514 ↔ P 6469150625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 64837685. -/
theorem cell9_meet : iter 32 718794514 = iter 32 6469150625 := by
  decide +kernel
/-- Cell 10 at j = 1218: u = 163 + 1218*2048 = 2494627, B = 1436905234, arrivals 270/186. -/
theorem cell10_arrivals :
    iter 270 1436905234 = 1 ∧ iter 186 12932147105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436905234 ↔ P 12932147105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 269, value 2. -/
theorem cell10_meet : iter 269 1436905234 = iter 269 12932147105 := by
  decide +kernel
/-- Cell 11 at j = 1218: u = 1187 + 1218*4096 = 4990115, B = 2874306322, arrivals 141/168. -/
theorem cell11_arrivals :
    iter 141 2874306322 = 1 ∧ iter 168 25868756897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2874306322 ↔ P 25868756897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2874306322 ≠ iter k 25868756897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1218: u = 7331 + 1218*8192 = 9985187, B = 5751467794, arrivals 169/169. -/
theorem cell12_arrivals :
    iter 169 5751467794 = 1 ∧ iter 169 51763210145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5751467794 ↔ P 51763210145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 39, value 109434746. -/
theorem cell12_meet : iter 39 5751467794 = iter 39 51763210145 := by
  decide +kernel
/-- Cell 13 at j = 1218: u = 3235 + 1218*16384 = 19958947, B = 11496353554, arrivals 170/100. -/
theorem cell13_arrivals :
    iter 170 11496353554 = 1 ∧ iter 100 103467181985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11496353554 ↔ P 103467181985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 11496353554 = iter 169 103467181985 := by
  decide +kernel
/-- Cell 14 at j = 1218: u = 11427 + 1218*32768 = 39922851, B = 22995562258, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 22995562258 = 1 ∧ iter 133 206960060321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22995562258 ↔ P 206960060321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 10950923. -/
theorem cell14_meet : iter 57 22995562258 = iter 57 206960060321 := by
  decide +kernel
/-- Cell 16 at j = 1218: u = 27811 + 1218*131072 = 159673507, B = 91971940114, arrivals 119/146. -/
theorem cell16_arrivals :
    iter 119 91971940114 = 1 ∧ iter 146 827747461025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91971940114 ↔ P 827747461025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 91971940114 ≠ iter k 827747461025 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1218: u = 224419 + 1218*262144 = 319515811, B = 184041107218, arrivals 104/204. -/
theorem cell17_arrivals :
    iter 104 184041107218 = 1 ∧ iter 204 1656369964961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184041107218 ↔ P 1656369964961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 184041107218 = iter 203 1656369964961 := by
  decide +kernel
/-- Cell 18 at j = 1218: u = 93347 + 1218*524288 = 638676131, B = 367877451538, arrivals 140/121. -/
theorem cell18_arrivals :
    iter 140 367877451538 = 1 ∧ iter 121 3310897063841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367877451538 ↔ P 3310897063841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 367877451538 ≠ iter k 3310897063841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1218: u = 409824419 + 1218*452984832 = 552145349795, B = 318035721482002, arrivals 161/194. -/
theorem cell28_arrivals :
    iter 161 318035721482002 = 1 ∧ iter 194 2862321493338017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318035721482002 ↔ P 2862321493338017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 318035721482002 ≠ iter k 2862321493338017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1218: [2, 4, 6, 7, 11, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5616658 ≠ iter k 50549921 ∧
    iter k 22461202 ≠ iter k 202150817 ∧
    iter k 89857810 ≠ iter k 808720289 ∧
    iter k 179621650 ≠ iter k 1616594849 ∧
    iter k 2874306322 ≠ iter k 25868756897 ∧
    iter k 91971940114 ≠ iter k 827747461025 ∧
    iter k 367877451538 ≠ iter k 3310897063841 ∧
    iter k 318035721482002 ≠ iter k 2862321493338017 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1218
