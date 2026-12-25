set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1707.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1707, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1707 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1707.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1707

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










/-- Cell 0 at j = 1707: u = 0 + 1707*2 = 3414, B = 1966546, arrivals 205/159. -/
theorem cell0_arrivals :
    iter 205 1966546 = 1 ∧ iter 159 17698913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1966546 ↔ P 17698913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 204, value 2. -/
theorem cell0_meet : iter 204 1966546 = iter 204 17698913 := by
  decide +kernel
/-- Cell 1 at j = 1707: u = 1 + 1707*4 = 6829, B = 3933586, arrivals 84/98. -/
theorem cell1_arrivals :
    iter 84 3933586 = 1 ∧ iter 98 35402273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3933586 ↔ P 35402273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 3933586 = iter 97 35402273 := by
  decide +kernel
/-- Cell 2 at j = 1707: u = 7 + 1707*8 = 13663, B = 7869970, arrivals 85/169. -/
theorem cell2_arrivals :
    iter 85 7869970 = 1 ∧ iter 169 70829729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7869970 ↔ P 70829729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 7869970 = iter 168 70829729 := by
  decide +kernel
/-- Cell 3 at j = 1707: u = 11 + 1707*16 = 27323, B = 15738130, arrivals 189/189. -/
theorem cell3_arrivals :
    iter 189 15738130 = 1 ∧ iter 189 141643169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15738130 ↔ P 141643169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 114, value 290. -/
theorem cell3_meet : iter 114 15738130 = iter 114 141643169 := by
  decide +kernel
/-- Cell 4 at j = 1707: u = 19 + 1707*32 = 54643, B = 31474450, arrivals 190/125. -/
theorem cell4_arrivals :
    iter 190 31474450 = 1 ∧ iter 125 283270049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31474450 ↔ P 283270049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31474450 ≠ iter k 283270049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1707: u = 3 + 1707*64 = 109251, B = 62928658, arrivals 164/164. -/
theorem cell5_arrivals :
    iter 164 62928658 = 1 ∧ iter 164 566357921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62928658 ↔ P 566357921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 182. -/
theorem cell5_meet : iter 104 62928658 = iter 104 566357921 := by
  decide +kernel
/-- Cell 6 at j = 1707: u = 99 + 1707*128 = 218595, B = 125910802, arrivals 108/81. -/
theorem cell6_arrivals :
    iter 108 125910802 = 1 ∧ iter 81 1133197217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125910802 ↔ P 1133197217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125910802 ≠ iter k 1133197217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1707: u = 35 + 1707*256 = 437027, B = 251727634, arrivals 166/166. -/
theorem cell7_arrivals :
    iter 166 251727634 = 1 ∧ iter 166 2265548705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251727634 ↔ P 2265548705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 127581014. -/
theorem cell7_meet : iter 20 251727634 = iter 20 2265548705 := by
  decide +kernel
/-- Cell 8 at j = 1707: u = 419 + 1707*512 = 874403, B = 503656210, arrivals 110/129. -/
theorem cell8_arrivals :
    iter 110 503656210 = 1 ∧ iter 129 4532905889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503656210 ↔ P 4532905889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 503656210 ≠ iter k 4532905889 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1707: u = 675 + 1707*1024 = 1748643, B = 1007218450, arrivals 195/84. -/
theorem cell9_arrivals :
    iter 195 1007218450 = 1 ∧ iter 84 9064966049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007218450 ↔ P 9064966049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1007218450 ≠ iter k 9064966049 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1707: u = 163 + 1707*2048 = 3496099, B = 2013753106, arrivals 234/234. -/
theorem cell10_arrivals :
    iter 234 2013753106 = 1 ∧ iter 234 18123777953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2013753106 ↔ P 18123777953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 71, value 3456254. -/
theorem cell10_meet : iter 71 2013753106 = iter 71 18123777953 := by
  decide +kernel
/-- Cell 11 at j = 1707: u = 1187 + 1707*4096 = 6993059, B = 4028002066, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 4028002066 = 1 ∧ iter 143 36252018593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4028002066 ↔ P 36252018593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 1024202. -/
theorem cell11_meet : iter 69 4028002066 = iter 69 36252018593 := by
  decide +kernel
/-- Cell 12 at j = 1707: u = 7331 + 1707*8192 = 13991075, B = 8058859282, arrivals 179/179. -/
theorem cell12_arrivals :
    iter 179 8058859282 = 1 ∧ iter 179 72529733537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8058859282 ↔ P 72529733537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 314. -/
theorem cell12_meet : iter 153 8058859282 = iter 153 72529733537 := by
  decide +kernel
/-- Cell 13 at j = 1707: u = 3235 + 1707*16384 = 27970723, B = 16111136530, arrivals 115/115. -/
theorem cell13_arrivals :
    iter 115 16111136530 = 1 ∧ iter 115 145000228769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16111136530 ↔ P 145000228769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 43, value 172434926. -/
theorem cell13_meet : iter 43 16111136530 = iter 43 145000228769 := by
  decide +kernel
/-- Cell 14 at j = 1707: u = 11427 + 1707*32768 = 55946403, B = 32225128210, arrivals 135/195. -/
theorem cell14_arrivals :
    iter 135 32225128210 = 1 ∧ iter 195 290026153889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32225128210 ↔ P 290026153889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 32225128210 = iter 194 290026153889 := by
  decide +kernel
/-- Cell 16 at j = 1707: u = 27811 + 1707*131072 = 223767715, B = 128890203922, arrivals 145/129. -/
theorem cell16_arrivals :
    iter 145 128890203922 = 1 ∧ iter 129 1160011835297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128890203922 ↔ P 1160011835297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 128890203922 = iter 144 1160011835297 := by
  decide +kernel
/-- Cell 17 at j = 1707: u = 224419 + 1707*262144 = 447704227, B = 257877634834, arrivals 119/233. -/
theorem cell17_arrivals :
    iter 119 257877634834 = 1 ∧ iter 233 2320898713505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257877634834 ↔ P 2320898713505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 232, value 2. -/
theorem cell17_meet : iter 232 257877634834 = iter 232 2320898713505 := by
  decide +kernel
/-- Cell 18 at j = 1707: u = 93347 + 1707*524288 = 895052963, B = 515550506770, arrivals 120/261. -/
theorem cell18_arrivals :
    iter 120 515550506770 = 1 ∧ iter 261 4639954560929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515550506770 ↔ P 4639954560929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 515550506770 ≠ iter k 4639954560929 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1707: u = 409824419 + 1707*452984832 = 773654932643, B = 445625241202450, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 445625241202450 = 1 ∧ iter 247 4010627170822049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445625241202450 ↔ P 4010627170822049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 68, value 8393275586. -/
theorem cell28_meet : iter 68 445625241202450 = iter 68 4010627170822049 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1707: [4, 6, 8, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31474450 ≠ iter k 283270049 ∧
    iter k 125910802 ≠ iter k 1133197217 ∧
    iter k 503656210 ≠ iter k 4532905889 ∧
    iter k 1007218450 ≠ iter k 9064966049 ∧
    iter k 515550506770 ≠ iter k 4639954560929 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1707
