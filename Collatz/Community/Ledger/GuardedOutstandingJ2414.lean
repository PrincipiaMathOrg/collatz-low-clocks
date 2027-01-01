set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2414.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2414, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2414 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2414.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2414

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










/-- Cell 0 at j = 2414: u = 0 + 2414*2 = 4828, B = 2781010, arrivals 299/139. -/
theorem cell0_arrivals :
    iter 299 2781010 = 1 ∧ iter 139 25029089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2781010 ↔ P 25029089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 298, value 2. -/
theorem cell0_meet : iter 298 2781010 = iter 298 25029089 := by
  decide +kernel
/-- Cell 1 at j = 2414: u = 1 + 2414*4 = 9657, B = 5562514, arrivals 75/94. -/
theorem cell1_arrivals :
    iter 75 5562514 = 1 ∧ iter 94 50062625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5562514 ↔ P 50062625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5562514 ≠ iter k 50062625 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2414: u = 7 + 2414*8 = 19319, B = 11127826, arrivals 95/160. -/
theorem cell2_arrivals :
    iter 95 11127826 = 1 ∧ iter 160 100150433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11127826 ↔ P 100150433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11127826 ≠ iter k 100150433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2414: u = 11 + 2414*16 = 38635, B = 22253842, arrivals 80/153. -/
theorem cell3_arrivals :
    iter 80 22253842 = 1 ∧ iter 153 200284577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22253842 ↔ P 200284577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22253842 ≠ iter k 200284577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2414: u = 19 + 2414*32 = 77267, B = 44505874, arrivals 154/162. -/
theorem cell4_arrivals :
    iter 154 44505874 = 1 ∧ iter 162 400552865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44505874 ↔ P 400552865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 44505874 = iter 161 400552865 := by
  decide +kernel
/-- Cell 5 at j = 2414: u = 3 + 2414*64 = 154499, B = 88991506, arrivals 136/196. -/
theorem cell5_arrivals :
    iter 136 88991506 = 1 ∧ iter 196 800923553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88991506 ↔ P 800923553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 195, value 2. -/
theorem cell5_meet : iter 195 88991506 = iter 195 800923553 := by
  decide +kernel
/-- Cell 6 at j = 2414: u = 99 + 2414*128 = 309091, B = 178036498, arrivals 83/145. -/
theorem cell6_arrivals :
    iter 83 178036498 = 1 ∧ iter 145 1602328481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178036498 ↔ P 1602328481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 178036498 = iter 144 1602328481 := by
  decide +kernel
/-- Cell 7 at j = 2414: u = 35 + 2414*256 = 618019, B = 355979026, arrivals 84/119. -/
theorem cell7_arrivals :
    iter 84 355979026 = 1 ∧ iter 119 3203811233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355979026 ↔ P 3203811233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 355979026 ≠ iter k 3203811233 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2414: u = 419 + 2414*512 = 1236387, B = 712158994, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 712158994 = 1 ∧ iter 101 6409430945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712158994 ↔ P 6409430945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 80208353. -/
theorem cell8_meet : iter 19 712158994 = iter 19 6409430945 := by
  decide +kernel
/-- Cell 9 at j = 2414: u = 675 + 2414*1024 = 2472611, B = 1424224018, arrivals 148/167. -/
theorem cell9_arrivals :
    iter 148 1424224018 = 1 ∧ iter 167 12818016161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1424224018 ↔ P 12818016161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1424224018 ≠ iter k 12818016161 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2414: u = 163 + 2414*2048 = 4944035, B = 2847764242, arrivals 84/141. -/
theorem cell10_arrivals :
    iter 84 2847764242 = 1 ∧ iter 141 25629878177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2847764242 ↔ P 25629878177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2847764242 ≠ iter k 25629878177 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2414: u = 1187 + 2414*4096 = 9888931, B = 5696024338, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 5696024338 = 1 ∧ iter 150 51264219041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5696024338 ↔ P 51264219041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 76, value 101837. -/
theorem cell11_meet : iter 76 5696024338 = iter 76 51264219041 := by
  decide +kernel
/-- Cell 12 at j = 2414: u = 7331 + 2414*8192 = 19782819, B = 11394903826, arrivals 89/89. -/
theorem cell12_arrivals :
    iter 89 11394903826 = 1 ∧ iter 89 102554134433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11394903826 ↔ P 102554134433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 2540789. -/
theorem cell12_meet : iter 47 11394903826 = iter 47 102554134433 := by
  decide +kernel
/-- Cell 13 at j = 2414: u = 3235 + 2414*16384 = 39554211, B = 22783225618, arrivals 228/190. -/
theorem cell13_arrivals :
    iter 228 22783225618 = 1 ∧ iter 190 205049030561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22783225618 ↔ P 205049030561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 227, value 2. -/
theorem cell13_meet : iter 227 22783225618 = iter 227 205049030561 := by
  decide +kernel
/-- Cell 14 at j = 2414: u = 11427 + 2414*32768 = 79113379, B = 45569306386, arrivals 107/210. -/
theorem cell14_arrivals :
    iter 107 45569306386 = 1 ∧ iter 210 410123757473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45569306386 ↔ P 410123757473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 45569306386 ≠ iter k 410123757473 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2414: u = 27811 + 2414*131072 = 316435619, B = 182266916626, arrivals 147/155. -/
theorem cell16_arrivals :
    iter 147 182266916626 = 1 ∧ iter 155 1640402249633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182266916626 ↔ P 1640402249633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 182266916626 = iter 154 1640402249633 := by
  decide +kernel
/-- Cell 17 at j = 2414: u = 224419 + 2414*262144 = 633040035, B = 364631060242, arrivals 91/213. -/
theorem cell17_arrivals :
    iter 91 364631060242 = 1 ∧ iter 213 3281679542177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364631060242 ↔ P 3281679542177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 364631060242 = iter 212 3281679542177 := by
  decide +kernel
/-- Cell 18 at j = 2414: u = 93347 + 2414*524288 = 1265724579, B = 729057357586, arrivals 111/233. -/
theorem cell18_arrivals :
    iter 111 729057357586 = 1 ∧ iter 233 6561516218273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729057357586 ↔ P 6561516218273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 232, value 2. -/
theorem cell18_meet : iter 232 729057357586 = iter 232 6561516218273 := by
  decide +kernel
/-- Cell 28 at j = 2414: u = 409824419 + 2414*452984832 = 1093915208867, B = 630095160307474, arrivals 200/246. -/
theorem cell28_arrivals :
    iter 200 630095160307474 = 1 ∧ iter 246 5670856442767265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630095160307474 ↔ P 5670856442767265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 245, value 2. -/
theorem cell28_meet : iter 245 630095160307474 = iter 245 5670856442767265 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2414: [1, 2, 3, 7, 9, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5562514 ≠ iter k 50062625 ∧
    iter k 11127826 ≠ iter k 100150433 ∧
    iter k 22253842 ≠ iter k 200284577 ∧
    iter k 355979026 ≠ iter k 3203811233 ∧
    iter k 1424224018 ≠ iter k 12818016161 ∧
    iter k 2847764242 ≠ iter k 25629878177 ∧
    iter k 45569306386 ≠ iter k 410123757473 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2414
