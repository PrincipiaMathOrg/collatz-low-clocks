set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2282.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2282, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2282 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2282.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2282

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










/-- Cell 0 at j = 2282: u = 0 + 2282*2 = 4564, B = 2628946, arrivals 115/161. -/
theorem cell0_arrivals :
    iter 115 2628946 = 1 ∧ iter 161 23660513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2628946 ↔ P 23660513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2628946 = iter 160 23660513 := by
  decide +kernel
/-- Cell 1 at j = 2282: u = 1 + 2282*4 = 9129, B = 5258386, arrivals 86/200. -/
theorem cell1_arrivals :
    iter 86 5258386 = 1 ∧ iter 200 47325473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5258386 ↔ P 47325473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 199, value 2. -/
theorem cell1_meet : iter 199 5258386 = iter 199 47325473 := by
  decide +kernel
/-- Cell 2 at j = 2282: u = 7 + 2282*8 = 18263, B = 10519570, arrivals 98/190. -/
theorem cell2_arrivals :
    iter 98 10519570 = 1 ∧ iter 190 94676129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10519570 ↔ P 94676129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 10519570 = iter 189 94676129 := by
  decide +kernel
/-- Cell 3 at j = 2282: u = 11 + 2282*16 = 36523, B = 21037330, arrivals 210/134. -/
theorem cell3_arrivals :
    iter 210 21037330 = 1 ∧ iter 134 189335969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21037330 ↔ P 189335969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 209, value 2. -/
theorem cell3_meet : iter 209 21037330 = iter 209 189335969 := by
  decide +kernel
/-- Cell 4 at j = 2282: u = 19 + 2282*32 = 73043, B = 42072850, arrivals 100/103. -/
theorem cell4_arrivals :
    iter 100 42072850 = 1 ∧ iter 103 378655649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42072850 ↔ P 378655649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 42072850 ≠ iter k 378655649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2282: u = 3 + 2282*64 = 146051, B = 84125458, arrivals 139/220. -/
theorem cell5_arrivals :
    iter 139 84125458 = 1 ∧ iter 220 757129121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84125458 ↔ P 757129121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 84125458 ≠ iter k 757129121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2282: u = 99 + 2282*128 = 292195, B = 168304402, arrivals 121/121. -/
theorem cell6_arrivals :
    iter 121 168304402 = 1 ∧ iter 121 1514739617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168304402 ↔ P 1514739617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 21325079. -/
theorem cell6_meet : iter 22 168304402 = iter 22 1514739617 := by
  decide +kernel
/-- Cell 7 at j = 2282: u = 35 + 2282*256 = 584227, B = 336514834, arrivals 149/149. -/
theorem cell7_arrivals :
    iter 149 336514834 = 1 ∧ iter 149 3028633505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 336514834 ↔ P 3028633505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 50, value 9380. -/
theorem cell7_meet : iter 50 336514834 = iter 50 3028633505 := by
  decide +kernel
/-- Cell 8 at j = 2282: u = 419 + 2282*512 = 1168803, B = 673230610, arrivals 142/142. -/
theorem cell8_arrivals :
    iter 142 673230610 = 1 ∧ iter 142 6059075489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673230610 ↔ P 6059075489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 170603921. -/
theorem cell8_meet : iter 21 673230610 = iter 21 6059075489 := by
  decide +kernel
/-- Cell 9 at j = 2282: u = 675 + 2282*1024 = 2337443, B = 1346367250, arrivals 140/151. -/
theorem cell9_arrivals :
    iter 140 1346367250 = 1 ∧ iter 151 12117305249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1346367250 ↔ P 12117305249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1346367250 ≠ iter k 12117305249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2282: u = 163 + 2282*2048 = 4673699, B = 2692050706, arrivals 125/217. -/
theorem cell10_arrivals :
    iter 125 2692050706 = 1 ∧ iter 217 24228456353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2692050706 ↔ P 24228456353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 216, value 2. -/
theorem cell10_meet : iter 216 2692050706 = iter 216 24228456353 := by
  decide +kernel
/-- Cell 11 at j = 2282: u = 1187 + 2282*4096 = 9348259, B = 5384597266, arrivals 218/180. -/
theorem cell11_arrivals :
    iter 218 5384597266 = 1 ∧ iter 180 48461375393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5384597266 ↔ P 48461375393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 217, value 2. -/
theorem cell11_meet : iter 217 5384597266 = iter 217 48461375393 := by
  decide +kernel
/-- Cell 12 at j = 2282: u = 7331 + 2282*8192 = 18701475, B = 10772049682, arrivals 200/238. -/
theorem cell12_arrivals :
    iter 200 10772049682 = 1 ∧ iter 238 96948447137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10772049682 ↔ P 96948447137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 237, value 2. -/
theorem cell12_meet : iter 237 10772049682 = iter 237 96948447137 := by
  decide +kernel
/-- Cell 13 at j = 2282: u = 3235 + 2282*16384 = 37391523, B = 21537517330, arrivals 128/201. -/
theorem cell13_arrivals :
    iter 128 21537517330 = 1 ∧ iter 201 193837655969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21537517330 ↔ P 193837655969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21537517330 ≠ iter k 193837655969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2282: u = 11427 + 2282*32768 = 74788003, B = 43077889810, arrivals 129/213. -/
theorem cell14_arrivals :
    iter 129 43077889810 = 1 ∧ iter 213 387701008289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43077889810 ↔ P 387701008289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 43077889810 = iter 212 387701008289 := by
  decide +kernel
/-- Cell 16 at j = 2282: u = 27811 + 2282*131072 = 299134115, B = 172301250322, arrivals 120/131. -/
theorem cell16_arrivals :
    iter 120 172301250322 = 1 ∧ iter 131 1550711252897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172301250322 ↔ P 1550711252897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 172301250322 ≠ iter k 1550711252897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2282: u = 224419 + 2282*262144 = 598437027, B = 344699727634, arrivals 159/167. -/
theorem cell17_arrivals :
    iter 159 344699727634 = 1 ∧ iter 167 3102297548705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344699727634 ↔ P 3102297548705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 166, value 2. -/
theorem cell17_meet : iter 166 344699727634 = iter 166 3102297548705 := by
  decide +kernel
/-- Cell 18 at j = 2282: u = 93347 + 2282*524288 = 1196518563, B = 689194692370, arrivals 117/168. -/
theorem cell18_arrivals :
    iter 117 689194692370 = 1 ∧ iter 168 6202752231329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 689194692370 ↔ P 6202752231329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 689194692370 ≠ iter k 6202752231329 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2282: u = 409824419 + 2282*452984832 = 1034121211043, B = 595653817560850, arrivals 173/238. -/
theorem cell28_arrivals :
    iter 173 595653817560850 = 1 ∧ iter 238 5360884358047649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595653817560850 ↔ P 5360884358047649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 595653817560850 ≠ iter k 5360884358047649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2282: [4, 5, 9, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 42072850 ≠ iter k 378655649 ∧
    iter k 84125458 ≠ iter k 757129121 ∧
    iter k 1346367250 ≠ iter k 12117305249 ∧
    iter k 21537517330 ≠ iter k 193837655969 ∧
    iter k 172301250322 ≠ iter k 1550711252897 ∧
    iter k 689194692370 ≠ iter k 6202752231329 ∧
    iter k 595653817560850 ≠ iter k 5360884358047649 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2282
