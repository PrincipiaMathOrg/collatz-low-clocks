set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1426.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1426, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1426 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1426.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1426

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










/-- Cell 0 at j = 1426: u = 0 + 1426*2 = 2852, B = 1642834, arrivals 173/97. -/
theorem cell0_arrivals :
    iter 173 1642834 = 1 ∧ iter 97 14785505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1642834 ↔ P 14785505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 1642834 = iter 172 14785505 := by
  decide +kernel
/-- Cell 1 at j = 1426: u = 1 + 1426*4 = 5705, B = 3286162, arrivals 136/112. -/
theorem cell1_arrivals :
    iter 136 3286162 = 1 ∧ iter 112 29575457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3286162 ↔ P 29575457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3286162 = iter 135 29575457 := by
  decide +kernel
/-- Cell 2 at j = 1426: u = 7 + 1426*8 = 11415, B = 6575122, arrivals 110/102. -/
theorem cell2_arrivals :
    iter 110 6575122 = 1 ∧ iter 102 59176097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6575122 ↔ P 59176097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 6575122 = iter 109 59176097 := by
  decide +kernel
/-- Cell 3 at j = 1426: u = 11 + 1426*16 = 22827, B = 13148434, arrivals 130/103. -/
theorem cell3_arrivals :
    iter 130 13148434 = 1 ∧ iter 103 118335905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13148434 ↔ P 118335905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13148434 ≠ iter k 118335905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1426: u = 19 + 1426*32 = 45651, B = 26295058, arrivals 66/131. -/
theorem cell4_arrivals :
    iter 66 26295058 = 1 ∧ iter 131 236655521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26295058 ↔ P 236655521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26295058 ≠ iter k 236655521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1426: u = 3 + 1426*64 = 91267, B = 52569874, arrivals 102/121. -/
theorem cell5_arrivals :
    iter 102 52569874 = 1 ∧ iter 121 473128865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52569874 ↔ P 473128865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52569874 ≠ iter k 473128865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1426: u = 99 + 1426*128 = 182627, B = 105193234, arrivals 141/68. -/
theorem cell6_arrivals :
    iter 141 105193234 = 1 ∧ iter 68 946739105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105193234 ↔ P 946739105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 105193234 ≠ iter k 946739105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1426: u = 35 + 1426*256 = 365091, B = 210292498, arrivals 104/134. -/
theorem cell7_arrivals :
    iter 104 210292498 = 1 ∧ iter 134 1892632481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210292498 ↔ P 1892632481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 210292498 = iter 133 1892632481 := by
  decide +kernel
/-- Cell 8 at j = 1426: u = 419 + 1426*512 = 730531, B = 420785938, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 420785938 = 1 ∧ iter 173 3787073441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420785938 ↔ P 3787073441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 71087807. -/
theorem cell8_meet : iter 20 420785938 = iter 20 3787073441 := by
  decide +kernel
/-- Cell 9 at j = 1426: u = 675 + 1426*1024 = 1460899, B = 841477906, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 841477906 = 1 ∧ iter 136 7573301153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841477906 ↔ P 7573301153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 26654951. -/
theorem cell9_meet : iter 24 841477906 = iter 24 7573301153 := by
  decide +kernel
/-- Cell 10 at j = 1426: u = 163 + 1426*2048 = 2920611, B = 1682272018, arrivals 118/137. -/
theorem cell10_arrivals :
    iter 118 1682272018 = 1 ∧ iter 137 15140448161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1682272018 ↔ P 15140448161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1682272018 ≠ iter k 15140448161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1426: u = 1187 + 1426*4096 = 5842083, B = 3365039890, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 3365039890 = 1 ∧ iter 108 30285359009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3365039890 ↔ P 30285359009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 31691. -/
theorem cell11_meet : iter 69 3365039890 = iter 69 30285359009 := by
  decide +kernel
/-- Cell 12 at j = 1426: u = 7331 + 1426*8192 = 11689123, B = 6732934930, arrivals 139/212. -/
theorem cell12_arrivals :
    iter 139 6732934930 = 1 ∧ iter 212 60596414369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6732934930 ↔ P 60596414369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6732934930 ≠ iter k 60596414369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1426: u = 3235 + 1426*16384 = 23366819, B = 13459287826, arrivals 140/167. -/
theorem cell13_arrivals :
    iter 140 13459287826 = 1 ∧ iter 167 121133590433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13459287826 ↔ P 121133590433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13459287826 ≠ iter k 121133590433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1426: u = 11427 + 1426*32768 = 46738595, B = 26921430802, arrivals 111/179. -/
theorem cell14_arrivals :
    iter 111 26921430802 = 1 ∧ iter 179 242292877217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26921430802 ↔ P 242292877217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 26921430802 = iter 178 242292877217 := by
  decide +kernel
/-- Cell 16 at j = 1426: u = 27811 + 1426*131072 = 186936483, B = 107675414290, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 107675414290 = 1 ∧ iter 113 969078728609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107675414290 ↔ P 969078728609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 119909684. -/
theorem cell16_meet : iter 32 107675414290 = iter 32 969078728609 := by
  decide +kernel
/-- Cell 17 at j = 1426: u = 224419 + 1426*262144 = 374041763, B = 215448055570, arrivals 87/117. -/
theorem cell17_arrivals :
    iter 87 215448055570 = 1 ∧ iter 117 1939032500129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215448055570 ↔ P 1939032500129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 2. -/
theorem cell17_meet : iter 116 215448055570 = iter 116 1939032500129 := by
  decide +kernel
/-- Cell 18 at j = 1426: u = 93347 + 1426*524288 = 747728035, B = 430691348242, arrivals 129/313. -/
theorem cell18_arrivals :
    iter 129 430691348242 = 1 ∧ iter 313 3876222134177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430691348242 ↔ P 3876222134177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 312, value 2. -/
theorem cell18_meet : iter 312 430691348242 = iter 312 3876222134177 := by
  decide +kernel
/-- Cell 28 at j = 1426: u = 409824419 + 1426*452984832 = 646366194851, B = 372306928234258, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 372306928234258 = 1 ∧ iter 150 3350762354108321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 372306928234258 ↔ P 3350762354108321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 10376931233. -/
theorem cell28_meet : iter 50 372306928234258 = iter 50 3350762354108321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1426: [3, 4, 5, 6, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13148434 ≠ iter k 118335905 ∧
    iter k 26295058 ≠ iter k 236655521 ∧
    iter k 52569874 ≠ iter k 473128865 ∧
    iter k 105193234 ≠ iter k 946739105 ∧
    iter k 1682272018 ≠ iter k 15140448161 ∧
    iter k 6732934930 ≠ iter k 60596414369 ∧
    iter k 13459287826 ≠ iter k 121133590433 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1426
