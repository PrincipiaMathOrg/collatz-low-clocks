set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2619.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2619, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2619 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2619.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2619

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










/-- Cell 0 at j = 2619: u = 0 + 2619*2 = 5238, B = 3017170, arrivals 63/185. -/
theorem cell0_arrivals :
    iter 63 3017170 = 1 ∧ iter 185 27154529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3017170 ↔ P 27154529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 184, value 2. -/
theorem cell0_meet : iter 184 3017170 = iter 184 27154529 := by
  decide +kernel
/-- Cell 1 at j = 2619: u = 1 + 2619*4 = 10477, B = 6034834, arrivals 64/94. -/
theorem cell1_arrivals :
    iter 64 6034834 = 1 ∧ iter 94 54313505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6034834 ↔ P 54313505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 6034834 = iter 93 54313505 := by
  decide +kernel
/-- Cell 2 at j = 2619: u = 7 + 2619*8 = 20959, B = 12072466, arrivals 111/111. -/
theorem cell2_arrivals :
    iter 111 12072466 = 1 ∧ iter 111 108652193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12072466 ↔ P 108652193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 73, value 46622. -/
theorem cell2_meet : iter 73 12072466 = iter 73 108652193 := by
  decide +kernel
/-- Cell 3 at j = 2619: u = 11 + 2619*16 = 41915, B = 24143122, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 24143122 = 1 ∧ iter 115 217288097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24143122 ↔ P 217288097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 74, value 139853. -/
theorem cell3_meet : iter 74 24143122 = iter 74 217288097 := by
  decide +kernel
/-- Cell 4 at j = 2619: u = 19 + 2619*32 = 83827, B = 48284434, arrivals 94/292. -/
theorem cell4_arrivals :
    iter 94 48284434 = 1 ∧ iter 292 434559905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48284434 ↔ P 434559905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 291, value 2. -/
theorem cell4_meet : iter 291 48284434 = iter 291 434559905 := by
  decide +kernel
/-- Cell 5 at j = 2619: u = 3 + 2619*64 = 167619, B = 96548626, arrivals 117/179. -/
theorem cell5_arrivals :
    iter 117 96548626 = 1 ∧ iter 179 868937633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96548626 ↔ P 868937633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 96548626 = iter 178 868937633 := by
  decide +kernel
/-- Cell 6 at j = 2619: u = 99 + 2619*128 = 335331, B = 193150738, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 193150738 = 1 ∧ iter 118 1738356641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193150738 ↔ P 1738356641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 238417445. -/
theorem cell6_meet : iter 52 193150738 = iter 52 1738356641 := by
  decide +kernel
/-- Cell 7 at j = 2619: u = 35 + 2619*256 = 670499, B = 386207506, arrivals 108/154. -/
theorem cell7_arrivals :
    iter 108 386207506 = 1 ∧ iter 154 3475867553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386207506 ↔ P 3475867553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 386207506 = iter 153 3475867553 := by
  decide +kernel
/-- Cell 8 at j = 2619: u = 419 + 2619*512 = 1341347, B = 772615954, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 772615954 = 1 ∧ iter 101 6953543585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772615954 ↔ P 6953543585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 78, value 1154. -/
theorem cell8_meet : iter 78 772615954 = iter 78 6953543585 := by
  decide +kernel
/-- Cell 9 at j = 2619: u = 675 + 2619*1024 = 2682531, B = 1545137938, arrivals 183/156. -/
theorem cell9_arrivals :
    iter 183 1545137938 = 1 ∧ iter 156 13906241441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1545137938 ↔ P 13906241441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1545137938 ≠ iter k 13906241441 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2619: u = 163 + 2619*2048 = 5363875, B = 3089592082, arrivals 100/157. -/
theorem cell10_arrivals :
    iter 100 3089592082 = 1 ∧ iter 157 27806328737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3089592082 ↔ P 27806328737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3089592082 ≠ iter k 27806328737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2619: u = 1187 + 2619*4096 = 10728611, B = 6179680018, arrivals 120/185. -/
theorem cell11_arrivals :
    iter 120 6179680018 = 1 ∧ iter 185 55617120161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6179680018 ↔ P 55617120161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6179680018 ≠ iter k 55617120161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2619: u = 7331 + 2619*8192 = 21462179, B = 12362215186, arrivals 159/121. -/
theorem cell12_arrivals :
    iter 159 12362215186 = 1 ∧ iter 121 111259936673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12362215186 ↔ P 111259936673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 12362215186 = iter 158 111259936673 := by
  decide +kernel
/-- Cell 13 at j = 2619: u = 3235 + 2619*16384 = 42912931, B = 24717848338, arrivals 160/106. -/
theorem cell13_arrivals :
    iter 160 24717848338 = 1 ∧ iter 106 222460635041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24717848338 ↔ P 222460635041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 159, value 2. -/
theorem cell13_meet : iter 159 24717848338 = iter 159 222460635041 := by
  decide +kernel
/-- Cell 14 at j = 2619: u = 11427 + 2619*32768 = 85830819, B = 49438551826, arrivals 161/237. -/
theorem cell14_arrivals :
    iter 161 49438551826 = 1 ∧ iter 237 444946966433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49438551826 ↔ P 444946966433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 49438551826 = iter 236 444946966433 := by
  decide +kernel
/-- Cell 16 at j = 2619: u = 27811 + 2619*131072 = 343305379, B = 197743898386, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 197743898386 = 1 ∧ iter 163 1779695085473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197743898386 ↔ P 1779695085473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 391487834. -/
theorem cell16_meet : iter 28 197743898386 = iter 28 1779695085473 := by
  decide +kernel
/-- Cell 17 at j = 2619: u = 224419 + 2619*262144 = 686779555, B = 395585023762, arrivals 183/183. -/
theorem cell17_arrivals :
    iter 183 395585023762 = 1 ∧ iter 183 3560265213857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395585023762 ↔ P 3560265213857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 68, value 201170972. -/
theorem cell17_meet : iter 68 395585023762 = iter 68 3560265213857 := by
  decide +kernel
/-- Cell 18 at j = 2619: u = 93347 + 2619*524288 = 1373203619, B = 790965284626, arrivals 222/222. -/
theorem cell18_arrivals :
    iter 222 790965284626 = 1 ∧ iter 222 7118687561633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790965284626 ↔ P 7118687561633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 425195. -/
theorem cell18_meet : iter 108 790965284626 = iter 108 7118687561633 := by
  decide +kernel
/-- Cell 28 at j = 2619: u = 409824419 + 2619*452984832 = 1186777099427, B = 683583609270034, arrivals 273/273. -/
theorem cell28_arrivals :
    iter 273 683583609270034 = 1 ∧ iter 273 6152252483430305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683583609270034 ↔ P 6152252483430305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 289364834963. -/
theorem cell28_meet : iter 54 683583609270034 = iter 54 6152252483430305 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2619: [9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1545137938 ≠ iter k 13906241441 ∧
    iter k 3089592082 ≠ iter k 27806328737 ∧
    iter k 6179680018 ≠ iter k 55617120161 :=
  ⟨cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2619
