set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1594.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1594, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1594 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1594.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1594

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










/-- Cell 0 at j = 1594: u = 0 + 1594*2 = 3188, B = 1836370, arrivals 132/170. -/
theorem cell0_arrivals :
    iter 132 1836370 = 1 ∧ iter 170 16527329 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1836370 ↔ P 16527329 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 169, value 2. -/
theorem cell0_meet : iter 169 1836370 = iter 169 16527329 := by
  decide +kernel
/-- Cell 1 at j = 1594: u = 1 + 1594*4 = 6377, B = 3673234, arrivals 114/133. -/
theorem cell1_arrivals :
    iter 114 3673234 = 1 ∧ iter 133 33059105 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3673234 ↔ P 33059105 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3673234 ≠ iter k 33059105 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1594: u = 7 + 1594*8 = 12759, B = 7349266, arrivals 115/134. -/
theorem cell2_arrivals :
    iter 115 7349266 = 1 ∧ iter 134 66143393 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7349266 ↔ P 66143393 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7349266 ≠ iter k 66143393 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1594: u = 11 + 1594*16 = 25515, B = 14696722, arrivals 116/116. -/
theorem cell3_arrivals :
    iter 116 14696722 = 1 ∧ iter 116 132270497 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14696722 ↔ P 132270497 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 91, value 1421. -/
theorem cell3_meet : iter 91 14696722 = iter 91 132270497 := by
  decide +kernel
/-- Cell 4 at j = 1594: u = 19 + 1594*32 = 51027, B = 29391634, arrivals 117/144. -/
theorem cell4_arrivals :
    iter 117 29391634 = 1 ∧ iter 144 264524705 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29391634 ↔ P 264524705 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29391634 ≠ iter k 264524705 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1594: u = 3 + 1594*64 = 102019, B = 58763026, arrivals 118/129. -/
theorem cell5_arrivals :
    iter 118 58763026 = 1 ∧ iter 129 528867233 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58763026 ↔ P 528867233 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58763026 ≠ iter k 528867233 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1594: u = 99 + 1594*128 = 204131, B = 117579538, arrivals 146/119. -/
theorem cell6_arrivals :
    iter 146 117579538 = 1 ∧ iter 119 1058215841 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117579538 ↔ P 1058215841 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 117579538 ≠ iter k 1058215841 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1594: u = 35 + 1594*256 = 408099, B = 235065106, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 235065106 = 1 ∧ iter 101 2115585953 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235065106 ↔ P 2115585953 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 49, value 1061381. -/
theorem cell7_meet : iter 49 235065106 = iter 49 2115585953 := by
  decide +kernel
/-- Cell 8 at j = 1594: u = 419 + 1594*512 = 816547, B = 470331154, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 470331154 = 1 ∧ iter 121 4232980385 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470331154 ↔ P 4232980385 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 37711514. -/
theorem cell8_meet : iter 29 470331154 = iter 29 4232980385 := by
  decide +kernel
/-- Cell 9 at j = 1594: u = 675 + 1594*1024 = 1632931, B = 940568338, arrivals 225/263. -/
theorem cell9_arrivals :
    iter 225 940568338 = 1 ∧ iter 263 8465115041 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940568338 ↔ P 8465115041 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 262, value 2. -/
theorem cell9_meet : iter 262 940568338 = iter 262 8465115041 := by
  decide +kernel
/-- Cell 10 at j = 1594: u = 163 + 1594*2048 = 3264675, B = 1880452882, arrivals 104/245. -/
theorem cell10_arrivals :
    iter 104 1880452882 = 1 ∧ iter 245 16924075937 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1880452882 ↔ P 16924075937 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1880452882 ≠ iter k 16924075937 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1594: u = 1187 + 1594*4096 = 6530211, B = 3761401618, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 3761401618 = 1 ∧ iter 189 33852614561 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3761401618 ↔ P 33852614561 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 1973. -/
theorem cell11_meet : iter 154 3761401618 = iter 154 33852614561 := by
  decide +kernel
/-- Cell 12 at j = 1594: u = 7331 + 1594*8192 = 13065379, B = 7525658386, arrivals 144/125. -/
theorem cell12_arrivals :
    iter 144 7525658386 = 1 ∧ iter 125 67730925473 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7525658386 ↔ P 67730925473 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7525658386 ≠ iter k 67730925473 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1594: u = 3235 + 1594*16384 = 26119331, B = 15044734738, arrivals 126/126. -/
theorem cell13_arrivals :
    iter 126 15044734738 = 1 ∧ iter 126 135402612641 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15044734738 ↔ P 135402612641 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 111, value 38. -/
theorem cell13_meet : iter 111 15044734738 = iter 111 135402612641 := by
  decide +kernel
/-- Cell 14 at j = 1594: u = 11427 + 1594*32768 = 52243619, B = 30092324626, arrivals 146/127. -/
theorem cell14_arrivals :
    iter 146 30092324626 = 1 ∧ iter 127 270830921633 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30092324626 ↔ P 270830921633 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30092324626 ≠ iter k 270830921633 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1594: u = 27811 + 1594*131072 = 208956579, B = 120358989586, arrivals 129/178. -/
theorem cell16_arrivals :
    iter 129 120358989586 = 1 ∧ iter 178 1083230906273 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120358989586 ↔ P 1083230906273 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 120358989586 ≠ iter k 1083230906273 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1594: u = 224419 + 1594*262144 = 418081955, B = 240815206162, arrivals 168/206. -/
theorem cell17_arrivals :
    iter 168 240815206162 = 1 ∧ iter 206 2167336855457 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240815206162 ↔ P 2167336855457 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 240815206162 = iter 205 2167336855457 := by
  decide +kernel
/-- Cell 18 at j = 1594: u = 93347 + 1594*524288 = 835808419, B = 481425649426, arrivals 150/131. -/
theorem cell18_arrivals :
    iter 150 481425649426 = 1 ∧ iter 131 4332830844833 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481425649426 ↔ P 4332830844833 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 481425649426 ≠ iter k 4332830844833 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1594: u = 409824419 + 1594*452984832 = 722467646627, B = 416141364457234, arrivals 239/277. -/
theorem cell28_arrivals :
    iter 239 416141364457234 = 1 ∧ iter 277 3745272280115105 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416141364457234 ↔ P 3745272280115105 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 276, value 2. -/
theorem cell28_meet : iter 276 416141364457234 = iter 276 3745272280115105 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1594: [1, 2, 4, 5, 6, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3673234 ≠ iter k 33059105 ∧
    iter k 7349266 ≠ iter k 66143393 ∧
    iter k 29391634 ≠ iter k 264524705 ∧
    iter k 58763026 ≠ iter k 528867233 ∧
    iter k 117579538 ≠ iter k 1058215841 ∧
    iter k 1880452882 ≠ iter k 16924075937 ∧
    iter k 7525658386 ≠ iter k 67730925473 ∧
    iter k 30092324626 ≠ iter k 270830921633 ∧
    iter k 120358989586 ≠ iter k 1083230906273 ∧
    iter k 481425649426 ≠ iter k 4332830844833 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1594
