set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3081.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3081, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3081 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3081.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3081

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










/-- Cell 0 at j = 3081: u = 0 + 3081*2 = 6162, B = 3549394, arrivals 152/144. -/
theorem cell0_arrivals :
    iter 152 3549394 = 1 ∧ iter 144 31944545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3549394 ↔ P 31944545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3549394 = iter 151 31944545 := by
  decide +kernel
/-- Cell 1 at j = 3081: u = 1 + 3081*4 = 12325, B = 7099282, arrivals 69/115. -/
theorem cell1_arrivals :
    iter 69 7099282 = 1 ∧ iter 115 63893537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7099282 ↔ P 63893537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 7099282 = iter 114 63893537 := by
  decide +kernel
/-- Cell 2 at j = 3081: u = 7 + 3081*8 = 24655, B = 14201362, arrivals 135/165. -/
theorem cell2_arrivals :
    iter 135 14201362 = 1 ∧ iter 165 127812257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14201362 ↔ P 127812257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 14201362 = iter 164 127812257 := by
  decide +kernel
/-- Cell 3 at j = 3081: u = 11 + 3081*16 = 49307, B = 28400914, arrivals 117/85. -/
theorem cell3_arrivals :
    iter 117 28400914 = 1 ∧ iter 85 255608225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28400914 ↔ P 255608225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28400914 = iter 116 255608225 := by
  decide +kernel
/-- Cell 4 at j = 3081: u = 19 + 3081*32 = 98611, B = 56800018, arrivals 194/129. -/
theorem cell4_arrivals :
    iter 194 56800018 = 1 ∧ iter 129 511200161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56800018 ↔ P 511200161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56800018 ≠ iter k 511200161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3081: u = 3 + 3081*64 = 197187, B = 113579794, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 113579794 = 1 ∧ iter 119 1022218145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113579794 ↔ P 1022218145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 19188233. -/
theorem cell5_meet : iter 20 113579794 = iter 20 1022218145 := by
  decide +kernel
/-- Cell 6 at j = 3081: u = 99 + 3081*128 = 394467, B = 227213074, arrivals 104/88. -/
theorem cell6_arrivals :
    iter 104 227213074 = 1 ∧ iter 88 2044917665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227213074 ↔ P 2044917665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 103, value 2. -/
theorem cell6_meet : iter 103 227213074 = iter 103 2044917665 := by
  decide +kernel
/-- Cell 7 at j = 3081: u = 35 + 3081*256 = 788771, B = 454332178, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 454332178 = 1 ∧ iter 121 4088989601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454332178 ↔ P 4088989601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 68226779. -/
theorem cell7_meet : iter 17 454332178 = iter 17 4088989601 := by
  decide +kernel
/-- Cell 8 at j = 3081: u = 419 + 3081*512 = 1577891, B = 908865298, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 908865298 = 1 ∧ iter 90 8179787681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 908865298 ↔ P 8179787681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 51181400. -/
theorem cell8_meet : iter 20 908865298 = iter 20 8179787681 := by
  decide +kernel
/-- Cell 9 at j = 3081: u = 675 + 3081*1024 = 3155619, B = 1817636626, arrivals 191/191. -/
theorem cell9_arrivals :
    iter 191 1817636626 = 1 ∧ iter 191 16358729633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1817636626 ↔ P 16358729633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 51178754. -/
theorem cell9_meet : iter 21 1817636626 = iter 21 16358729633 := by
  decide +kernel
/-- Cell 10 at j = 3081: u = 163 + 3081*2048 = 6310051, B = 3634589458, arrivals 154/192. -/
theorem cell10_arrivals :
    iter 154 3634589458 = 1 ∧ iter 192 32711305121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3634589458 ↔ P 32711305121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3634589458 = iter 191 32711305121 := by
  decide +kernel
/-- Cell 11 at j = 3081: u = 1187 + 3081*4096 = 12620963, B = 7269674770, arrivals 174/231. -/
theorem cell11_arrivals :
    iter 174 7269674770 = 1 ∧ iter 231 65427072929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7269674770 ↔ P 65427072929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7269674770 ≠ iter k 65427072929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3081: u = 7331 + 3081*8192 = 25246883, B = 14542204690, arrivals 126/129. -/
theorem cell12_arrivals :
    iter 126 14542204690 = 1 ∧ iter 129 130879842209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14542204690 ↔ P 130879842209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14542204690 ≠ iter k 130879842209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3081: u = 3235 + 3081*16384 = 50482339, B = 29077827346, arrivals 127/111. -/
theorem cell13_arrivals :
    iter 127 29077827346 = 1 ∧ iter 111 261700446113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29077827346 ↔ P 261700446113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 29077827346 = iter 126 261700446113 := by
  decide +kernel
/-- Cell 14 at j = 3081: u = 11427 + 3081*32768 = 100969635, B = 58158509842, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 58158509842 = 1 ∧ iter 128 523426588577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58158509842 ↔ P 523426588577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 105, value 344. -/
theorem cell14_meet : iter 105 58158509842 = iter 105 523426588577 := by
  decide +kernel
/-- Cell 16 at j = 3081: u = 27811 + 3081*131072 = 403860643, B = 232623730450, arrivals 198/198. -/
theorem cell16_arrivals :
    iter 198 232623730450 = 1 ∧ iter 198 2093613574049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232623730450 ↔ P 2093613574049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 81, value 3509102. -/
theorem cell16_meet : iter 81 232623730450 = iter 81 2093613574049 := by
  decide +kernel
/-- Cell 17 at j = 3081: u = 224419 + 3081*262144 = 807890083, B = 465344687890, arrivals 180/134. -/
theorem cell17_arrivals :
    iter 180 465344687890 = 1 ∧ iter 134 4188102191009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465344687890 ↔ P 4188102191009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 465344687890 = iter 179 4188102191009 := by
  decide +kernel
/-- Cell 18 at j = 3081: u = 93347 + 3081*524288 = 1615424675, B = 930484612882, arrivals 132/311. -/
theorem cell18_arrivals :
    iter 132 930484612882 = 1 ∧ iter 311 8374361515937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930484612882 ↔ P 8374361515937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 930484612882 ≠ iter k 8374361515937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3081: u = 409824419 + 3081*452984832 = 1396056091811, B = 804128308883218, arrivals 278/148. -/
theorem cell28_arrivals :
    iter 278 804128308883218 = 1 ∧ iter 148 7237154779948961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 804128308883218 ↔ P 7237154779948961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 804128308883218 = iter 277 7237154779948961 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3081: [4, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 56800018 ≠ iter k 511200161 ∧
    iter k 7269674770 ≠ iter k 65427072929 ∧
    iter k 14542204690 ≠ iter k 130879842209 ∧
    iter k 930484612882 ≠ iter k 8374361515937 :=
  ⟨cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3081
