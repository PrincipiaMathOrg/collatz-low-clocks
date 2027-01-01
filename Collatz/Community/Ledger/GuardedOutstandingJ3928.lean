set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3928.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3928, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3928 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3928.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3928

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










/-- Cell 0 at j = 3928: u = 0 + 3928*2 = 7856, B = 4525138, arrivals 184/100. -/
theorem cell0_arrivals :
    iter 184 4525138 = 1 ∧ iter 100 40726241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4525138 ↔ P 40726241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4525138 = iter 183 40726241 := by
  decide +kernel
/-- Cell 1 at j = 3928: u = 1 + 3928*4 = 15713, B = 9050770, arrivals 166/77. -/
theorem cell1_arrivals :
    iter 166 9050770 = 1 ∧ iter 77 81456929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9050770 ↔ P 81456929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9050770 ≠ iter k 81456929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3928: u = 7 + 3928*8 = 31431, B = 18104338, arrivals 64/148. -/
theorem cell2_arrivals :
    iter 64 18104338 = 1 ∧ iter 148 162939041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18104338 ↔ P 162939041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 18104338 = iter 147 162939041 := by
  decide +kernel
/-- Cell 3 at j = 3928: u = 11 + 3928*16 = 62859, B = 36206866, arrivals 176/176. -/
theorem cell3_arrivals :
    iter 176 36206866 = 1 ∧ iter 176 325861793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36206866 ↔ P 325861793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 40, value 3100133. -/
theorem cell3_meet : iter 40 36206866 = iter 40 325861793 := by
  decide +kernel
/-- Cell 4 at j = 3928: u = 19 + 3928*32 = 125715, B = 72411922, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 72411922 = 1 ∧ iter 104 651707297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72411922 ↔ P 651707297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 3058328. -/
theorem cell4_meet : iter 22 72411922 = iter 22 651707297 := by
  decide +kernel
/-- Cell 5 at j = 3928: u = 3 + 3928*64 = 251395, B = 144803602, arrivals 105/178. -/
theorem cell5_arrivals :
    iter 105 144803602 = 1 ∧ iter 178 1303232417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144803602 ↔ P 1303232417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144803602 ≠ iter k 1303232417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3928: u = 99 + 3928*128 = 502883, B = 289660690, arrivals 114/190. -/
theorem cell6_arrivals :
    iter 114 289660690 = 1 ∧ iter 190 2606946209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289660690 ↔ P 2606946209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 289660690 = iter 189 2606946209 := by
  decide +kernel
/-- Cell 7 at j = 3928: u = 35 + 3928*256 = 1005603, B = 579227410, arrivals 83/83. -/
theorem cell7_arrivals :
    iter 83 579227410 = 1 ∧ iter 83 5213046689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579227410 ↔ P 5213046689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57988145. -/
theorem cell7_meet : iter 16 579227410 = iter 16 5213046689 := by
  decide +kernel
/-- Cell 8 at j = 3928: u = 419 + 3928*512 = 2011555, B = 1158655762, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1158655762 = 1 ∧ iter 192 10427901857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158655762 ↔ P 10427901857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 86997305. -/
theorem cell8_meet : iter 18 1158655762 = iter 18 10427901857 := by
  decide +kernel
/-- Cell 9 at j = 3928: u = 675 + 3928*1024 = 4022947, B = 2317217554, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2317217554 = 1 ∧ iter 193 20854957985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2317217554 ↔ P 20854957985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 57, value 40871. -/
theorem cell9_meet : iter 57 2317217554 = iter 57 20854957985 := by
  decide +kernel
/-- Cell 10 at j = 3928: u = 163 + 3928*2048 = 8044707, B = 4633751314, arrivals 129/156. -/
theorem cell10_arrivals :
    iter 129 4633751314 = 1 ∧ iter 156 41703761825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4633751314 ↔ P 41703761825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4633751314 ≠ iter k 41703761825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3928: u = 1187 + 3928*4096 = 16090275, B = 9267998482, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9267998482 = 1 ∧ iter 176 83411986337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9267998482 ↔ P 83411986337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 20. -/
theorem cell11_meet : iter 170 9267998482 = iter 170 83411986337 := by
  decide +kernel
/-- Cell 12 at j = 3928: u = 7331 + 3928*8192 = 32185507, B = 18538852114, arrivals 185/158. -/
theorem cell12_arrivals :
    iter 185 18538852114 = 1 ∧ iter 158 166849669025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18538852114 ↔ P 166849669025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18538852114 ≠ iter k 166849669025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3928: u = 3235 + 3928*16384 = 64359587, B = 37071122194, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 37071122194 = 1 ∧ iter 186 333640099745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37071122194 ↔ P 333640099745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 18598421. -/
theorem cell13_meet : iter 49 37071122194 = iter 49 333640099745 := by
  decide +kernel
/-- Cell 14 at j = 3928: u = 11427 + 3928*32768 = 128724131, B = 74145099538, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 74145099538 = 1 ∧ iter 225 667305895841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74145099538 ↔ P 667305895841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 129, value 272711. -/
theorem cell14_meet : iter 129 74145099538 = iter 129 667305895841 := by
  decide +kernel
/-- Cell 16 at j = 3928: u = 27811 + 3928*131072 = 514878627, B = 296570089234, arrivals 227/162. -/
theorem cell16_arrivals :
    iter 227 296570089234 = 1 ∧ iter 162 2669130803105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296570089234 ↔ P 2669130803105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 296570089234 ≠ iter k 2669130803105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3928: u = 224419 + 3928*262144 = 1029926051, B = 593237405458, arrivals 190/93. -/
theorem cell17_arrivals :
    iter 190 593237405458 = 1 ∧ iter 93 5339136649121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593237405458 ↔ P 5339136649121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 593237405458 ≠ iter k 5339136649121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3928: u = 93347 + 3928*524288 = 2059496611, B = 1186270048018, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 1186270048018 = 1 ∧ iter 164 10676430432161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1186270048018 ↔ P 10676430432161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 435899. -/
theorem cell18_meet : iter 61 1186270048018 = iter 61 10676430432161 := by
  decide +kernel
/-- Cell 28 at j = 3928: u = 409824419 + 3928*452984832 = 1779734244515, B = 1025126924840722, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1025126924840722 = 1 ∧ iter 226 9226142323566497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025126924840722 ↔ P 9226142323566497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 240807017999. -/
theorem cell28_meet : iter 39 1025126924840722 = iter 39 9226142323566497 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3928: [1, 5, 10, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9050770 ≠ iter k 81456929 ∧
    iter k 144803602 ≠ iter k 1303232417 ∧
    iter k 4633751314 ≠ iter k 41703761825 ∧
    iter k 18538852114 ≠ iter k 166849669025 ∧
    iter k 296570089234 ≠ iter k 2669130803105 ∧
    iter k 593237405458 ≠ iter k 5339136649121 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3928
