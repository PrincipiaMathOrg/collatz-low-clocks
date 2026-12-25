set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1419.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1419, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1419 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1419.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1419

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










/-- Cell 0 at j = 1419: u = 0 + 1419*2 = 2838, B = 1634770, arrivals 108/97. -/
theorem cell0_arrivals :
    iter 108 1634770 = 1 ∧ iter 97 14712929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1634770 ↔ P 14712929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1634770 ≠ iter k 14712929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1419: u = 1 + 1419*4 = 5677, B = 3270034, arrivals 117/98. -/
theorem cell1_arrivals :
    iter 117 3270034 = 1 ∧ iter 98 29430305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3270034 ↔ P 29430305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3270034 ≠ iter k 29430305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1419: u = 7 + 1419*8 = 11359, B = 6542866, arrivals 72/72. -/
theorem cell2_arrivals :
    iter 72 6542866 = 1 ∧ iter 72 58885793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6542866 ↔ P 58885793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 349742. -/
theorem cell2_meet : iter 28 6542866 = iter 28 58885793 := by
  decide +kernel
/-- Cell 3 at j = 1419: u = 11 + 1419*16 = 22715, B = 13083922, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 13083922 = 1 ∧ iter 100 117755297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13083922 ↔ P 117755297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 64, value 1316. -/
theorem cell3_meet : iter 64 13083922 = iter 64 117755297 := by
  decide +kernel
/-- Cell 4 at j = 1419: u = 19 + 1419*32 = 45427, B = 26166034, arrivals 139/101. -/
theorem cell4_arrivals :
    iter 139 26166034 = 1 ∧ iter 101 235494305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26166034 ↔ P 235494305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 138, value 2. -/
theorem cell4_meet : iter 138 26166034 = iter 138 235494305 := by
  decide +kernel
/-- Cell 5 at j = 1419: u = 3 + 1419*64 = 90819, B = 52311826, arrivals 102/121. -/
theorem cell5_arrivals :
    iter 102 52311826 = 1 ∧ iter 121 470806433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52311826 ↔ P 470806433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52311826 ≠ iter k 470806433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1419: u = 99 + 1419*128 = 181731, B = 104677138, arrivals 103/179. -/
theorem cell6_arrivals :
    iter 103 104677138 = 1 ∧ iter 179 942094241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104677138 ↔ P 942094241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 2. -/
theorem cell6_meet : iter 178 104677138 = iter 178 942094241 := by
  decide +kernel
/-- Cell 7 at j = 1419: u = 35 + 1419*256 = 363299, B = 209260306, arrivals 104/188. -/
theorem cell7_arrivals :
    iter 104 209260306 = 1 ∧ iter 188 1883342753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209260306 ↔ P 1883342753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 187, value 2. -/
theorem cell7_meet : iter 187 209260306 = iter 187 1883342753 := by
  decide +kernel
/-- Cell 8 at j = 1419: u = 419 + 1419*512 = 726947, B = 418721554, arrivals 124/116. -/
theorem cell8_arrivals :
    iter 124 418721554 = 1 ∧ iter 116 3768493985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418721554 ↔ P 3768493985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 123, value 2. -/
theorem cell8_meet : iter 123 418721554 = iter 123 3768493985 := by
  decide +kernel
/-- Cell 9 at j = 1419: u = 675 + 1419*1024 = 1453731, B = 837349138, arrivals 79/163. -/
theorem cell9_arrivals :
    iter 79 837349138 = 1 ∧ iter 163 7536142241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837349138 ↔ P 7536142241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 837349138 = iter 162 7536142241 := by
  decide +kernel
/-- Cell 10 at j = 1419: u = 163 + 1419*2048 = 2906275, B = 1674014482, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 1674014482 = 1 ∧ iter 145 15066130337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1674014482 ↔ P 15066130337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 808076. -/
theorem cell10_meet : iter 76 1674014482 = iter 76 15066130337 := by
  decide +kernel
/-- Cell 11 at j = 1419: u = 1187 + 1419*4096 = 5813411, B = 3348524818, arrivals 108/108. -/
theorem cell11_arrivals :
    iter 108 3348524818 = 1 ∧ iter 108 30136723361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3348524818 ↔ P 30136723361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 98, value 11. -/
theorem cell11_meet : iter 98 3348524818 = iter 98 30136723361 := by
  decide +kernel
/-- Cell 12 at j = 1419: u = 7331 + 1419*8192 = 11631779, B = 6699904786, arrivals 155/109. -/
theorem cell12_arrivals :
    iter 155 6699904786 = 1 ∧ iter 109 60299143073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6699904786 ↔ P 60299143073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 154, value 2. -/
theorem cell12_meet : iter 154 6699904786 = iter 154 60299143073 := by
  decide +kernel
/-- Cell 13 at j = 1419: u = 3235 + 1419*16384 = 23252131, B = 13393227538, arrivals 110/148. -/
theorem cell13_arrivals :
    iter 110 13393227538 = 1 ∧ iter 148 120539047841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13393227538 ↔ P 120539047841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 2. -/
theorem cell13_meet : iter 147 13393227538 = iter 147 120539047841 := by
  decide +kernel
/-- Cell 14 at j = 1419: u = 11427 + 1419*32768 = 46509219, B = 26789310226, arrivals 111/214. -/
theorem cell14_arrivals :
    iter 111 26789310226 = 1 ∧ iter 214 241103792033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26789310226 ↔ P 241103792033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26789310226 ≠ iter k 241103792033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1419: u = 27811 + 1419*131072 = 186018979, B = 107146931986, arrivals 113/113. -/
theorem cell16_arrivals :
    iter 113 107146931986 = 1 ∧ iter 113 964322387873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107146931986 ↔ P 964322387873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 66, value 3692. -/
theorem cell16_meet : iter 66 107146931986 = iter 66 964322387873 := by
  decide +kernel
/-- Cell 17 at j = 1419: u = 224419 + 1419*262144 = 372206755, B = 214391090962, arrivals 114/217. -/
theorem cell17_arrivals :
    iter 114 214391090962 = 1 ∧ iter 217 1929519818657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214391090962 ↔ P 1929519818657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 214391090962 ≠ iter k 1929519818657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1419: u = 93347 + 1419*524288 = 744058019, B = 428577419026, arrivals 218/218. -/
theorem cell18_arrivals :
    iter 218 428577419026 = 1 ∧ iter 218 3857196771233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428577419026 ↔ P 3857196771233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 124, value 23066. -/
theorem cell18_meet : iter 124 428577419026 = iter 124 3857196771233 := by
  decide +kernel
/-- Cell 28 at j = 1419: u = 409824419 + 1419*452984832 = 643195301027, B = 370480493391634, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 370480493391634 = 1 ∧ iter 242 3334324440524705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370480493391634 ↔ P 3334324440524705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 4356291746. -/
theorem cell28_meet : iter 56 370480493391634 = iter 56 3334324440524705 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1419: [0, 1, 5, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1634770 ≠ iter k 14712929 ∧
    iter k 3270034 ≠ iter k 29430305 ∧
    iter k 52311826 ≠ iter k 470806433 ∧
    iter k 26789310226 ≠ iter k 241103792033 ∧
    iter k 214391090962 ≠ iter k 1929519818657 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1419
