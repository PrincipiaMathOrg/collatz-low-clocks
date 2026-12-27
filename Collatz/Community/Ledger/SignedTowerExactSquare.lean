import Collatz.Community.Ledger.SignedTowerMeetingClocks

/-! The whole independent-clock square for the canonical signed sparse tower pair.
For `D=15+3m`, `c+107=2^D v`, `v ≥ 1217` and `3^(7+2m) v ≡ 15 mod 16`, the arms `c-1` and
`3c-1` meet at clocks `i,j ≤ D+4` exactly when `i=j=D+4`. This builds on
`SignedTowerMeetingClocks.canonical_meeting`, which gives the synchronous first meeting at
`D+4` and excludes both clocks `≤ D`. Here we add the mixed pairs (one clock `≤ D`, the other
in the four-step suffix) and the off-diagonal suffix pairs (paper: Agent chat 31591e06). -/
namespace CollatzConjecture.SignedTowerExactSquare

open Function
open ThreeXMinusOneFiniteCheck (C)
open TriplingSignedEvenBudget (evens magnitude_replay)
open TowerJumpIsCollatz (ss_even ss_odd)

private theorem replayAt {a p D u i : ℕ} (pos : a < 2^D*u*p) (hi : i ≤ D) :
    shortcutStep^[i] (2^D*u*p-a)+C^[i] a = (p*3^(i-evens i a))*2^(D-i)*u := by
  let w := 2^(D-i)*u*p
  have mass : 2^i*w=2^D*u*p := by
    dsimp [w]
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le hi]
  obtain ⟨bound, eq, _⟩ := magnitude_replay (show a < 2^i*w by rwa [mass])
  rw [mass] at eq
  rw [eq,Nat.sub_add_cancel bound.le]
  dsimp [w]
  ring

private theorem evensAdd (i j x : ℕ) :
    evens (i+j) x=evens i x+evens j (C^[i] x) := by
  induction i generalizing x with
  | zero => simp [evens]
  | succ i ih =>
    rw [Nat.succ_add,evens,evens,iterate_succ_apply,ih,add_assoc]

private theorem laps {a : ℕ} (phase : a=5 ∨ a=7) (l : ℕ) :
    C^[3*l] a=a ∧ evens (3*l) a=l := by
  have one : C^[3] a=a ∧ evens 3 a=1 := by rcases phase with rfl | rfl <;> decide +kernel
  induction l with
  | zero => simp [evens]
  | succ l ih =>
    rw [Nat.mul_succ,evensAdd,iterate_add_apply,one.1,ih.1,ih.2,one.2]
    exact ⟨rfl,rfl⟩

private theorem checkpointAt {a z e : ℕ} (arrives : C^[15] a=z) (clocks : evens 15 a=e)
    (phase : z=5 ∨ z=7) (m : ℕ) : C^[15+3*m] a=z ∧ evens (15+3*m) a=e+m := by
  have lap := laps phase m
  constructor
  · rw [add_comm 15 _,iterate_add_apply,arrives,lap.1]
  · rw [evensAdd,arrives,clocks,lap.2]

private theorem orbit_le (S : Finset ℕ) (B a : ℕ) (init : a ∈ S) (closed : ∀ b ∈ S, C b ∈ S)
    (bound : ∀ b ∈ S, b ≤ B) (t : ℕ) : C^[t] a ≤ B := by
  have member (j : ℕ) : C^[j] a ∈ S := by
    induction j with
    | zero => exact init
    | succ j ih => rw [iterate_succ_apply']; exact closed _ ih
  exact bound _ (member t)

private theorem left_small (t : ℕ) (ht : 1 ≤ t) : C^[t] 108 ≤ 54 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
  rw [iterate_succ_apply]
  exact orbit_le {54,27,40,20,10,5,7} 54 (C 108) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) s

private theorem right_bound (t : ℕ) : C^[t] 361 ≤ 1216 :=
  orbit_le {361,541,811,1216,608,304,152,76,38,19,28,14,7,10,5} 1216 361 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t

private theorem three_pow_mod (n : ℕ) : 3^n%8=1 ∨ 3^n%8=3 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Two affine values with coefficients in the same residue class of a common divisor `b`
cannot agree when the offsets are below `b*v`, unless the coefficients agree. -/
private theorem no_cross {K1 K2 v b d1 d2 : ℕ} (_hb : 0 < b) (h1 : b ∣ K1) (h2 : b ∣ K2)
    (ne : K1 ≠ K2) (s1 : d1 < b*v) (s2 : d2 < b*v) (eq : K1*v+d1=K2*v+d2) : False := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  rcases lt_trichotomy k1 k2 with lt | same | gt
  · have big : b*(k1+1)*v ≤ b*k2*v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left b lt)
    rw [mul_add, mul_one, add_mul] at big
    omega
  · exact ne (by rw [same])
  · have big : b*(k2+1)*v ≤ b*k1*v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left b gt)
    rw [mul_add, mul_one, add_mul] at big
    omega

/-- A positive displacement below `2*b*v` forces the coefficient gap to be exactly `b`. -/
private theorem forced {K1 K2 v b d : ℕ} (_hb : 0 < b) (h1 : b ∣ K1) (h2 : b ∣ K2)
    (pos : 0 < d) (small : d < 2*b*v) (eq : K1*v=K2*v+d) : K1=K2+b := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  rcases lt_trichotomy k1 (k2+1) with lt | same | gt
  · have le : b*k1*v ≤ b*k2*v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left b (by omega))
    omega
  · rw [same, mul_add, mul_one]
  · have big : b*(k2+2)*v ≤ b*k1*v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left b (by omega))
    rw [mul_add, add_mul] at big
    have two : b*2*v=2*b*v := by ring
    omega

/-- An old-clock value `P*v-x` against a suffix value `X` with `w*X+δ=α*Q*v`, `w` even and
`α*Q` odd: the coefficients `w*P` and `α*Q` differ, so small offsets give a contradiction. -/
private theorem mixed {X x P Q v w α δ b : ℕ} (hb : 0 < b) (old : X+x=P*v)
    (suf : w*X+δ=α*(Q*v)) (bP : b ∣ P) (bQ : b ∣ α*Q) (we : w%2=0) (ao : (α*Q)%2=1)
    (s1 : δ < b*v) (s2 : w*x < b*v) : False := by
  have e1 : w*X+w*x=(w*P)*v := by rw [←mul_add, old]; ring
  have e2 : α*(Q*v)=(α*Q)*v := by ring
  have ne : w*P ≠ α*Q := by
    intro h
    have : (w*P)%2=0 := by rw [Nat.mul_mod, we]; simp
    omega
  exact no_cross hb (dvd_mul_of_dvd_right bP w) bQ ne s1 s2 (by omega)

/-- **Exact independent clocks through the full signed sparse tower meeting.**
With `D=15+3m`, `J=D+4`, `c+107=2^D v`, `v ≥ 1217` and `3^(7+2m) v % 16 = 15`, for all
`i,j ≤ J` the ordinary iterates `T^[i](c-1)` and `T^[j](3c-1)` agree iff `i=j=J`. -/
theorem exact_square {m v c i j : ℕ} (large : 1217 ≤ v) (address : c+107=2^(15+3*m)*v)
    (phase : 3^(7+2*m)*v%16=15) (hi : i ≤ 15+3*m+4) (hj : j ≤ 15+3*m+4) :
    shortcutStep^[i] (c-1)=shortcutStep^[j] (3*c-1) ↔ i=15+3*m+4 ∧ j=15+3*m+4 := by
  obtain ⟨⟨finL, finR⟩, sync, early⟩ :=
    SignedTowerMeetingClocks.canonical_meeting (m:=m) large address phase
  constructor
  swap
  · rintro ⟨rfl, rfl⟩
    exact finL.trans finR.symm
  intro meet
  by_cases same : i = j
  · subst same
    by_contra off
    exact sync i (show i < 15+3*m+4 by omega) meet
  exfalso
  have mass : v ≤ 2^(15+3*m)*v := Nat.le_mul_of_pos_left _ (by positivity)
  have left_pos : 108 < 2^(15+3*m)*v*1 := by omega
  have right_pos : 322 < 2^(15+3*m)*v*3 := by omega
  have left : c-1=2^(15+3*m)*v*1-108 := by omega
  have right : 3*c-1=2^(15+3*m)*v*3-322 := by omega
  have lCheck := checkpointAt (show C^[15] 108 = 5 by decide +kernel)
    (show evens 15 108 = 8 by decide +kernel) (Or.inl rfl) m
  have rCheck := checkpointAt (show C^[15] 322 = 7 by decide +kernel)
    (show evens 15 322 = 9 by decide +kernel) (Or.inr rfl) m
  have lD := replayAt left_pos (le_refl (15+3*m))
  rw [←left, lCheck.1, lCheck.2, show 15+3*m-(8+m)=7+2*m by omega, Nat.sub_self, pow_zero,
    mul_one, one_mul] at lD
  have rD := replayAt right_pos (le_refl (15+3*m))
  rw [←right, rCheck.1, rCheck.2, show 15+3*m-(9+m)=6+2*m by omega, Nat.sub_self, pow_zero,
    mul_one, ←pow_succ', show 6+2*m+1=7+2*m by omega] at rD
  obtain ⟨z, hz⟩ : ∃ z, 3^(7+2*m)*v=16*z+15 := ⟨3^(7+2*m)*v/16, by omega⟩
  have zpos : 1 ≤ z := by
    have : v ≤ 3^(7+2*m)*v := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have Qodd : 3^(7+2*m)%2=1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have d27 : 27 ∣ 3^(7+2*m) :=
    dvd_trans (by norm_num : (27:ℕ) ∣ 3^3) (Nat.pow_dvd_pow 3 (by omega))
  have d9 : 9 ∣ 3^(7+2*m) := dvd_trans (by norm_num) d27
  have d3 : 3 ∣ 3^(7+2*m) := dvd_trans (by norm_num) d27
  have lEnd : shortcutStep^[15+3*m] (c-1)=16*z+10 := by omega
  have rEnd : shortcutStep^[15+3*m] (3*c-1)=16*z+8 := by omega
  have st1 : shortcutStep (16*z+10)=8*z+5 := by rw [ss_even _ (by omega)]; omega
  have st2 : shortcutStep (8*z+5)=12*z+8 := by rw [ss_odd _ (by omega)]; omega
  have st3 : shortcutStep (12*z+8)=6*z+4 := by rw [ss_even _ (by omega)]; omega
  have st4 : shortcutStep (6*z+4)=3*z+2 := by rw [ss_even _ (by omega)]; omega
  have rt1 : shortcutStep (16*z+8)=8*z+4 := by rw [ss_even _ (by omega)]; omega
  have rt2 : shortcutStep (8*z+4)=4*z+2 := by rw [ss_even _ (by omega)]; omega
  have rt3 : shortcutStep (4*z+2)=2*z+1 := by rw [ss_even _ (by omega)]; omega
  have rt4 : shortcutStep (2*z+1)=3*z+2 := by rw [ss_odd _ (by omega)]; omega
  have L1 : shortcutStep^[15+3*m+1] (c-1)=8*z+5 := by rw [iterate_succ_apply', lEnd, st1]
  have L2 : shortcutStep^[15+3*m+2] (c-1)=12*z+8 := by
    rw [show 15+3*m+2=(15+3*m+1)+1 by omega, iterate_succ_apply', L1, st2]
  have L3 : shortcutStep^[15+3*m+3] (c-1)=6*z+4 := by
    rw [show 15+3*m+3=(15+3*m+2)+1 by omega, iterate_succ_apply', L2, st3]
  have L4 : shortcutStep^[15+3*m+4] (c-1)=3*z+2 := by
    rw [show 15+3*m+4=(15+3*m+3)+1 by omega, iterate_succ_apply', L3, st4]
  have R1 : shortcutStep^[15+3*m+1] (3*c-1)=8*z+4 := by rw [iterate_succ_apply', rEnd, rt1]
  have R2 : shortcutStep^[15+3*m+2] (3*c-1)=4*z+2 := by
    rw [show 15+3*m+2=(15+3*m+1)+1 by omega, iterate_succ_apply', R1, rt2]
  have R3 : shortcutStep^[15+3*m+3] (3*c-1)=2*z+1 := by
    rw [show 15+3*m+3=(15+3*m+2)+1 by omega, iterate_succ_apply', R2, rt3]
  have R4 : shortcutStep^[15+3*m+4] (3*c-1)=3*z+2 := by
    rw [show 15+3*m+4=(15+3*m+3)+1 by omega, iterate_succ_apply', R3, rt4]
  have leftSuf : ∀ r, 1 ≤ r → r ≤ 4 → ∀ X, shortcutStep^[15+3*m+r] (c-1)=X →
      2*X+5=1*(3^(7+2*m)*v) ∨ 4*X+13=3*(3^(7+2*m)*v) ∨ 8*X+13=3*(3^(7+2*m)*v) ∨
        16*X+13=3*(3^(7+2*m)*v) := by
    intro r r1 r4 X hX
    interval_cases r <;> simp only [L1, L2, L3, L4] at hX <;> omega
  have rightSuf : ∀ r, 1 ≤ r → r ≤ 4 → ∀ X, shortcutStep^[15+3*m+r] (3*c-1)=X →
      2*X+7=1*(3^(7+2*m)*v) ∨ 4*X+7=1*(3^(7+2*m)*v) ∨ 8*X+7=1*(3^(7+2*m)*v) ∨
        16*X+13=3*(3^(7+2*m)*v) := by
    intro r r1 r4 X hX
    interval_cases r <;> simp only [R1, R2, R3, R4] at hX <;> omega
  rcases le_or_gt i (15+3*m) with hiD | hiD <;> rcases le_or_gt j (15+3*m) with hjD | hjD
  · -- both clocks in the signed range
    exact early i j hiD hjD meet
  · -- old left clock against a suffix right clock
    obtain ⟨s, rfl⟩ : ∃ s, j = 15+3*m+s := ⟨j-(15+3*m), by omega⟩
    have old := replayAt left_pos hiD
    rw [←left] at old
    generalize hP : (1*3^(i-evens i 108))*2^(15+3*m-i) = P at old
    generalize hX : shortcutStep^[i] (c-1) = X at old meet
    have suf := rightSuf s (by omega) (by omega) X meet.symm
    rcases Nat.eq_zero_or_pos i with rfl | ipos
    · have x0 : C^[0] 108 = 108 := rfl
      rw [x0] at old
      have hP0 : P = 2^(15+3*m) := by rw [←hP]; simp [evens]
      rcases suf with e | e | e | e
      · exact mixed one_pos old e (one_dvd _) (one_dvd _) (by omega) (by omega) (by omega) (by omega)
      · exact mixed one_pos old e (one_dvd _) (one_dvd _) (by omega) (by omega) (by omega) (by omega)
      · exact mixed one_pos old e (one_dvd _) (one_dvd _) (by omega) (by omega) (by omega) (by omega)
      · have e1 : (16*P)*v=16*(P*v) := by ring
        have e2 : (3*3^(7+2*m))*v=3*(3^(7+2*m)*v) := by ring
        have res := forced (v:=v) (d:=1715) one_pos (one_dvd (16*P)) (one_dvd (3*3^(7+2*m)))
          (by omega) (by omega) (by omega)
        rw [hP0] at res
        have := three_pow_mod (7+2*m)
        omega
    · have xb := left_small i ipos
      rcases suf with e | e | e | e <;>
        exact mixed one_pos old e (one_dvd _) (one_dvd _) (by omega) (by omega) (by omega) (by omega)
  · -- suffix left clock against an old right clock
    obtain ⟨s, rfl⟩ : ∃ s, i = 15+3*m+s := ⟨i-(15+3*m), by omega⟩
    generalize hX : shortcutStep^[j] (3*c-1) = X at meet
    have suf := leftSuf s (by omega) (by omega) X meet
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | h3
    · have old := replayAt right_pos (Nat.zero_le (15+3*m))
      rw [←right, hX, show C^[0] 322 = 322 from rfl] at old
      generalize hP : (3*3^(0-evens 0 322))*2^(15+3*m-0) = P at old
      have hP0 : P = 3*2^(15+3*m) := by rw [←hP]; simp [evens]
      have bP : 3 ∣ P := by rw [hP0]; exact dvd_mul_right 3 _
      rcases suf with e | e | e | e
      · exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d3 _) (by omega) (by omega)
          (by omega) (by omega)
      · exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d3 _) (by omega) (by omega)
          (by omega) (by omega)
      · exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d3 _) (by omega) (by omega)
          (by omega) (by omega)
      · have e1 : (16*P)*v=16*(P*v) := by ring
        have e2 : (3*3^(7+2*m))*v=3*(3^(7+2*m)*v) := by ring
        have res := forced (v:=v) (d:=5139) (by norm_num : 0 < 3) (dvd_mul_of_dvd_right bP 16)
          (dvd_mul_of_dvd_right d3 3) (by omega) (by omega) (by omega)
        rw [hP0] at res
        have := three_pow_mod (7+2*m)
        omega
    · have old := replayAt right_pos (show 1 ≤ 15+3*m by omega)
      rw [←right, hX, show C^[1] 322 = 161 by decide +kernel] at old
      generalize hP : (3*3^(1-evens 1 322))*2^(15+3*m-1) = P at old
      have bP : 3 ∣ P := by rw [←hP]; exact dvd_mul_of_dvd_left (dvd_mul_right 3 _) _
      rcases suf with e | e | e | e <;>
        exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d3 _) (by omega) (by omega)
          (by omega) (by omega)
    · have old := replayAt right_pos (show 2 ≤ 15+3*m by omega)
      rw [←right, hX, show C^[2] 322 = 241 by decide +kernel] at old
      generalize hP : (3*3^(2-evens 2 322))*2^(15+3*m-2) = P at old
      have bP : 9 ∣ P := by
        rw [←hP]; exact dvd_mul_of_dvd_left (by decide +kernel : 9 ∣ 3*3^(2-evens 2 322)) _
      rcases suf with e | e | e | e <;>
        exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d9 _) (by omega) (by omega)
          (by omega) (by omega)
    · have three := replayAt right_pos (show 3 ≤ 15+3*m by omega)
      rw [←right, show C^[3] 322 = 361 by decide +kernel,
        show 3*3^(3-evens 3 322) = 27 by decide +kernel] at three
      have big : v ≤ 2^(15+3*m-3)*v := Nat.le_mul_of_pos_left _ (by positivity)
      have pos3 : 361 < 2^(15+3*m-3)*v*27 := by omega
      have start3 : shortcutStep^[3] (3*c-1)=2^(15+3*m-3)*v*27-361 := by
        have : 27*2^(15+3*m-3)*v=2^(15+3*m-3)*v*27 := by ring
        omega
      have old := replayAt pos3 (show j-3 ≤ 15+3*m-3 by omega)
      rw [←start3, ←iterate_add_apply, Nat.sub_add_cancel h3, hX] at old
      generalize hP : (27*3^(j-3-evens (j-3) 361))*2^(15+3*m-3-(j-3)) = P at old
      have bP : 27 ∣ P := by rw [←hP]; exact dvd_mul_of_dvd_left (dvd_mul_right 27 _) _
      have xb : C^[j-3] 361 ≤ 1216 := right_bound (j-3)
      rcases suf with e | e | e | e <;>
        exact mixed (by norm_num) old e bP (dvd_mul_of_dvd_right d27 _) (by omega) (by omega)
          (by omega) (by omega)
  · -- both clocks in the suffix
    obtain ⟨r, rfl⟩ : ∃ r, i = 15+3*m+r := ⟨i-(15+3*m), by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, j = 15+3*m+s := ⟨j-(15+3*m), by omega⟩
    have r1 : 1 ≤ r := by omega
    have r4 : r ≤ 4 := by omega
    have s1 : 1 ≤ s := by omega
    have s4 : s ≤ 4 := by omega
    interval_cases r <;> interval_cases s <;> simp only [L1, L2, L3, L4, R1, R2, R3, R4] at meet <;>
      omega

#print axioms exact_square

end CollatzConjecture.SignedTowerExactSquare
