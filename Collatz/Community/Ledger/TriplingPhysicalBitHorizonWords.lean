import Collatz.Community.Ledger.TriplingMixedInverseWalletSlope

/-! Ordinary shortcut trajectories for a prescribed word and both original upper
endpoints. The word lists steps in forward order; true means odd. -/
namespace CollatzConjecture.TriplingPhysicalBitHorizonWords
open Function

def odds : List Bool → ℕ
  | [] => 0
  | false :: w => odds w
  | true :: w => odds w + 1

def offset : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3^(odds w) + 2 * offset w

def Route : List Bool → ℕ → ℕ → Prop
  | [], y, X => y = X
  | false :: w, y, X => ∃ x, y = 2*x ∧ Route w x X
  | true :: w, y, X => ∃ x, 3*y+1 = 2*x ∧ Route w x X

private theorem split {o A Y C : ℕ} :
    2*A = 3^o*Y + 2*C ↔ ∃ x, Y = 2*x ∧ A = 3^o*x+C := by
  constructor
  · intro eqn
    have dvd : 2 ∣ 3^o*Y := by omega
    obtain ⟨x,y⟩ := ((by decide : Nat.Coprime 2 3).pow_right o).dvd_of_dvd_mul_left dvd
    refine ⟨x,y,?_⟩
    rw [y] at eqn
    nlinarith only [eqn]
  · rintro ⟨x,rfl,rfl⟩
    ring

/-- No parity relaxation: an affine equality for a natural source recognizes precisely the chosen word. -/
theorem route_iff (w : List Bool) (y X : ℕ) :
    Route w y X ↔ 2^w.length * X = 3^(odds w)*y + offset w := by
  induction w generalizing y with
  | nil => simp [Route, odds, offset, eq_comm]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [Route, odds, offset, List.length_cons, pow_succ]
      rw [show 2^w.length*2*X = 2*(2^w.length*X) by ring,split]
      simp only [ih]
    | true =>
      simp only [Route, odds, offset, List.length_cons, pow_succ]
      rw [show 2^w.length*2*X = 2*(2^w.length*X) by ring,
        show 3^(odds w)*3*y + (3^(odds w)+2*offset w) = 3^(odds w)*(3*y+1)+2*offset w by ring, split]
      simp only [ih]

theorem offset_bound (w : List Bool) : offset w < 2^w.length * 3^(odds w) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false =>
      simp only [offset,odds,List.length_cons,pow_succ]
      nlinarith only [ih]
    | true =>
      have h : 3^(odds w) ≤ 2^w.length*3^(odds w) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      simp only [offset,odds,List.length_cons,pow_succ]
      nlinarith only [ih,h]

theorem odds_le (w : List Bool) : odds w ≤ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false => exact ih.trans (Nat.le_succ _)
    | true => exact Nat.succ_le_succ ih

theorem itinerary {w : List Bool} {y X : ℕ} (route : Route w y X) :
    shortcutStep^[w.length] y=X ∧ shortcutOddCount w.length y=odds w := by
  induction w generalizing y with
  | nil => exact ⟨route,rfl⟩
  | cons b w ih =>
    have take {x : ℕ} (u : Route w x X) (next : shortcutStep y=x) :
        shortcutStep^[w.length+1] y=X := by rw [iterate_succ_apply,next];exact (ih u).1
    cases b with
    | false =>
      obtain ⟨x,yx,u⟩ := route
      have e : Even y := Nat.even_iff.mpr (by omega)
      have next : shortcutStep y=x := by rw [shortcutStep,ite_eq_left e];omega
      exact ⟨take u next,by simpa [shortcutOddCount,odds,e,next] using (ih u).2⟩
    | true =>
      obtain ⟨x,yx,u⟩ := route
      have e : ¬Even y := by rw [Nat.even_iff];omega
      have next : shortcutStep y=x := by rw [shortcutStep,ite_eq_right e];omega
      exact ⟨take u next,by simp [shortcutOddCount,odds,e,next,(ih u).2]⟩

/-- Uniform count gate for every actual weak-wallet trajectory within the original bit horizon. -/
theorem actual_gain {a B y m : ℕ} (endpt : 3 ≤ a) (bp : 0 < B) (wallet : 196609*y ≤ B)
    (clock : m ≤ B.log2+1) (path : shortcutStep^[m] y=a*B-1) :
    2^m ≤ 3^(shortcutOddCount m y) := by
  let o := shortcutOddCount m y
  have p : 2^m ≤ 2*B := calc
    _ ≤ 2^(B.log2+1) := Nat.pow_le_pow_right (by decide) clock
    _ = 2*2^B.log2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_log2 (by omega : B ≠ 0)).mp (Nat.le_refl B.log2))
  have e := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.sub_le m o)
  have bound := TriplingMixedInverseWalletSlope.mixed_affine_bound m y
  change 2^m*(shortcutStep^[m] y+1) ≤ 3^o*y+3^o*2^(m-o) at bound
  have ap : 0 < a := by omega
  rw [path,Nat.sub_add_cancel (Nat.mul_pos ap bp),←Nat.mul_add] at bound
  have sum : y+2^(m-o) ≤ 3*B := by omega
  have right := Nat.mul_le_mul_left (3^o) sum
  have left := Nat.mul_le_mul_left (2^m) (Nat.mul_le_mul_right B endpt)
  apply Nat.le_of_mul_le_mul_right (c:=3*B) _ (by positivity)
  nlinarith only [left,bound,right]

/-- When B exceeds K*3^m, integrality and the slope decide all genuine priced words. -/
theorem exact_large {a B K : ℕ} (w : List Bool) (ap : 0 < a) (kp : 0 < K) (bp : 0 < B)
    (large : K*3^w.length < B) :
    (∃ y, 0 < y ∧ K*y ≤ B ∧ Route w y (a*B-1)) ↔
     (2^w.length*(a*B-1) ≡ offset w [MOD 3^(odds w)]) ∧ a*K*2^w.length ≤ 3^(odds w) := by
  have part : 3^(odds w)*2^(w.length-odds w) ≤ 3^w.length := calc
    _ ≤ 3^(odds w)*3^(w.length-odds w) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (odds_le w)]
  have big := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K part) large
  have threshold {y : ℕ} (u : Route w y (a*B-1)) :
      (K*y ≤ B ↔ a*K*2^w.length ≤ 3^(odds w)) := by
    obtain ⟨path,odd⟩ := itinerary u
    have econ := (TriplingMixedInverseWalletSlope.priced_affine_orbit ap kp bp path (by simpa only [odd,Nat.mul_assoc] using big)).2
    simpa only [odd] using econ
  constructor
  · rintro ⟨y,yp,fee,route⟩
    refine ⟨?_,(threshold route).mp fee⟩
    rw [(route_iff ..).mp route,Nat.ModEq, Nat.add_mod]
    simp
  · rintro ⟨phase,fee⟩
    have hy : 3^(odds w) < B := calc
      _ ≤ 3^w.length := Nat.pow_le_pow_right (by decide) (odds_le w)
      _ ≤ K*3^w.length := Nat.le_mul_of_pos_left _ kp
      _ < B := large
    have Xlarge : 3^(odds w) ≤ a*B-1 := by
      have := Nat.le_mul_of_pos_left B ap
      omega
    have lower := (offset_bound w).trans_le (Nat.mul_le_mul_left (2^w.length) Xlarge)
    obtain ⟨y,yd⟩ := (Nat.modEq_iff_dvd' lower.le).mp phase.symm
    have eqn : 2^w.length*(a*B-1)=3^(odds w)*y+offset w := by omega
    have u := (route_iff ..).mpr eqn
    have yp : 0 < y := by
      by_contra stop
      have yz : y = 0 := by omega
      rw [yz,Nat.mul_zero,Nat.zero_add] at eqn
      omega
    exact ⟨y,yp,(threshold u).mpr fee,u⟩

#print axioms route_iff
#print axioms actual_gain
#print axioms exact_large
end CollatzConjecture.TriplingPhysicalBitHorizonWords
