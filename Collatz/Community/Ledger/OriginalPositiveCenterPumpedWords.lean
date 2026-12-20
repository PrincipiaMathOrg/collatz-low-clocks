import Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier

/-! # Direct returns with a repeated ordinary parity block

For any prescribed prefix, repeated block and suffix, a single ternary
precision and size threshold work for every repetition count at both
positive centers. Words list ordinary shortcut steps in forward order.
-/
namespace CollatzConjecture.OriginalPositiveCenterPumpedWords

open TriplingPhysicalBitHorizonWords (Route odds offset route_iff)
open OriginalSinglePairReduction (upper)
open OriginalGradeTwoInverseBarrier (pull odd_cost)
open private upper_phase from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private odds_append route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-- Repeat the same parity block and keep both outside words fixed. -/
def word (u v w : List Bool) (m : ℕ) : List Bool :=
  u ++ (List.replicate m v).flatten ++ w

private abbrev copies (v : List Bool) (m : ℕ) := (List.replicate m v).flatten

private theorem stats (v : List Bool) (m : ℕ) :
    (copies v m).length = v.length*m ∧ odds (copies v m) = odds v*m := by
  induction m with
  | zero => simp [copies, odds]
  | succ m ih =>
    rw [show copies v (m+1) = v ++ copies v m by simp [copies, List.replicate_succ]]
    rw [List.length_append, odds_append, ih.1, ih.2, Nat.mul_succ, Nat.mul_succ]
    omega

private theorem count_word (u v w : List Bool) (m : ℕ) :
    odds (word u v w m) = odds u + odds v*m + odds w := by
  simp only [word, odds_append, (stats v m).2]

private theorem suffix_scales (v w : List Bool) (m : ℕ) :
    2^(copies v m ++ w).length = (2^v.length)^m * 2^w.length ∧
    3^(odds (copies v m ++ w)) = (3^(odds v))^m * 3^(odds w) := by
  rw [List.length_append, odds_append, (stats v m).1, (stats v m).2, pow_add, pow_add,
    pow_mul, pow_mul]
  exact ⟨rfl,rfl⟩

/-- An explicit integer exponent separates any two distinct positive
integer slopes by a prescribed factor. -/
private theorem power_gap {a b : ℕ} (ap : 0<a) (larger : a<b) (k : ℕ) :
    k*a^(a*k) < b^(a*k) := by
  have growth (n : ℕ) : a^n*(a+n) ≤ a*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step : a*(a+(n+1)) ≤ (a+n)*b := by
        have h := Nat.mul_le_mul_left (a+n) (show a+1≤b by omega)
        nlinarith only [h, Nat.zero_le n]
      calc
        a^(n+1)*(a+(n+1)) = a^n*(a*(a+(n+1))) := by ring
        _ ≤ a^n*((a+n)*b) := Nat.mul_le_mul_left _ step
        _ = (a^n*(a+n))*b := by ring
        _ ≤ (a*b^n)*b := Nat.mul_le_mul_right _ ih
        _ = a*b^(n+1) := by ring
  apply Nat.lt_of_mul_lt_mul_left (a:=a)
  calc
    a*(k*a^(a*k)) = a^(a*k)*(a*k) := by ring
    _ < a^(a*k)*(a+a*k) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ a*b^(a*k) := growth _

private theorem tail_split {u v w : List Bool} {m n c t : ℕ} (room : n ≤ m)
    (route : Route (word u v w m) c t) :
    ∃ x y, Route u c x ∧ Route (copies v (m-n)) x y ∧ Route (copies v n ++ w) y t := by
  have split : copies v m = copies v (m-n) ++ copies v n := by
    rw [←List.flatten_append, ←List.replicate_add, Nat.sub_add_cancel room]
  have path : Route (u ++ (copies v (m-n) ++ (copies v n ++ w))) c t := by
    simpa only [word, split, List.append_assoc] using route
  obtain ⟨x,first,rest⟩ := (route_append ..).mp path
  obtain ⟨y,middle,last⟩ := (route_append ..).mp rest
  exact ⟨x,y,first,middle,last⟩

private theorem route_positive {u : List Bool} {x y : ℕ} (xp : 0<x) (route : Route u x y) :
    0<y := by
  by_contra! zero
  have eqn := (route_iff ..).mp route
  rw [show y=0 by omega, Nat.mul_zero] at eqn
  have pos : 0<3^(odds u)*x := by positivity
  omega

/-- When a block contracts, its offset is a common upper bound for
the fixed contribution at every intermediate repetition. -/
private theorem ceiling {v : List Bool} (contract : 3^(odds v)<2^v.length)
    (n : ℕ) {x y J : ℕ} (start : x≤J) (constant : offset v≤J)
    (route : Route (copies v n) x y) : y≤J := by
  induction n generalizing x with
  | zero =>
    have eqn : x=y := route
    omega
  | succ n ih =>
    have path : Route (v ++ copies v n) x y := by simpa [copies, List.replicate_succ] using route
    obtain ⟨z,one,rest⟩ := (route_append ..).mp path
    apply ih (x:=z) _ rest
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^v.length)
    calc
      2^v.length*z = 3^(odds v)*x+offset v := (route_iff ..).mp one
      _ ≤ 3^(odds v)*J+J := Nat.add_le_add (Nat.mul_le_mul_left _ start) constant
      _ = (3^(odds v)+1)*J := by ring
      _ ≤ 2^v.length*J := Nat.mul_le_mul_right _ contract

/-- The assertion uses either unadvanced target arm and the actual
positive, admitted child as the source of the ordinary parity word. -/
def Excludes (u v w : List Bool) (H L : ℕ) : Prop :=
  ∀ {b Y C t : ℕ}, (b=1 ∨ b=19) → L<Y → Y ≡ b [MOD 3^H] → ∀ m,
    0<C → C%9=1 → C<Y → (t=Y ∨ t=upper Y) → ¬Route (word u v w m) C t

private def budget (u v w : List Bool) (n : ℕ) := odds u + odds v*n + odds w

private theorem combine (u v w : List Bool) (n L : ℕ)
    (long : ∀ {b Y C t m : ℕ}, (b=1 ∨ b=19) → max 19 L<Y →
      Y ≡ b [MOD 3^(budget u v w n+2)] → n ≤ m → 0<C → C<Y →
      (t=Y ∨ t=upper Y) → ¬Route (word u v w m) C t) :
    Excludes u v w (budget u v w n+2) (max 19 L) := by
  intro b Y C t sector large phase m pos adm smaller arm route
  by_cases room : n ≤ m
  · exact long sector large phase room pos smaller arm route
  · have scope : b≤Y := by have := le_max_left 19 L; omega
    have guard := odd_cost sector scope phase pos adm smaller arm route
    have msmall := Nat.mul_le_mul_left (odds v) (show m≤n by omega)
    rw [count_word] at guard
    unfold budget at guard
    omega

private theorem expanding (u v w : List Bool) (gain : 2^v.length<3^(odds v)) :
    ∃ H L, Excludes u v w H L := by
  let factor := 2^w.length*170
  let n := 2^v.length*factor
  let z := copies v n ++ w
  have gap := power_gap (by positivity : 0<2^v.length) gain factor
  have more : 2^z.length*170 < 3^(odds z) := by
    obtain ⟨a,q⟩ := suffix_scales v w n
    change 2^(copies v n ++ w).length*170 < 3^(odds (copies v n ++ w))
    rw [a,q]
    calc
      (2^v.length)^n*2^w.length*170 = factor*(2^v.length)^n := by dsimp only [factor]; ring
      _ < (3^(odds v))^n := gap
      _ ≤ (3^(odds v))^n*3^(odds w) := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨_,_,combine u v w n 0 ?_⟩
  intro b Y C t m sector large phase room pos _ arm route
  have scope : b≤Y := by omega
  have bp : 0<b := by omega
  obtain ⟨x,y,first,middle,last⟩ := tail_split room route
  have yp := route_positive (route_positive pos first) middle
  have count : odds z ≤ budget u v w n := by
    dsimp only [z, budget]
    rw [odds_append, (stats v n).2]
    omega
  obtain ⟨d, dp, dsmall, dt, digits⟩ :
      ∃ d, 0<d ∧ d≤170 ∧ d≤t ∧ t ≡ d [MOD 3^(budget u v w n+2)] := by
    rcases arm with rfl | rfl
    · exact ⟨b,bp,by omega,scope,phase⟩
    · refine ⟨upper b,?_,?_,?_,upper_phase bp scope phase⟩ <;> unfold upper <;> omega
  obtain ⟨j,jp,atCenter,_,_⟩ := pull dp dt digits yp last count
  have balance := (route_iff z j d).mp atCenter
  have low : 3^(odds z) ≤ 2^z.length*d :=
    (Nat.le_mul_of_pos_right _ jp).trans (by rw [balance]; omega)
  exact more.not_ge (low.trans (Nat.mul_le_mul_left _ dsmall))

private theorem contracting (u v w : List Bool) (loss : 3^(odds v)<2^v.length) :
    ∃ H L, Excludes u v w H L := by
  let factor := 3^(odds u)*3^(odds w)
  let n := 3^(odds v)*factor
  let z := copies v n ++ w
  let L := 3^(odds z)*(offset u+offset v)+offset z
  have gap := power_gap (by positivity : 0<3^(odds v)) loss factor
  have more : 3^(odds z)*3^(odds u) < 2^z.length := by
    obtain ⟨a,q⟩ := suffix_scales v w n
    change 3^(odds (copies v n ++ w))*3^(odds u) < 2^(copies v n ++ w).length
    rw [a,q]
    calc
      (3^(odds v))^n*3^(odds w)*3^(odds u) = factor*(3^(odds v))^n := by
        dsimp only [factor]; ring
      _ < (2^v.length)^n := gap
      _ ≤ (2^v.length)^n*2^w.length := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨_,_,combine u v w n L ?_⟩
  intro b Y C t m _ large _ room _ smaller arm route
  obtain ⟨x,y,first,middle,last⟩ := tail_split room route
  have xb : x ≤ 3^(odds u)*Y+offset u := calc
    x ≤ 2^u.length*x := Nat.le_mul_of_pos_left _ (by positivity)
    _ = 3^(odds u)*C+offset u := (route_iff ..).mp first
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ smaller.le) _
  have yb : y ≤ 3^(odds u)*Y+(offset u+offset v) :=
    ceiling loss _ (by omega) (by omega) middle
  have target : Y≤t := by
    rcases arm with rfl | rfl
    · exact le_rfl
    · unfold upper
      omega
  have scaled : 2^z.length*Y ≤ (3^(odds z)*3^(odds u))*Y + L := calc
    _ ≤ 2^z.length*t := Nat.mul_le_mul_left _ target
    _ = 3^(odds z)*y+offset z := (route_iff z y t).mp last
    _ ≤ 3^(odds z)*(3^(odds u)*Y+(offset u+offset v))+offset z :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ yb) _
    _ = _ := by dsimp only [L]; ring
  have imposs := (Nat.mul_le_mul_right Y (show 3^(odds z)*3^(odds u)+1≤2^z.length from more)).trans scaled
  rw [Nat.add_mul, Nat.one_mul] at imposs
  have := le_max_right 19 L
  omega

/-- Every fixed prefix, repeatable block and suffix has a uniform
exclusion neighborhood at both 1 and 19, even for arbitrarily many
repetitions. The precision and size bound depend only on these words. -/
theorem uniform (u v w : List Bool) : ∃ H L, Excludes u v w H L := by
  by_cases empty : v=[]
  · subst v
    refine ⟨odds u+odds w+2,19,?_⟩
    intro b Y C t sector large phase m pos adm smaller arm route
    have guard := odd_cost sector (by omega) phase pos adm smaller arm route
    rw [count_word] at guard
    simp [odds] at guard
  · have parity : 3^(odds v) ≠ 2^v.length := by
      obtain ⟨i,hi⟩ : ∃ i, v.length=i+1 := by
        cases v with
        | nil => contradiction
        | cons b vs => exact ⟨vs.length,rfl⟩
      have odd : 3^(odds v) ≡ 1 [MOD 2] := by
        simpa only [one_pow] using (show 3≡1 [MOD 2] by decide).pow (odds v)
      intro eqn
      change 3^(odds v)%2=1 at odd
      rw [eqn,hi,pow_succ] at odd
      omega
    rcases lt_or_gt_of_ne parity with lower | larger
    · exact contracting u v w lower
    · exact expanding u v w larger

#print axioms uniform
end CollatzConjecture.OriginalPositiveCenterPumpedWords
