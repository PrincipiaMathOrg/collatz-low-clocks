import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! Composable ordinary shortcut words for the two arms of an original
sparse query. Their prefix bounds are affine slope inequalities. -/
namespace CollatzConjecture.OriginalSparsePairedWords

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff itinerary)

theorem odds_append (a b : List Bool) : odds (a++b)=odds a+odds b := by
  induction a with
  | nil => simp [odds]
  | cons s a ih => cases s <;> simp [odds,ih,Nat.add_right_comm]

theorem offset_append (a b : List Bool) :
    offset (a++b)=3^(odds b)*offset a+2^a.length*offset b := by
  induction a with
  | nil => simp [odds,offset]
  | cons s a ih =>
    cases s <;> simp only [List.cons_append,List.length_cons,offset,odds,odds_append,ih,pow_add,pow_succ] <;> ring

theorem route_append_iff (a b : List Bool) (x y : ℕ) :
    Route (a++b) x y ↔ ∃ z, Route a x z ∧ Route b z y := by
  induction a generalizing x with
  | nil => simp [Route]
  | cons s a ih =>
    cases s <;> simp only [List.cons_append,Route,ih] <;>
      constructor
    all_goals first
      | rintro ⟨t,ht,z,hz,tail⟩; exact ⟨z,⟨t,ht,hz⟩,tail⟩
      | rintro ⟨z,⟨t,ht,hz⟩,tail⟩; exact ⟨t,ht,z,hz,tail⟩

def slope (w : List Bool) : ℚ := (3:ℚ)^(odds w)/2^w.length

theorem slope_pos (w : List Bool) : 0 < slope w := by unfold slope; positivity

theorem slope_append (a b : List Bool) : slope (a++b)=slope a*slope b := by
  simp only [slope,odds_append,List.length_append,pow_add,mul_div_mul_comm]

def PrefixFloor (w : List Bool) (p : ℚ) : Prop := ∀ i ≤ w.length, p ≤ slope (w.take i)

theorem prefix_floor_append {a b : List Bool} {p A B : ℚ}
    (left : PrefixFloor a A) (right : PrefixFloor b B)
    (la : p ≤ A) (rb : p ≤ slope a*B) : PrefixFloor (a++b) p := by
  intro i hi
  by_cases first : i ≤ a.length
  · rw [List.take_append_of_le_length first]
    exact la.trans (left i first)
  · have tail : i-a.length ≤ b.length := by rw [List.length_append] at hi; omega
    rw [List.take_append, List.take_of_length_le (by omega), slope_append]
    exact rb.trans (mul_le_mul_of_nonneg_left (right _ tail) (slope_pos a).le)

def repeatWord (w : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => w++repeatWord w n

theorem repeatWord_slope (w : List Bool) (n : ℕ) : slope (repeatWord w n)=(slope w)^n := by
  induction n with
  | zero => simp [repeatWord,slope,odds]
  | succ n ih => simp [repeatWord,slope_append,ih,pow_succ,mul_comm]

theorem repeat_floor_grow (w : List Bool) (n : ℕ) {p : ℚ}
    (limit : p ≤ 1) (hf : PrefixFloor w p) (grow : 1 ≤ slope w) (nonneg : 0 ≤ p) :
    PrefixFloor (repeatWord w n) p := by
  induction n with
  | zero =>
    intro i _
    simpa [repeatWord,slope,odds] using limit
  | succ n ih =>
    exact prefix_floor_append hf ih le_rfl (by simpa using mul_le_mul_of_nonneg_right grow nonneg)

theorem repeat_floor_shrink (w : List Bool) (n : ℕ) {p : ℚ}
    (limit : p ≤ 1) (hf : PrefixFloor w (p*slope w))
    (shrink : slope w ≤ 1) (nonneg : 0 ≤ p) :
    PrefixFloor (repeatWord w n) (p*(slope w)^n) := by
  induction n with
  | zero =>
    intro i _
    simpa [repeatWord,slope,odds] using limit
  | succ n ih =>
    have powBound := pow_le_one₀ (slope_pos w).le shrink (n := n)
    have pn : 0 ≤ p*slope w := mul_nonneg nonneg (slope_pos w).le
    have le : p*(slope w)^(n+1) ≤ p*slope w := by
      calc p*(slope w)^(n+1) = (p*slope w)*(slope w)^n := by rw [pow_succ]; ring
           _ ≤ _ := mul_le_of_le_one_right pn powBound
    change PrefixFloor (w++repeatWord w n) _
    refine prefix_floor_append hf ih le ?_
    rw [pow_succ]
    apply le_of_eq
    ring

theorem lower_of_prefix {w : List Bool} {x y i : ℕ} {p : ℚ}
    (path : Route w x y) (floor : PrefixFloor w p) (i_le : i ≤ w.length) :
    p*(x:ℚ) ≤ (shortcutStep^[i] x : ℚ) := by
  have pre : (w.take i).length=i := by simp [List.length_take, Nat.min_eq_left i_le]
  rw [← List.take_append_drop i w,route_append_iff] at path
  obtain ⟨z,prefixPath,_⟩ := path
  have toZ := (itinerary prefixPath).1
  rw [pre] at toZ
  have exactEquation := (route_iff (w.take i) x z).mp prefixPath
  have major : 3^(odds (w.take i))*x ≤ 2^(w.take i).length*z := by omega
  have cast : (3:ℚ)^(odds (w.take i))*(x:ℚ) ≤ 2^(w.take i).length*(z:ℚ) := by
    exact_mod_cast major
  have arr : slope (w.take i)*(x:ℚ) ≤ (z:ℚ) := by
    unfold slope
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (z:ℚ)])
  rw [toZ]
  exact (mul_le_mul_of_nonneg_right (floor i i_le) (by positivity)).trans arr

structure Block where
  lo : List Bool
  hi : List Bool
  hi_length : hi.length=lo.length
  hi_odds : odds hi=odds lo
  paired : offset hi+2^lo.length=9*offset lo+3^(odds lo)

def Block.empty : Block := ⟨[],[],rfl,rfl,by decide⟩

def Block.append (a b : Block) : Block where
  lo := a.lo++b.lo
  hi := a.hi++b.hi
  hi_length := by simp [a.hi_length,b.hi_length]
  hi_odds := by simp [odds_append,a.hi_odds,b.hi_odds]
  paired := by
    rw [offset_append,offset_append,List.length_append,odds_append,a.hi_length,b.hi_odds,pow_add,pow_add]
    have left := congrArg (3^(odds b.lo)*·) a.paired
    have right := congrArg (2^a.lo.length*·) b.paired
    nlinarith only [left,right]

def Block.repeat (a : Block) : ℕ → Block
  | 0 => .empty
  | n+1 => a.append (a.repeat n)

theorem Block.repeat_length (a : Block) (n : ℕ) : (a.repeat n).lo.length=a.lo.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Block.repeat,append,ih,Nat.mul_succ, add_comm]

theorem Block.repeat_odds (a : Block) (n : ℕ) : odds (a.repeat n).lo=odds a.lo*n := by
  induction n with
  | zero => simp [Block.repeat,empty,odds]
  | succ n ih => simp [Block.repeat,append,odds_append,ih,Nat.mul_succ,add_comm]

theorem Block.repeat_slope (a : Block) (n : ℕ) : slope (a.repeat n).lo=(slope a.lo)^n := by
  induction n with
  | zero => simp [Block.repeat,empty,slope,odds]
  | succ n ih => simp [Block.repeat,append,slope_append,ih,pow_succ,mul_comm]

theorem Block.slope_hi (a : Block) : slope a.hi=slope a.lo := by
  simp [slope,a.hi_length,a.hi_odds]

theorem Block.repeat_lo (a : Block) (n : ℕ) : (a.repeat n).lo = repeatWord a.lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Block.repeat,append,repeatWord,ih]

theorem Block.repeat_hi (a : Block) (n : ℕ) : (a.repeat n).hi = repeatWord a.hi n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Block.repeat,append,repeatWord,ih]

theorem Block.routes {a : Block} {x y : ℕ} (xpos : 0 < x) (ypos : 0 < y)
    (eqn : 2^a.lo.length*y=3^(odds a.lo)*x+offset a.lo) :
    Route a.lo x y ∧ Route a.hi (9*x-1) (9*y-1) := by
  refine ⟨(route_iff _ _ _).mpr eqn,(route_iff _ _ _).mpr ?_⟩
  rw [a.hi_length,a.hi_odds]
  have nx : 9*x-1+1=9*x := by omega
  have ny : 9*y-1+1=9*y := by omega
  have nX := congrArg (3^(odds a.lo)*·) nx
  have nY := congrArg (2^a.lo.length*·) ny
  simp only [mul_add,mul_one] at nX nY
  nlinarith only [eqn,a.paired,nX,nY]

#print axioms Block.routes
#print axioms lower_of_prefix
#print axioms repeat_floor_grow
#print axioms repeat_floor_shrink

end CollatzConjecture.OriginalSparsePairedWords
