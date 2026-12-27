import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.WidePaidShortPaths
import Collatz.Ledger.SignedFiveAdaptive

/-! # First ordinary contacts with an all-odd tower

A smaller starting value reaching the top of a height-`k` tower either
agrees with the tower one step earlier or enters by an even branch. In
the latter case the incoming orbit uses at least `k+1` odd letters and
at least `(k+3)/2` even letters. The clocks of the two orbits are independent.
-/
namespace CollatzConjecture.OriginalOddTowerFirstContact

open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le itinerary)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
open private take_suffix from Collatz.Community.Ledger.WidePaidShortPaths
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
local notation "T" => shortcutStep
set_option Elab.async false

private theorem ratio {a b : ℕ} (le : a ≤ b) : 3^a*2^b ≤ 2^a*3^b := by
  obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add]
  calc
    _ = (2^a*3^a)*2^q := by ring
    _ ≤ (2^a*3^a)*3^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) q)
    _ = _ := by ring

/-- Exact upper growth budget in the plus-one coordinate, counting only odd steps. -/
theorem growth (j y : ℕ) : let h:=shortcutOddCount j y
    2^h*(T^[j] y+1) ≤ 3^h*(y+1) := by
  let h:=shortcutOddCount j y
  change 2^h*(T^[j] y+1) ≤ 3^h*(y+1)
  apply Nat.le_of_mul_le_mul_left (c:=2^(j-h)) _ (by positivity)
  have form:=TriplingMixedInverseWalletSlope.mixed_affine_bound j y
  have le : h ≤ j := shortcutOddCount_le ..
  calc
    _ = 2^j*(T^[j] y+1) := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel le]
    _ ≤ 3^h*y+3^h*2^(j-h) := form
    _ ≤ 3^h*(2^(j-h)*y)+3^h*2^(j-h) := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))) _
    _ = _ := by ring

/-- Even steps never increase the plus-one coordinate. Reaching the same
top from below therefore takes strictly more than the tower's odd count. -/
theorem more_odds {k u j y : ℕ} (positive : 0<u) (small : y<2^k*u-1)
    (hit : T^[j] y=3^k*u-1) : k<shortcutOddCount j y := by
  let h:=shortcutOddCount j y
  have upper:=growth j y
  change 2^h*(T^[j] y+1) ≤ 3^h*(y+1) at upper
  rw [hit,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity) : 1 ≤ 3^k*u)] at upper
  have strict : (2^h*3^k)*u < (3^h*2^k)*u := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact upper.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega : y+1<2^k*u) (by positivity))
  by_contra! bad
  exact (Nat.lt_of_mul_lt_mul_right strict).not_ge (ratio bad)

/-- Integer weights for the positive displacement from the signed fixed
point. The three small values account for the only exceptions to
`2*r+1 ≤ (9/4)*r` in a reverse even step. -/
private def weight (r : ℕ) : ℕ := if r=1 then 6 else if r=2 then 8 else if r=3 then 12 else 3*r

private theorem weight_ge {r : ℕ} (large : 1<r) : 8 ≤ weight r := by
  unfold weight;split_ifs <;> omega

private theorem weight_even {r : ℕ} (positive : 0<r) : 4*weight (2*r+1) ≤ 9*weight r := by
  unfold weight;split_ifs <;> omega

private theorem weight_odd (v : ℕ) : 3*weight (2*v) ≤ 2*weight (3*v) := by
  unfold weight;split_ifs <;> omega

/-- Reverse a physical word with precisely its available ternary digits.
The returned positive displacement is an integer. The affine equation
records the same lift at the starting end of the word. -/
private theorem reverse_bound {w : List Bool} {y z r v : ℕ} (path : Route w y z)
    (positive : 0<r) (address : z+r+1=3^(odds w)*v) :
    ∃ R, 0<R ∧ (1<r ∨ 0<w.length → 1<R) ∧ y+R+1=2^w.length*v ∧
      (3^(odds w)*4^(w.length-odds w))*weight R ≤
      (2^(odds w)*9^(w.length-odds w))*weight r := by
  induction w using List.reverseRecOn generalizing z r v with
  | nil =>
    change y=z at path
    subst z
    refine ⟨r,positive,?_,?_,le_rfl⟩
    · simp
    · simpa [odds] using address
  | append_singleton w b ih =>
    obtain ⟨x,pre,last⟩:=(route_append w [b] y z).mp path
    have len : (w++[b]).length=w.length+1 := by simp
    have avail:=odds_le w
    cases b with
    | false =>
      obtain ⟨s,step,stop⟩:=last
      change s=z at stop
      subst s
      have num : odds (w++[false])=odds w := by rw [odds_append];rfl
      rw [num] at address ⊢
      have next : x+(2*r+1)+1=3^(odds w)*(2*v) := by
        rw [step];linear_combination 2*address
      obtain ⟨R,rp,up,loc,price⟩:=ih pre (by omega : 0<2*r+1) next
      refine ⟨R,rp,fun _ => up (.inl (by omega)),?_,?_⟩
      · rw [loc,len,pow_succ,Nat.mul_assoc]
      · rw [len,show w.length+1-odds w=(w.length-odds w)+1 by omega,pow_succ 4,pow_succ 9]
        calc
          _ = 4*((3^(odds w)*4^(w.length-odds w))*weight R) := by ring
          _ ≤ 4*((2^(odds w)*9^(w.length-odds w))*weight (2*r+1)) := Nat.mul_le_mul_left _ price
          _ = (2^(odds w)*9^(w.length-odds w))*(4*weight (2*r+1)) := by ring
          _ ≤ (2^(odds w)*9^(w.length-odds w))*(9*weight r) := Nat.mul_le_mul_left _ (weight_even positive)
          _ = _ := by ring
    | true =>
      obtain ⟨s,step,stop⟩:=last
      change s=z at stop
      subst s
      have num : odds (w++[true])=odds w+1 := by rw [odds_append];rfl
      rw [num,pow_succ' 3,Nat.mul_assoc] at address
      have div : 3∣r := by omega
      obtain ⟨d,rfl⟩:=div
      have dp : 0<d := by omega
      have next : x+2*d+1=3^(odds w)*(2*v) := by
        rw [show 3^(odds w)*(2*v)=2*(3^(odds w)*v) by ring];omega
      obtain ⟨R,rp,up,loc,price⟩:=ih pre (by omega : 0<2*d) next
      refine ⟨R,rp,fun _ => up (.inl (by omega)),?_,?_⟩
      · rw [loc,len,pow_succ,Nat.mul_assoc]
      · rw [num,len,Nat.add_sub_add_right,pow_succ 3,pow_succ 2]
        calc
          _ = 3*((3^(odds w)*4^(w.length-odds w))*weight R) := by ring
          _ ≤ 3*((2^(odds w)*9^(w.length-odds w))*weight (2*d)) := Nat.mul_le_mul_left _ price
          _ = (2^(odds w)*9^(w.length-odds w))*(3*weight (2*d)) := by ring
          _ ≤ (2^(odds w)*9^(w.length-odds w))*(2*weight (3*d)) := Nat.mul_le_mul_left _ (weight_odd d)
          _ = _ := by ring

/-- A positive top-valuation and an even final predecessor force this
price in even letters as soon as the incoming word has `k` odd letters.
The starting value here can be of any size. -/
theorem even_cost {k u n y : ℕ} (height : 0<k) (positive : 0<u)
    (last : Even (T^[n] y)) (hit : T^[n+1] y=3^k*u-1)
    (enough : k ≤ shortcutOddCount (n+1) y) : k+3 ≤ 2*(n+1-shortcutOddCount (n+1) y) := by
  have flat : shortcutOddCount (n+1) y=shortcutOddCount n y := by
    rw [shortcutOddCount_add];simp [shortcutOddCount,last]
  rw [flat] at enough ⊢
  obtain ⟨e,s,clock,count⟩:=take_suffix k n y enough
  have lastValue : T^[n] y+2=3^k*(2*u) := by
    have next:=hit
    rw [iterate_succ_apply',shortcutStep,ite_eq_left last] at next
    rw [Nat.even_iff] at last
    have pos : 0<3^k*u := by positivity
    rw [show 3^k*(2*u)=2*(3^k*u) by ring]
    omega
  obtain ⟨w,len,path⟩:=words s (T^[e] y)
  rw [←iterate_add_apply,show s+e=n by omega] at path
  have num : odds w=k := by
    have c:=(itinerary path).2.symm
    rwa [len,count] at c
  obtain ⟨R,_,larger,_,b⟩:=reverse_bound path (by decide : 0<1) (by simpa [num] using lastValue)
  have Rbig : 1<R := larger (.inr ((show 0<odds w by omega).trans_le (odds_le w)))
  rw [num,len,show weight 1=6 by decide] at b
  have narrow : 3^k*4^(s-k) < 2^k*9^(s-k) := by
    have gap : (3^k*4^(s-k))*6 < (3^k*4^(s-k))*weight R :=
      Nat.mul_lt_mul_of_pos_left (by have:=weight_ge Rbig;omega) (by positivity)
    exact Nat.lt_of_mul_lt_mul_right (gap.trans_le b)
  have binary : 4^(s-k)=2^(2*(s-k)) := by rw [pow_mul];rfl
  have ternary : 9^(s-k)=3^(2*(s-k)) := by rw [pow_mul];rfl
  rw [binary,ternary] at narrow
  have less : k<2*(s-k) := by
    by_contra! rev
    exact narrow.not_ge (by simpa only [Nat.mul_comm] using ratio rev)
  have split:=shortcutOddCount_add e s y
  rw [clock,count] at split
  have earlierCount:=shortcutOddCount_le e y
  omega

/-- A new, even entry has independent clock at least `(3*k+5)/2`. -/
theorem even_entry {k u n y : ℕ} (height : 0<k) (positive : 0<u) (small : y<2^k*u-1)
    (last : Even (T^[n] y)) (hit : T^[n+1] y=3^k*u-1) :
    k<shortcutOddCount (n+1) y ∧ k+3 ≤ 2*(n+1-shortcutOddCount (n+1) y) ∧
      3*k+5 ≤ 2*(n+1) := by
  have odd:=more_odds positive small hit
  have even:=even_cost height positive last hit odd.le
  have count:=shortcutOddCount_le (n+1) y
  exact ⟨odd,even,by omega⟩

/-- The penultimate value on the canonical odd tower. -/
theorem previous (k u : ℕ) (positive : 0<u) :
    T^[k] (2^(k+1)*u-1)=2*(3^k*u)-1 := by
  rw [pow_succ,Nat.mul_assoc,signedFive_adaptive_odd_run k (2*u) (by positivity)]
  ring_nf

/-- At a shared top, a step back either preserves the meeting or exposes
an incoming path with the even-letter and total-clock lower bounds. -/
theorem contact {k u j y : ℕ} (height : 0<k) (positive : 0<u) (small : y<2^k*u-1)
    (hit : T^[j] y=3^k*u-1) : k<shortcutOddCount j y ∧
    (T^[j-1] y=T^[k-1] (2^k*u-1) ∨
      (k+3 ≤ 2*(j-shortcutOddCount j y) ∧ 3*k+5 ≤ 2*j)) := by
  have odd:=more_odds positive small hit
  refine ⟨odd,?_⟩
  have count:=shortcutOddCount_le j y
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  rw [Nat.succ_sub_one]
  by_cases finalEven : Even (T^[n] y)
  · exact .inr (even_entry height positive small finalEven hit).2
  · left
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero height.ne'
    rw [Nat.succ_sub_one,previous b u positive]
    rw [iterate_succ_apply',shortcutStep,ite_eq_right finalEven,pow_succ' 3,Nat.mul_assoc] at hit
    have pos : 0<3^b*u := by positivity
    rw [Nat.even_iff] at finalEven
    omega

/-- If the preceding clocks do not already meet, the contact incurs both
bounds, regardless of the number or heights of earlier excursions. -/
theorem first_contact {k u j y : ℕ} (height : 0<k) (positive : 0<u) (small : y<2^k*u-1)
    (hit : T^[j] y=3^k*u-1) (fresh : T^[j-1] y≠T^[k-1] (2^k*u-1)) :
    k<shortcutOddCount j y ∧ k+3 ≤ 2*(j-shortcutOddCount j y) ∧ 3*k+5 ≤ 2*j := by
  obtain ⟨odd,earlier|price⟩:=contact height positive small hit
  · exact (fresh earlier).elim
  · exact ⟨odd,price⟩

#print axioms more_odds
#print axioms even_cost
#print axioms contact
#print axioms first_contact
end CollatzConjecture.OriginalOddTowerFirstContact
