import Collatz.Community.Ledger.OneFamilySparseSourcePrice
namespace CollatzConjecture.OneFamilySparse12206OddPaths
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
private def coeff (a s h : ℕ) :=
  (shortcutStep^[h] a, shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (stride : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := stride
  unfold coeff
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem row (a s h x d j : ℕ) (stride : 2^h ∣ s) (checked : coeff a s h = (x,d)) :
    shortcutStep^[h] (a+s*j) = x+d*j := by
  rw [affine _ _ _ _ stride,checked]

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h x : ℕ, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

private theorem step_even (n : ℕ) : shortcutStep (2*n)=n := by
  have even : Even (2*n) := ⟨n,by omega⟩
  simp [shortcutStep,even]

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have odd : ¬Even (2*n+1) := by rintro ⟨r,hr⟩; omega
  simp [shortcutStep,odd]
  omega

private theorem odd_prefix (a w : ℕ) (pos : 0 < w) :
    shortcutStep^[a] (2^a*w-1)=3^a*w-1 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have p : 0 < 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos
    have start : 2^(a+1)*w-1=2*(2^a*w-1)+1 := by
      rw [show 2^(a+1)*w = 2*(2^a*w) by rw [pow_succ]; ring]; omega
    have next : 3*(2^a*w-1)+2=2^a*(3*w)-1 := by
      rw [show 2^a*(3*w)=3*(2^a*w) by ring]; omega
    rw [Function.iterate_succ_apply,start,step_odd,next,ih (3*w) (by omega)]
    rw [show 3^(a+1)*w=3^a*(3*w) by rw [pow_succ]; ring]

private theorem two_more (v : ℕ) (phase : v%4=3) :
    shortcutStep^[2] (v-1)=shortcutStep^[2] (3*v-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, v=4*k+3 := ⟨v/4,by omega⟩
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [show 4*k+3-1=2*(2*k+1) by omega,step_even,step_odd,
    show 3*(4*k+3)-1=2*(2*(3*k+2)) by omega,step_even,step_even]


def B (t : ℕ) := 2166617242+1528823808*t
def F (t : ℕ) := 106993450+75497472*t
def D (t : ℕ) := 48201418+34012224*t
def E (t : ℕ) := 427973770+301989888*t
def X (t : ℕ) := 753148+531441*t
private theorem frontBlo (t : ℕ) : shortcutStep^[21] (B t) = 9*X t-7 := by
  have h := row 2166617242 1528823808 21 6778325 4782969 t (by decide +kernel) (by decide +kernel)
  have l : (B t) = 2166617242+1528823808*t := by unfold B;omega
  rw [l,h]
  unfold X;omega
private theorem frontBhi (t : ℕ) : shortcutStep^[21] (9*B t-1) = 9*X t-8 := by
  have h := row 19499555177 13759414272 21 6778324 4782969 t (by decide +kernel) (by decide +kernel)
  have l : (9*B t-1) = 19499555177+13759414272*t := by unfold B;omega
  rw [l,h]
  unfold X;omega
private theorem frontFlo (t : ℕ) : shortcutStep^[23] (F t) = 9*X t+1 := by
  have h := row 106993450 75497472 23 6778333 4782969 t (by decide +kernel) (by decide +kernel)
  have l : (F t) = 106993450+75497472*t := by unfold F;omega
  rw [l,h]
  unfold X;omega
private theorem frontFhi (t : ℕ) : shortcutStep^[23] (9*F t-1) = 243*X t-205 := by
  have h := row 962941049 679477248 23 183014759 129140163 t (by decide +kernel) (by decide +kernel)
  have l : (9*F t-1) = 962941049+679477248*t := by unfold F;omega
  rw [l,h]
  unfold X;omega
private theorem frontDlo (t : ℕ) : shortcutStep^[6] (D t) = 9*X t-7 := by
  have h := row 48201418 34012224 6 6778325 4782969 t (by decide +kernel) (by decide +kernel)
  have l : (D t) = 48201418+34012224*t := by unfold D;omega
  rw [l,h]
  unfold X;omega
private theorem frontDhi (t : ℕ) : shortcutStep^[6] (9*D t-1) = 243*X t-205 := by
  have h := row 433812761 306110016 6 183014759 129140163 t (by decide +kernel) (by decide +kernel)
  have l : (9*D t-1) = 433812761+306110016*t := by unfold D;omega
  rw [l,h]
  unfold X;omega
private theorem frontElo (t : ℕ) : shortcutStep^[25] (E t) = X t := by
  have h := row 427973770 301989888 25 753148 531441 t (by decide +kernel) (by decide +kernel)
  have l : (E t) = 427973770+301989888*t := by unfold E;omega
  rw [l,h]
  unfold X;omega
private theorem frontEhi (t : ℕ) : shortcutStep^[25] (9*E t-1) = 9*X t-8 := by
  have h := row 3851763929 2717908992 25 6778324 4782969 t (by decide +kernel) (by decide +kernel)
  have l : (9*E t-1) = 3851763929+2717908992*t := by unfold E;omega
  rw [l,h]
  unfold X;omega
private theorem fiveBlo (t : ℕ) : shortcutStep^[19] (B (19+64*t)) = 130206314+408146688*t := by
  have h := row 31214269594 97844723712 19 130206314 408146688 t (by decide +kernel) (by decide +kernel)
  have l : (B (19+64*t)) = 31214269594+97844723712*t := by unfold B;omega
  rw [l,h]
private theorem fiveBhi (t : ℕ) : shortcutStep^[27] (9*B (19+64*t)-1) = 123594275+387420489*t := by
  have h := row 280928426345 880602513408 27 123594275 387420489 t (by decide +kernel) (by decide +kernel)
  have l : (9*B (19+64*t)-1) = 280928426345+880602513408*t := by unfold B;omega
  rw [l,h]
private theorem fiveDlo (t : ℕ) : shortcutStep^[4] (D (19+64*t)) = 130206314+408146688*t := by
  have h := row 694433674 2176782336 4 130206314 408146688 t (by decide +kernel) (by decide +kernel)
  have l : (D (19+64*t)) = 694433674+2176782336*t := by unfold D;omega
  rw [l,h]
private theorem fiveDhi (t : ℕ) : shortcutStep^[12] (9*D (19+64*t)-1) = 123594275+387420489*t := by
  have h := row 6249903065 19591041024 12 123594275 387420489 t (by decide +kernel) (by decide +kernel)
  have l : (9*D (19+64*t)-1) = 6249903065+19591041024*t := by unfold D;omega
  rw [l,h]

/-- The complete valuation-five layer has one literal lower-price source comparison. -/
theorem valuation_five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (paid : Q P (D (19+64*j))) : Q P (B (19+64*j)) := by
  let t := 19+64*j
  change P (D t) ↔ P (9*D t-1) at paid
  have b := along inv 19 (B (19+64*j)); rw [fiveBlo] at b
  have bu := along inv 27 (9*B (19+64*j)-1); rw [fiveBhi] at bu
  have d := along inv 4 (D (19+64*j)); rw [fiveDlo] at d
  have du := along inv 12 (9*D (19+64*j)-1); rw [fiveDhi] at du
  exact b.trans (d.symm.trans (paid.trans (du.trans bu.symm)))

/-- The three same-issuer comparisons reduce the two original ports to X and 9X+1. -/
theorem reduced_ports {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (f : Q P (F t)) (d : Q P (D t)) (e : Q P (E t)) :
    (P (B t) ↔ P (9*X t+1)) ∧ (P (9*B t-1) ↔ P (X t)) := by
  have blo := along inv 21 (B t); rw [frontBlo] at blo
  have bhi := along inv 21 (9*B t-1); rw [frontBhi] at bhi
  have flo := along inv 23 (F t); rw [frontFlo] at flo
  have fhi := along inv 23 (9*F t-1); rw [frontFhi] at fhi
  have dlo := along inv 6 (D t); rw [frontDlo] at dlo
  have dhi := along inv 6 (9*D t-1); rw [frontDhi] at dhi
  have elo := along inv 25 (E t); rw [frontElo] at elo
  have ehi := along inv 25 (9*E t-1); rw [frontEhi] at ehi
  exact ⟨blo.trans (dlo.symm.trans (d.trans (dhi.trans (fhi.symm.trans (f.symm.trans flo))))),
          bhi.trans (ehi.symm.trans (e.symm.trans elo))⟩

/-- Both literal buyer labels reach their Mersenne fronts at every valuation. -/
theorem normalized_ports {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (x a m : ℕ)
    (mpos : 0 < m) (shell : x+1 = 2^(a+4)*m)
    :
    (P (9*x+1) ↔ P (3*(3^(a+2)*m)-1)) ∧ (P x ↔ P (9*(3^(a+2)*m)-1)) := by
  let u := 2^a*m
  let y := 3^(a+2)*m
  have up : 0<u := Nat.mul_pos (Nat.pow_pos (by decide) : 0<2^a) mpos
  have one : x + 1=16*u := by simpa [u,pow_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using shell
  let z := 2^(a+1)*(9*m)-1
  have zeq : z=18*u-1 := by dsimp [z,u];rw [pow_succ];congr 1;ring
  have ini : 9*x+1=2*(2*(2*z)) := by rw [zeq];omega
  have take : shortcutStep^[3] (9*x+1)=z := by
    rw [ini]
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step_even]
  have next := along inv (a+1) z
  change P z ↔ P (shortcutStep^[a+1] (2^(a+1)*(9*m)-1)) at next
  rw [odd_prefix _ _ (by omega)] at next
  have left_eq : 3^(a+1)*(9*m)=3*y := by dsimp [y];rw [pow_add,pow_add];ring
  rw [left_eq] at next
  have other := along inv (a+4) (2^(a+4)*m-1)
  rw [odd_prefix _ _ mpos,←shell,Nat.add_sub_cancel] at other
  have right_eq : 3^(a+4)*m=9*y := by dsimp [y];rw [pow_add,pow_add];ring
  rw [right_eq] at other
  have beginPath := along inv 3 (9*x+1);rw [take] at beginPath
  exact ⟨beginPath.trans next,other⟩

/-- Both literal buyer labels reach their Mersenne fronts at every valuation. -/
theorem valuation_ports {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m : ℕ)
    (mpos : 0 < m) (shell : X t+1 = 2^(a+4)*m)
    (f : Q P (F t)) (d : Q P (D t)) (e : Q P (E t)) :
    (P (B t) ↔ P (3*(3^(a+2)*m)-1)) ∧ (P (9*B t-1) ↔ P (9*(3^(a+2)*m)-1)) := by
  obtain ⟨lo,hi⟩ := reduced_ports inv t f d e
  obtain ⟨l,u⟩ := normalized_ports inv (X t) a m mpos shell
  exact ⟨lo.trans l,hi.trans u⟩

/-- For g=a+4 and m the odd unit in X+1, one sign of 3^(g-2)m buys the original comparison. -/
theorem all_valuation_sign {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m : ℕ)
    (mpos : 0 < m) (shell : X t+1 = 2^(a+4)*m) (sign : (3^(a+2)*m)%4=1)
    (f : Q P (F t)) (d : Q P (D t)) (e : Q P (E t)) : Q P (B t) := by
  obtain ⟨l,r⟩ := valuation_ports inv t a m mpos shell f d e
  let y := 3^(a+2)*m
  have yp : (3*y)%4=3 := by change y%4=1 at sign;omega
  have meet := along inv 2 (3*y-1)
  rw [two_more (3*y) yp,show 3*(3*y)=9*y by omega] at meet
  exact l.trans (meet.trans ((along inv 2 (9*y-1)).symm.trans r.symm))

theorem opposite_ports {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t a m k : ℕ)
    (mpos : 0 < m) (shell : X t+1 = 2^(a+4)*m) (sgn : 3^(a+2)*m=3+4*k)
    (f : Q P (F t)) (d : Q P (D t)) (e : Q P (E t)) :
    (P (B t) ↔ P (2+3*k)) ∧ (P (9*B t-1) ↔ P (20+27*k)) := by
  obtain ⟨l,r⟩ := valuation_ports inv t a m mpos shell f d e
  rw [sgn] at l r
  have lo := along inv 2 (3*(3+4*k)-1)
  have hi := along inv 2 (9*(3+4*k)-1)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at lo hi
  rw [show 3*(3+4*k)-1=2*(2*(2+3*k)) by omega,step_even,step_even] at lo
  rw [show 9*(3+4*k)-1=2*(2*(6+9*k)+1) by omega,step_even,step_odd,
    show 3*(6+9*k)+2=20+27*k by omega] at hi
  rw [show 2*(2*(2+3*k))=3*(3+4*k)-1 by omega] at lo
  rw [show 2*(2*(6+9*k)+1)=9*(3+4*k)-1 by omega] at hi
  exact ⟨l.trans lo,r.trans hi⟩

#print axioms valuation_five
#print axioms reduced_ports
#print axioms all_valuation_sign
end CollatzConjecture.OneFamilySparse12206OddPaths
