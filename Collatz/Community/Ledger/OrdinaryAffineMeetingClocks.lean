import Collatz.Community.Ledger.OriginalMeetingClockDichotomy
import Collatz.Ledger.OddMergerObstruction

/-!
# Independent meeting clocks for affine pairs

The affine coefficients of two short prefixes can be read from their common
orbit value when the base exceeds both bounded remainders. For the canonical
pair c−1 and k*c−1, translating both ordinates by one removes the multiplier
from the size threshold.
-/
namespace CollatzConjecture.OrdinaryAffineMeetingClocks
open Function
open OriginalMeetingClockDichotomy (intercept)
open private slopes scale_bound even_scale from Collatz.Community.Ledger.OriginalMeetingClockDichotomy

private theorem leading_eq {a b x r s : ℕ} (rx : r < x) (sx : s < x)
    (eq : a*x+r=b*x+s) : a=b := by
  have al : (a*x+r)/x=a := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,one_mul];omega)
  have bl : (b*x+s)/x=b := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul,one_mul];omega)
  rw [←al,eq,bl]

private theorem scale_lt {i m c : ℕ} (im : i ≤ m) (small : c < 3^i) :
    2^(m-i)*c < 3^m :=
  (Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < (2:ℕ)^(m-i))).trans_le (scale_bound im le_rfl)

private theorem multiply_prefix {i m z a c : ℕ} (im : i ≤ m) (eq : 2^i*z=a+c) :
    2^m*z=2^(m-i)*a+2^(m-i)*c := by
  calc _ = 2^(m-i)*(2^i*z) := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel im]
       _ = _ := by rw [eq,Nat.mul_add]

private theorem affine_digits (n : ℕ) {i m : ℕ} (im : i ≤ m) :
    ∃ e < 3^m, 2^m*shortcutStep^[i] n=(2^(m-i)*shortcutSlope i n)*n+e := by
  obtain ⟨c,cb,eq⟩ := intercept i n
  have cp : c < 3^i := by
    have : 0 < (2:ℕ)^i := by positivity
    omega
  exact ⟨_,scale_lt im cp,by simpa only [Nat.mul_assoc] using multiply_prefix im eq⟩

private theorem shifted_digits (n : ℕ) {i m : ℕ} (im : i ≤ m) :
    ∃ e < 3^m, 2^m*(shortcutStep^[i] n+1)=(2^(m-i)*shortcutSlope i n)*(n+1)+e := by
  let c:=2^i*(shortcutStep^[i] n+1)-shortcutSlope i n*(n+1)
  obtain ⟨lo,hi⟩:=shortcutIterate_add_one_bounds i n
  have eq : 2^i*(shortcutStep^[i] n+1)=shortcutSlope i n*(n+1)+c := (Nat.add_sub_of_le lo).symm
  have pos:=shortcutSlope_pos i n
  have cp : c < 3^i := by
    rw [show shortcutSlope i n*(n+1)=shortcutSlope i n*n+shortcutSlope i n by ring] at eq
    omega
  exact ⟨_,scale_lt im cp,by simpa only [Nat.mul_assoc] using multiply_prefix im eq⟩

private theorem clock_eq {k i j n y : ℕ} (ko : Odd k)
    (aligned : 2^(max i j-i)*shortcutSlope i n=k*(2^(max i j-j)*shortcutSlope j y)) :
    i=j ∧ shortcutSlope i n=k*shortcutSlope j y := by
  have ij : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [max_eq_right lt.le,Nat.sub_self,pow_zero,one_mul] at aligned
      have e := even_scale (a:=shortcutSlope i n) lt
      rw [aligned] at e
      have o := Nat.odd_iff.mp (ko.mul (slopes j y).1)
      have b := Nat.even_iff.mp e
      omega
    · exact eq
    · rw [max_eq_left gt.le,Nat.sub_self,pow_zero,one_mul] at aligned
      have e := (even_scale (a:=shortcutSlope j y) gt).mul_left k
      rw [←aligned] at e
      have o := Nat.odd_iff.mp (slopes i n).1
      have b := Nat.even_iff.mp e
      omega
  subst j
  exact ⟨rfl,by simpa only [max_self,Nat.sub_self,pow_zero,one_mul] using aligned⟩

/-- All independent short meetings are simultaneous and persist on their
entire dyadic input class. The stronger weak inequality suffices. -/
theorem rigid {k d x i j : ℕ} (ko : Odd k) (large : (d+1)*3^(max i j) ≤ x)
    (meet : shortcutStep^[i] x=shortcutStep^[j] (k*x+d)) :
    i=j ∧ shortcutSlope i x=k*shortcutSlope j (k*x+d) ∧
      ∀ u : ℕ, shortcutStep^[i] (x+2^i*u)=shortcutStep^[j] (k*(x+2^i*u)+d) := by
  let m:=max i j
  let A:=2^(m-i)*shortcutSlope i x
  let C:=2^(m-j)*shortcutSlope j (k*x+d)
  obtain ⟨e,ec,left⟩ := affine_digits x (le_max_left i j)
  obtain ⟨f,fc,right⟩ := affine_digits (k*x+d) (le_max_right i j)
  change 2^m*shortcutStep^[i] x=A*x+e at left
  change 2^m*shortcutStep^[j] (k*x+d)=C*(k*x+d)+f at right
  change e < 3^m at ec
  change f < 3^m at fc
  change (d+1)*3^m ≤ x at large
  have cc : C ≤ 3^m := scale_bound (le_max_right i j) (slopes j _).2
  have off : C*d+f < x := by
    have hd:=Nat.mul_le_mul_right d cc
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d (3^m)] at large
    omega
  have eq : A*x+e=(k*C)*x+(C*d+f) := calc
    _ = 2^m*shortcutStep^[j] (k*x+d) := by rw [←left,meet]
    _ = _ := by rw [right];ring
  have high : 3^m ≤ x := by rw [Nat.add_mul,Nat.one_mul] at large;omega
  obtain ⟨rfl,slope⟩ := clock_eq ko (leading_eq (ec.trans_le high) off eq)
  refine ⟨rfl,slope,?_⟩
  intro u
  rw [show k*(x+2^i*u)+d=(k*x+d)+2^i*(k*u) by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slope]
  ring

/-- The direct upper bound in terms of the affine intercept d. -/
theorem short_meeting {k d x i j : ℕ} (ko : Odd k) (big : (d+2)*3^(max i j) < x)
    (meet : shortcutStep^[i] x=shortcutStep^[j] (k*x+d)) :
    i=j ∧ shortcutSlope i x=k*shortcutSlope j (k*x+d) ∧
      ∀ u : ℕ, shortcutStep^[i] (x+2^i*u)=shortcutStep^[j] (k*(x+2^i*u)+d) :=
  rigid ko ((Nat.mul_le_mul_right _ (by omega : d+1 ≤ d+2)).trans big.le) meet

/-- A single synchronized nonmeeting excludes all pairs in the same clock square. -/
theorem no_early {k d x m : ℕ} (ko : Odd k) (big : (d+2)*3^m < x)
    (apart : shortcutStep^[m] x ≠ shortcutStep^[m] (k*x+d)) {i j : ℕ} (im : i ≤ m) (jm : j ≤ m) :
    shortcutStep^[i] x ≠ shortcutStep^[j] (k*x+d) := by
  intro meet
  have cap := (Nat.mul_le_mul_left (d+2) (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (max_le im jm))).trans_lt big
  obtain ⟨rfl,_,_⟩ := short_meeting ko cap meet
  apply apart
  calc shortcutStep^[m] x=shortcutStep^[m-i] (shortcutStep^[i] x) := by rw [←iterate_add_apply,Nat.sub_add_cancel im]
       _ = _ := by rw [meet,←iterate_add_apply,Nat.sub_add_cancel im]

private theorem first_in_square {x y J i j : ℕ} (first : shortcutStep^[J] x=shortcutStep^[J] y)
    (earlier : ∀ l < J, shortcutStep^[l] x ≠ shortcutStep^[l] y) (im : i ≤ J)
    (sync : shortcutStep^[i] x=shortcutStep^[j] y → i=j) :
    shortcutStep^[i] x=shortcutStep^[j] y ↔ i=J ∧ j=J := by
  constructor
  · intro met
    obtain rfl := sync met
    have ij : i=J := by by_contra ne;exact earlier i (by omega) met
    exact ⟨ij,ij⟩
  · rintro ⟨rfl,rfl⟩;exact first

/-- The first simultaneous meeting is the unique meeting in the whole closed
square with that clock as upper bound on each independent arm. -/
theorem optimal {k d x J : ℕ} (ko : Odd k) (big : (d+2)*3^J < x)
    (first : shortcutStep^[J] x=shortcutStep^[J] (k*x+d))
    (earlier : ∀ l < J, shortcutStep^[l] x ≠ shortcutStep^[l] (k*x+d))
    {i j : ℕ} (im : i ≤ J) (jm : j ≤ J) :
    shortcutStep^[i] x=shortcutStep^[j] (k*x+d) ↔ i=J ∧ j=J := by
  have cap := (Nat.mul_le_mul_left (d+2) (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (max_le im jm))).trans_lt big
  exact first_in_square first earlier im (fun meet => (short_meeting ko cap meet).1)

/-- At the canonical cofactor endpoints c−1 and k*c−1 the threshold is
independent of k. Exact dyadic extension holds in the cofactor itself. -/
theorem tower_short_meeting {c k i j : ℕ} (ko : Odd k) (large : 3^(max i j) ≤ c)
    (meet : shortcutStep^[i] (c-1)=shortcutStep^[j] (k*c-1)) :
    i=j ∧ shortcutSlope i (c-1)=k*shortcutSlope j (k*c-1) ∧
      ∀ u : ℕ, shortcutStep^[i] (c+2^i*u-1)=shortcutStep^[j] (k*(c+2^i*u)-1) := by
  let m:=max i j
  let A:=2^(m-i)*shortcutSlope i (c-1)
  let C:=2^(m-j)*shortcutSlope j (k*c-1)
  have cp : 0 < c := (by positivity : 0 < (3:ℕ)^(max i j)).trans_le large
  have kp : 0 < k := by obtain ⟨z,hz⟩:=ko;omega
  have kcp := Nat.mul_pos kp cp
  obtain ⟨e,ec,left⟩ := shifted_digits (c-1) (le_max_left i j)
  obtain ⟨f,fc,right⟩ := shifted_digits (k*c-1) (le_max_right i j)
  rw [Nat.sub_add_cancel cp] at left
  rw [Nat.sub_add_cancel kcp] at right
  change 2^m*(shortcutStep^[i] (c-1)+1)=A*c+e at left
  change 2^m*(shortcutStep^[j] (k*c-1)+1)=C*(k*c)+f at right
  have eq : A*c+e=(k*C)*c+f := calc
    _ = 2^m*(shortcutStep^[j] (k*c-1)+1) := by rw [←left,meet]
    _ = _ := by rw [right];ring
  obtain ⟨rfl,slope⟩ := clock_eq ko (leading_eq (ec.trans_le large) (fc.trans_le large) eq)
  refine ⟨rfl,slope,?_⟩
  intro u
  have l : c+2^i*u-1=(c-1)+2^i*u := by omega
  have r : k*(c+2^i*u)-1=(k*c-1)+2^i*(k*u) := by
    rw [Nat.mul_add,show k*(2^i*u)=2^i*(k*u) by ring]; omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow,meet,slope];ring

/-- One unequal synchronized pair at m rules out every independent meeting
through m under the cofactor-only threshold. -/
theorem tower_no_early {c k m : ℕ} (ko : Odd k) (large : 3^m ≤ c)
    (apart : shortcutStep^[m] (c-1) ≠ shortcutStep^[m] (k*c-1))
    {i j : ℕ} (im : i ≤ m) (jm : j ≤ m) : shortcutStep^[i] (c-1) ≠ shortcutStep^[j] (k*c-1) := by
  intro meet
  have cap := (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (max_le im jm)).trans large
  obtain ⟨rfl,_,_⟩ := tower_short_meeting ko cap meet
  apply apart
  calc shortcutStep^[m] (c-1)=shortcutStep^[m-i] (shortcutStep^[i] (c-1)) := by
         rw [←iterate_add_apply,Nat.sub_add_cancel im]
       _ = _ := by rw [meet,←iterate_add_apply,Nat.sub_add_cancel im]

/-- Unique optimal max-clock meeting for the canonical tower pair,
under the multiplier-independent cofactor bound. -/
theorem tower_optimal {c k J : ℕ} (ko : Odd k) (large : 3^J ≤ c)
    (first : shortcutStep^[J] (c-1)=shortcutStep^[J] (k*c-1))
    (earlier : ∀ l < J, shortcutStep^[l] (c-1) ≠ shortcutStep^[l] (k*c-1))
    {i j : ℕ} (im : i ≤ J) (jm : j ≤ J) :
    shortcutStep^[i] (c-1)=shortcutStep^[j] (k*c-1) ↔ i=J ∧ j=J := by
  have cap := (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (max_le im jm)).trans large
  exact first_in_square first earlier im (fun meet => (tower_short_meeting ko cap meet).1)

/-- Enlarging the cofactor bound covers the entire sum-clock budget 2J,
including pairs with one endpoint clock greater than J. -/
theorem tower_sum_optimal {c k J : ℕ} (ko : Odd k) (large : 3^(2*J) ≤ c)
    (first : shortcutStep^[J] (c-1)=shortcutStep^[J] (k*c-1))
    (earlier : ∀ l < J, shortcutStep^[l] (c-1) ≠ shortcutStep^[l] (k*c-1))
    {i j : ℕ} (budget : i+j ≤ 2*J) :
    shortcutStep^[i] (c-1)=shortcutStep^[j] (k*c-1) ↔ i=J ∧ j=J := by
  have cap := (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show max i j ≤ 2*J by omega)).trans large
  constructor
  · intro meet
    obtain ⟨rfl,_,_⟩ := tower_short_meeting ko cap meet
    have ij : i=J := by by_contra ne;exact earlier i (by omega) meet
    exact ⟨ij,ij⟩
  · rintro ⟨rfl,rfl⟩;exact first

#print axioms optimal
#print axioms tower_optimal
#print axioms tower_sum_optimal
end CollatzConjecture.OrdinaryAffineMeetingClocks
