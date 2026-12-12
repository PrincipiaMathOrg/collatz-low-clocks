import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.TriplingClockTwoNine
import Collatz.Community.Ledger.TriplingChargedClassRank

namespace CollatzConjecture.Tripling303Phases

/-- The absolute values of the eleven phases of the signed −17 cycle. -/
def upperMag : ℕ → ℕ
  | 0 => 17 | 1 => 25 | 2 => 37 | 3 => 55 | 4 => 82 | 5 => 41
  | 6 => 61 | 7 => 91 | 8 => 136 | 9 => 68 | _ => 34

/-- Odd moves in the proper prefixes of the signed −17 cycle. -/
def upperOdds : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4
  | 6 => 5 | 7 => 6 | _ => 7

/-- The absolute values of the three phases of the signed −5 cycle. -/
def lowerMag : ℕ → ℕ
  | 0 => 5 | 1 => 7 | _ => 10

def U (e : ℕ) := 7 * (e / 11) + upperOdds (e % 11)
def L (e : ℕ) := 2 * ((e + 3) / 3) + e % 3 - 3

theorem upperMag_le (e : ℕ) : upperMag (e%11) ≤ 136 := by
  exact (by decide : ∀ r : Fin 11, upperMag r.val ≤ 136) ⟨_,Nat.mod_lt _ (by decide)⟩

theorem lowerMag_le (e : ℕ) : lowerMag (e%3) ≤ 10 := by
  exact (by decide : ∀ r : Fin 3, lowerMag r.val ≤ 10) ⟨_,Nat.mod_lt _ (by decide)⟩

end CollatzConjecture.Tripling303Phases

namespace CollatzConjecture.Tripling303AnchorPrices

abbrev upMag (e : Nat) := Tripling303Phases.upperMag (e%11)
abbrev loMag (e : Nat) := Tripling303Phases.lowerMag (e%3)
abbrev upExp (e : Nat) := Tripling303Phases.U e
abbrev loExp (e : Nat) := Tripling303Phases.L e
def commonExp (e : Nat) := min (upExp e) (loExp e)

def upper (e : Nat) := 137 * 3^(upExp e-commonExp e) - upMag e
def lower (e : Nat) := 137 * 3^(loExp e-commonExp e) - loMag e

theorem upMag_le (e : Nat) : upMag e ≤ 136 :=
  (by decide +kernel : ∀ r : Fin 11, Tripling303Phases.upperMag r ≤ 136)
    ⟨e%11,Nat.mod_lt _ (by decide)⟩

theorem loMag_le (e : Nat) : loMag e ≤ 10 :=
  (by decide +kernel : ∀ r : Fin 3, Tripling303Phases.lowerMag r ≤ 10)
    ⟨e%3,Nat.mod_lt _ (by decide)⟩

theorem anchor_pos (e : Nat) : 0 < upper e ∧ 0 < lower e := by
  have hu : 0 < 3^(upExp e-commonExp e) := Nat.pow_pos (by decide)
  have hl : 0 < 3^(loExp e-commonExp e) := Nat.pow_pos (by decide)
  have mu := upMag_le e
  have ml := loMag_le e
  unfold upper lower
  omega

theorem anchor_add (e : Nat) :
    upper e + upMag e = 137*3^(upExp e-commonExp e) ∧
    lower e + loMag e = 137*3^(loExp e-commonExp e) := by
  have hp := anchor_pos e
  unfold upper lower at hp ⊢
  omega

theorem common_factors (e : Nat) :
    3^(upExp e-commonExp e)*3^(commonExp e) = 3^(upExp e) ∧
    3^(loExp e-commonExp e)*3^(commonExp e) = 3^(loExp e) := by
  unfold commonExp
  constructor
  · rw [←pow_add, Nat.sub_add_cancel (Nat.min_le_left _ _)]
  · rw [←pow_add, Nat.sub_add_cancel (Nat.min_le_right _ _)]

private def uBase (r : Nat) := 7*(r/11)+Tripling303Phases.upperOdds (r%11)
private def lBase (r : Nat) := 2*((r+3)/3)+r%3

/-- In one joint 33-step period, the lower exponent grows by 22 and the upper by 21. -/
theorem gap_bounds {e : Nat} (he : 5 ≤ e) :
    upExp e ≤ loExp e+2 ∧ loExp e ≤ upExp e+e/33 := by
  have ht : ∀ r : Fin 33, uBase r + 1 ≤ lBase r ∧ lBase r ≤ uBase r + 3 := by decide +kernel
  have ph := ht ⟨e%33,Nat.mod_lt _ (by decide)⟩
  change uBase (e%33) + 1 ≤ lBase (e%33) ∧ lBase (e%33) ≤ uBase (e%33) + 3 at ph
  have hupper : upExp e = 21*(e/33) + uBase (e%33) := by
    unfold upExp Tripling303Phases.U uBase
    rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 33)]
    omega
  have hlower : loExp e+3 = 22*(e/33) + lBase (e%33) := by
    unfold loExp Tripling303Phases.L lBase
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 33)]
    omega
  omega

theorem deltas {e : Nat} (he : 5 ≤ e) :
    upExp e - commonExp e ≤ 2 ∧ loExp e - commonExp e ≤ e/33 := by
  have h := gap_bounds he
  unfold commonExp
  omega

theorem anchor_upper_bounds {e : Nat} (he : 5 ≤ e) :
    upper e ≤ 137*3^(2+e/33) ∧ lower e ≤ 137*3^(2+e/33) := by
  obtain ⟨u,l⟩ := deltas he
  constructor
  · exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left 137
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : upExp e - commonExp e ≤ 2+e/33)))
  · exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left 137
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : loExp e - commonExp e ≤ 2+e/33)))

/-- An odd positive multiple of 81 has at least this size, so the physical
cofactor identity supplies the original-parent lower bound. -/
theorem physical_base_bound {e B m : Nat} (hm : 81≤ m)
    (base : 27*(B+5)=2^(e+3)*m) : 24*2^e ≤ B+5 := by
  have h := Nat.mul_le_mul_left (2^(e+3)) hm
  rw [←base, pow_add, show (2:Nat)^3=8 by decide] at h
  omega

/-- Both anchors are strictly inside the same original physical budget from depth eleven. -/
theorem anchor_prices {e B : Nat} (he : 11 ≤ e) (base : 24*2^e ≤ B+5) :
    38*upper e < B ∧ 38*lower e < B := by
  have small : 3^(2+e/33) ≤ 9*2^(2*(e/33)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have room : 2048*2^(2*(e/33)) ≤ 2^e := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11+2*(e/33) ≤ e)
    rw [show (2048:Nat) = 2^11 by decide]
    simpa only [pow_add] using h
  have positive : 0 < 2^(2*(e/33)) := Nat.pow_pos (by decide)
  have bounds := anchor_upper_bounds (show 5≤ e by omega)
  omega

def upperSteps (e : Nat) := ([31,77,23,88,77,42] : List Nat)[e-5]?.getD 0
def lowerSteps (e : Nat) := ([31,20,20,31,20,20] : List Nat)[e-5]?.getD 0

/-- The two starts and both finite trace lengths for the six shallow depths. -/
theorem small_values {e : Nat} (lo : 5≤ e) (hi : e≤ 10) :
    [(370,127,31,31),(1172,132,77,20),(1142,130,23,20),
     (1097,127,88,31),(1165,132,77,20),(377,130,42,20)][e-5]? =
       some (upper e,lower e,upperSteps e,lowerSteps e) := by
  have table : ∀ i : Fin 11, 5≤ i.val →
    [(370,127,31,31),(1172,132,77,20),(1142,130,23,20),
     (1097,127,88,31),(1165,132,77,20),(377,130,42,20)][i.val-5]? =
       some (upper i,lower i,upperSteps i,lowerSteps i) := by decide +kernel
  exact table ⟨e,by omega⟩ lo

private theorem small_table : ∀ i : Fin 11, 5 ≤ i.val →
    (shortcutStep^[upperSteps i] (upper i) = 1 ∧ shortcutStep^[lowerSteps i] (lower i) = 1) := by
  decide +kernel

theorem small_traces {e : Nat} (lo : 5 ≤ e) (hi : e ≤ 10) :
    shortcutStep^[upperSteps e] (upper e) = 1 ∧ shortcutStep^[lowerSteps e] (lower e) = 1 :=
  small_table ⟨e,by omega⟩ lo

/-- At each physical depth, supply two actual shortcut traces or two original-B prices. -/
theorem traces_or_paid {e B : Nat} (he : 5 ≤ e) (base : 24*2^e ≤ B+5) :
    ((∃ i : Nat, shortcutStep^[i] (upper e) = 1) ∧
      (∃ j : Nat, shortcutStep^[j] (lower e) = 1)) ∨
      (38*upper e < B ∧ 38*lower e < B) := by
  by_cases h : e ≤ 10
  · obtain ⟨u,l⟩ := small_traces he h
    exact Or.inl ⟨⟨_,u⟩,⟨_,l⟩⟩
  · exact Or.inr (anchor_prices (by omega) base)


end CollatzConjecture.Tripling303AnchorPrices

namespace CollatzConjecture.Tripling303Departures

open Function Tripling303Phases

private theorem extend {r m b c q S : ℕ} (hm : q ≤ m)
    (hb : b ≤ 2 ^ r * q) (hc : c ≤ S * q)
    (hbase : shortcutStep^[r] (2^r*q-b) = S*q-c)
    (hs : shortcutSlope r (2^r*q-b) = S) :
    shortcutStep^[r] (2^r*m-b) = S*m-c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [Nat.mul_add]
  rw [show 2^r*q+2^r*k-b = (2^r*q-b)+2^r*k by omega,
    shortcutIterate_add_pow,hbase,hs]
  omega

private theorem periods (p g b : ℕ)
    (block : ∀ m : ℕ, 0< m → shortcutStep^[p] (2^p*m-b) = 3^g*m-b)
    (k m : ℕ) (hm : 0< m) :
    shortcutStep^[p*k] (2^(p*k)*m-b) = 3^(g*k)*m-b := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, iterate_add_apply]
    rw [show 2^(p*k)*2^p*m=2^p*(2^(p*k)*m) by ring, block _ (by positivity)]
    rw [show 3^g*(2^(p*k)*m)=2^(p*k)*(3^g*m) by ring, ih _ (by positivity)]
    rw [Nat.mul_succ,pow_add,mul_assoc]

private theorem upperBlock (m : ℕ) (hm : 0< m) :
    shortcutStep^[11] (2^11*m-17) = 3^7*m-17 :=
  extend (q:=1) hm (by decide) (by decide) (by decide) (by decide)

private theorem lowerBlock (m : ℕ) (hm : 0< m) :
    shortcutStep^[3] (2^3*m-5) = 3^2*m-5 :=
  extend (q:=1) hm (by decide) (by decide) (by decide) (by decide)

private theorem upperPrefix (r m : ℕ) (hr : r< 11) (hm : 17≤ m) :
    shortcutStep^[r] (2^r*m-17) = 3^(upperOdds r)*m-upperMag r := by
  have tab : ∀ i : Fin 11,
      17≤ 2^i.val*17 ∧ upperMag i.val≤ 3^(upperOdds i.val)*17 ∧
      shortcutStep^[i.val] (2^i.val*17-17) = 3^(upperOdds i.val)*17-upperMag i.val ∧
      shortcutSlope i.val (2^i.val*17-17) = 3^(upperOdds i.val) := by decide
  obtain ⟨h1,h2,h3,h4⟩ := tab ⟨r,hr⟩
  exact extend hm h1 h2 h3 h4

private theorem lowerPrefix (s m : ℕ) (hs : s< 3) (hm : 5≤ m) :
    shortcutStep^[s] (2^s*m-5) = 3^s*m-lowerMag s := by
  have tab : ∀ i : Fin 3,
      5≤ 2^i.val*5 ∧ lowerMag i.val≤ 3^i.val*5 ∧
      shortcutStep^[i.val] (2^i.val*5-5) = 3^i.val*5-lowerMag i.val ∧
      shortcutSlope i.val (2^i.val*5-5) = 3^i.val := by decide
  obtain ⟨h1,h2,h3,h4⟩ := tab ⟨s,hs⟩
  exact extend hm h1 h2 h3 h4

/-- Both actual arms follow the signed cycles up to their first departure. -/
theorem physical {j e m : ℕ} (he : 5≤ e) (hm : 0< m) (h81 : 81∣m)
    (hv : (5167+7776*j)+17=2^e*m) :
    shortcutStep^[e] (5167+7776*j) = 3^(U e)*m - upperMag (e%11) ∧
    shortcutStep^[e+3] (1531+2304*j) = 3^(L e)*m - lowerMag (e%3) := by
  obtain ⟨t,ht⟩ := h81
  let w := 3*t
  have hwm : m=27*w := by dsimp [w]; omega
  have hw : 0< w := by omega
  have hb : (1531+2304*j)+5=2^(e+3)*w := by
    have hc : 27*((1531+2304*j)+5)=8*((5167+7776*j)+17) := by omega
    rw [hv,hwm] at hc
    rw [pow_add]; apply Nat.eq_of_mul_eq_mul_left (by decide : 0< 27)
    exact hc.trans (by ring)
  constructor
  · let q := e/11
    let r := e%11
    have hqr : e=r+11*q := by dsimp [q,r]; omega
    have hstart : (5167+7776*j) = 2^(11*q)*(2^r*m)-17 := by
      calc
        (5167+7776*j) = 2^e*m-17 := by omega
        _ = _ := by rw [hqr, pow_add]; ring_nf
    have h17 : 17≤ 3^(7*q)*m := by
      have h₁ : 1≤ 3^(7*q) := Nat.one_le_pow _ _ (by decide)
      have := Nat.mul_le_mul_right m h₁
      omega
    rw [hstart,show shortcutStep^[e]=shortcutStep^[r+11*q] by rw [←hqr],
      iterate_add_apply,periods 11 7 17 upperBlock q _ (by positivity),
      show 3^(7*q)*(2^r*m)=2^r*(3^(7*q)*m) by ring,
      upperPrefix r _ (Nat.mod_lt _ (by decide)) h17]
    simp only [U,pow_add,q,r]; ring_nf
  · let n := (e+3)/3
    let s := e%3
    have hns : e+3=s+3*n := by dsimp [n,s]; omega
    have hstart : (1531+2304*j) = 2^(3*n)*(2^s*w)-5 := by
      calc
        (1531+2304*j) = 2^(e+3)*w-5 := by omega
        _ = _ := by rw [hns,pow_add]; ring_nf
    have hn : 2≤ 2*n := by dsimp [n]; omega
    have h5 : 5≤ 3^(2*n)*w := by
      have h₁ : 3^2≤ (3:ℕ)^(2*n) := Nat.pow_le_pow_right (by decide) hn
      exact le_trans (show 5≤ 3^2 by decide) (h₁.trans (Nat.le_mul_of_pos_right _ hw))
    rw [hstart,show shortcutStep^[e+3]=shortcutStep^[s+3*n] by rw [←hns],
      iterate_add_apply,periods 3 2 5 lowerBlock n _ (by positivity),
      show 3^(2*n)*(2^s*w)=2^s*(3^(2*n)*w) by ring,
      lowerPrefix s _ (Nat.mod_lt _ (by decide)) h5]
    have hh : 2*n+s=L e+3 := by dsimp [L,n,s]; omega
    have hh' : 3^s*(3^(2*n)*w)=3^(L e)*m := by
      calc
        _ = 3^(2*n+s)*w := by rw [pow_add]; ring
        _ = _ := by rw [hh,pow_add,hwm]; ring
    rw [hh']

/-- The physical chart already forces the ternary factor in every dyadic cofactor. -/
theorem cofactor {j e m : ℕ} (hv : 5167+7776*j+17=2^e*m) : 0< m ∧ 81∣m := by
  constructor
  · by_contra! h
    rw [show m=0 by omega, Nat.mul_zero] at hv
    omega
  · apply ((by decide : Nat.Coprime 81 2).pow_right e).dvd_of_dvd_mul_left
    rw [←hv]; exact ⟨64+96*j,by ring⟩

theorem scale {j e m : ℕ} (hv : 5167+7776*j+17=2^e*m) :
    2^(e+3)*m=27*((1531+2304*j)+5) := by
  rw [pow_add,show 2^e*2^3*m=8*(2^e*m) by ring,←hv]
  ring

/-- Both the seed-price lower bound and the linear envelope for each departure
   follow from the same original parent. -/
theorem envelopes {j e m : ℕ} (hv : 5167+7776*j+17=2^e*m) :
    24*2^e≤ (1531+2304*j)+5 ∧
    ∀ E a : ℕ, 2^(e+3)*(3^E*m-a) ≤ (27*3^E)*((1531+2304*j)+5) := by
  have hscale := scale hv
  constructor
  · obtain ⟨hm,ht⟩ := cofactor hv
    obtain ⟨k,hk⟩ := ht
    have hmin : 81 ≤ m := by omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0< 27)
    calc
      27*(24*2^e)=2^(e+3)*81 := by rw [pow_add]; ring
      _ ≤ 2^(e+3)*m := Nat.mul_le_mul_left _ hmin
      _ = _ := hscale
  · intro E a
    calc
      _ ≤ 2^(e+3)*(3^E*m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = 3^E*(2^(e+3)*m) := by ring
      _ = _ := by rw [hscale]; ring


end CollatzConjecture.Tripling303Departures

namespace CollatzConjecture.Tripling303AnchorTransfer

open Function

private theorem cycle (k z : ℕ) : shortcutStep^[2*k] (1+4^k*z) = 1+3^k*z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have two (n : ℕ) : shortcutStep^[2] (1+4*n) = 1+3*n := by
      calc
        _ = shortcutStep^[2] 1 + shortcutSlope 2 1*n := shortcutIterate_add_pow 2 1 n
        _ = _ := by rw [show shortcutStep^[2] 1=1 by decide, show shortcutSlope 2 1=3 by decide]
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,show 4^k*4*z=4*(4^k*z) by ring,two,
      show 3*(4^k*z)=4^k*(3*z) by ring,ih,pow_succ]
    ring

/-- Appending k returns to 1 gives the exact affine formula on the upper half of a dyadic fibre. -/
theorem padded_formula {A τ : ℕ} (hit : shortcutStep^[τ] A = 1) (k t : ℕ) :
    shortcutStep^[2*k+τ] (A+2^(2*k+τ)*t) = 1+3^k*(shortcutSlope τ A*t) := by
  have factor : 2^(2*k+τ) = 2^τ*4^k := by rw [Nat.add_comm,pow_add,pow_mul]; rfl
  rw [iterate_add_apply,factor,Nat.mul_assoc,shortcutIterate_add_pow,hit,
    show shortcutSlope τ A*(4^k*t)=4^k*(shortcutSlope τ A*t) by ring,cycle]

/-- An explicit padding always makes the translated slope affordable. -/
theorem exists_padding (num den τ A : ℕ) (hd : 0 < den) :
    ∃ k : ℕ, 256*num*shortcutSlope τ A*3^k ≤ den*2^(2*k+τ) := by
  let L := 256*num*shortcutSlope τ A
  let k := 3*L
  have ratio : L*3^(3*L) < 4^(3*L) := calc
    _ < 2^L*3^(3*L) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = (2*3^3)^L := by rw [mul_pow, pow_mul 3 3 L]
    _ ≤ (4^3)^L := Nat.pow_le_pow_left (by decide : 2*3^3≤ 4^3) L
    _ = _ := (pow_mul ..).symm
  refine ⟨k, ratio.le.trans ?_⟩
  have factor : 2^(2*k+τ) = 2^τ*4^k := by rw [Nat.add_comm,pow_add,pow_mul]; rfl
  change 4^k ≤ den*2^(2*k+τ)
  rw [factor, ←Nat.mul_assoc]
  exact (Nat.one_mul _).symm.le.trans
    (Nat.mul_le_mul_right (4^k) (show 0< den*2^τ by positivity))

private theorem positive_iterate (j D : ℕ) (hd : 0< D) : 0< shortcutStep^[j] D := by
  induction j with
  | zero => exact hd
  | succ j ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he
    · rw [Nat.even_iff] at he
      omega
    · omega

private theorem lift_of_mod {x y m : ℕ} (xy : x≤ y) (eq : y%m=x%m) :
    ∃ t : ℕ, y=x+m*t := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right xy : x/m≤ y/m)
  have hy := Nat.mod_add_div y m
  have hx := Nat.mod_add_div x m
  rw [eq,ht,Nat.mul_add] at hy
  exact ⟨t,by omega⟩

/-- If D is in the anchor fibre at any finer precision and satisfies the physical
upper bound, its padded iterate y satisfies 256*y ≤ B+261 as well as 38*y < B.
The fibre may extend strictly below A. -/
theorem paid {A τ k h D B num den : ℕ} (hit : shortcutStep^[τ] A = 1)
    (slope : 256*num*shortcutSlope τ A*3^k ≤ den*2^(2*k+τ))
    (den_pos : 0< den) (prec : 2*k+τ≤ h) (hd : 0< D) (large : 46≤ B)
    (congr : D%2^h=A%2^h) (cap : den*D≤ num*(B+5)) :
    let y := shortcutStep^[2*k+τ] D
    0< y ∧ 256*y≤ B+261 ∧ 38*y< B := by
  let J := 2*k+τ
  have dvd : 2^J ∣ 2^h := Nat.pow_dvd_pow 2 prec
  have eq : D%2^J=A%2^J := by
    rw [← Nat.mod_mod_of_dvd D dvd, ← Nat.mod_mod_of_dvd A dvd, congr]
  have pos_num : 0< num := by
    by_contra! n
    rw [show num=0 by omega,zero_mul] at cap
    have : 0< den*D := Nat.mul_pos den_pos hd
    omega
  have budget : 256*(shortcutStep^[J] D)≤ B+261 := by
    by_cases ad : A≤ D
    · obtain ⟨t,ht⟩ := lift_of_mod ad eq
      have cost : num*(256*(3^k*(shortcutSlope τ A*t))) ≤ num*(B+5) := calc
        _ = (256*num*shortcutSlope τ A*3^k)*t := by ring
        _ ≤ (den*2^J)*t := Nat.mul_le_mul_right t slope
        _ = den*(2^J*t) := Nat.mul_assoc .. 
        _ ≤ den*D := Nat.mul_le_mul_left den (by omega)
        _ ≤ _ := cap
      have raw := Nat.le_of_mul_le_mul_left cost pos_num
      rw [ht,padded_formula hit k t]
      omega
    · obtain ⟨t,ht⟩ := lift_of_mod (by omega : D≤ A) eq.symm
      have one : shortcutStep^[J] A = 1 := by simpa [J] using padded_formula hit k 0
      have affine := shortcutIterate_add_pow J D t
      rw [←ht,one] at affine
      omega
  refine ⟨positive_iterate J D hd,budget,?_⟩
  change 38*(shortcutStep^[J] D)< B
  omega

/-- Existence of a physical payment at fixed clock J on every finer dyadic fibre. -/
theorem eventual {A τ : ℕ} (hit : shortcutStep^[τ] A=1) (num den : ℕ) (den_pos : 0< den) :
    ∃ J : ℕ, ∀ {h D B : ℕ}, J≤ h → 0< D → 46≤ B → D%2^h=A%2^h →
      den*D≤ num*(B+5) →
      0< shortcutStep^[J] D ∧ 256*(shortcutStep^[J] D)≤ B+261 ∧ 38*(shortcutStep^[J] D)< B := by
  obtain ⟨k,hk⟩ := exists_padding num den τ A den_pos
  exact ⟨2*k+τ,fun hj hd hb hc hp => paid hit hk den_pos hj hd hb hc hp⟩

/-- Two anchors and independent envelope coefficients share a single dyadic precision.
The two padded trace lengths may differ. -/
theorem paired {A₁ A₂ τ₁ τ₂ : ℕ} (hit₁ : shortcutStep^[τ₁] A₁=1)
    (hit₂ : shortcutStep^[τ₂] A₂=1) (n₁ d₁ n₂ d₂ : ℕ) (hd₁ : 0< d₁) (hd₂ : 0< d₂) :
    ∃ H J₁ J₂ : ℕ, J₁≤ H ∧ J₂≤ H ∧
      (∀ {h D B : ℕ}, H≤ h → 0< D → 46≤ B → D%2^h=A₁%2^h → d₁*D≤ n₁*(B+5) →
        0< shortcutStep^[J₁] D ∧ 38*(shortcutStep^[J₁] D)< B) ∧
      (∀ {h D B : ℕ}, H≤ h → 0< D → 46≤ B → D%2^h=A₂%2^h → d₂*D≤ n₂*(B+5) →
        0< shortcutStep^[J₂] D ∧ 38*(shortcutStep^[J₂] D)< B) := by
  obtain ⟨J₁,h₁⟩ := eventual hit₁ n₁ d₁ hd₁
  obtain ⟨J₂,h₂⟩ := eventual hit₂ n₂ d₂ hd₂
  refine ⟨max J₁ J₂,J₁,J₂,le_max_left ..,le_max_right ..,?_,?_⟩
  · intro h D B prec hd large eq cap
    obtain ⟨p,_,b⟩ := h₁ ((le_max_left ..).trans prec) hd large eq cap
    exact ⟨p,b⟩
  · intro h D B prec hd large eq cap
    obtain ⟨p,_,b⟩ := h₂ ((le_max_right ..).trans prec) hd large eq cap
    exact ⟨p,b⟩

/-- Every paid shortcut landing is reached on the original ordinary Collatz orbit. -/
theorem ordinary_landing {D J B : ℕ} (pos : 0< shortcutStep^[J] D)
    (paid_landing : 38*(shortcutStep^[J] D)< B) :
    ∃ i : ℕ, 0< collatzStep^[i] D ∧ 38*(collatzStep^[i] D)< B := by
  obtain ⟨i,eq⟩ := exists_collatzIterate_eq_shortcutIterate J D
  exact ⟨i,eq.symm ▸ pos,eq.symm ▸ paid_landing⟩


end CollatzConjecture.Tripling303AnchorTransfer

namespace CollatzConjecture.Tripling303AnchorFit

open Function Tripling303AnchorPrices

private theorem iter_pos (n k : ℕ) (hn : 0< n) : 0< shortcutStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he
    · rw [Nat.even_iff] at he
      omega
    · omega

private theorem phase {D A B den mag E c h m : ℕ}
    (hd : 0< D) (departure : D=3^E*m-mag) (anchor : A+mag=137*3^(E-c))
    (factor : 3^(E-c)*3^c=3^E) (selected : 3^c*m ≡ 137 [MOD 2^h])
    (base : den*m=27*(B+5)) :
    0< D ∧ D ≡ A [MOD 2^h] ∧ den*D≤ (27*3^E)*(B+5) := by
  have full : D+mag=3^E*m := by omega
  refine ⟨hd, Nat.ModEq.add_right_cancel' mag ?_, ?_⟩
  · rw [full,anchor,←factor,Nat.mul_assoc,Nat.mul_comm 137]
    exact selected.mul_left _
  · calc
      den*D ≤ den*(3^E*m) := Nat.mul_le_mul_left _ (by omega)
      _ = 3^E*(den*m) := by ring
      _ = _ := by rw [base]; ring

/-- At every selected physical parent, both actual departure iterates lie in
their anchor fibres and each satisfies its own scaled original-parent budget. -/
theorem physical {e j m h : ℕ} (he : 5≤ e) (hm : 0< m) (h81 : 81∣m)
    (hv : (5167+7776*j)+17=2^e*m) (hc : 3^(commonExp e)*m ≡ 137 [MOD 2^h]) :
    let B := 1531+2304*j
    let D₁ := shortcutStep^[e] (5167+7776*j)
    let D₂ := shortcutStep^[e+3] B
    (0< D₁ ∧ D₁ ≡ Tripling303AnchorPrices.upper e [MOD 2^h] ∧ 2^(e+3)*D₁≤ (27*3^(upExp e))*(B+5)) ∧
    (0< D₂ ∧ D₂ ≡ Tripling303AnchorPrices.lower e [MOD 2^h] ∧ 2^(e+3)*D₂≤ (27*3^(loExp e))*(B+5)) := by
  have base : 2^(e+3)*m=27*((1531+2304*j)+5) := calc
    _ = 8*(2^e*m) := by rw [pow_add]; ring
    _ = _ := by rw [←hv]; omega
  obtain ⟨du,dl⟩ := Tripling303Departures.physical he hm h81 hv
  obtain ⟨au,al⟩ := anchor_add e
  obtain ⟨fu,fl⟩ := common_factors e
  exact ⟨phase (iter_pos _ _ (by omega)) du au fu hc base,
    phase (iter_pos _ _ (by omega)) dl al fl hc base⟩

end CollatzConjecture.Tripling303AnchorFit

namespace CollatzConjecture.Tripling303AnchorClasses

private theorem linear_class {a n : ℕ} (co : a.Coprime n) (hn : 0 < n) (b t : ℕ) :
    ∃ j, a*j+b ≡ t [MOD n] := by
  obtain ⟨v, hv, h⟩ := Nat.chineseRemainder co 0 (t+b*(n-1))
  obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hv
  refine ⟨j, (h.add_right b).trans ?_⟩
  have hn' : n-1+1=n := by omega
  have eq : t+b*(n-1)+b=n*b+t := by
    calc
      t + b*(n-1) + b = b*((n-1)+1) + t := by ring
      _ = n*b+t := by rw [hn',Nat.mul_comm b n]
  rw [eq]
  exact Nat.ModEq.modulus_mul_add

/-- A genuine arithmetic progression of chart parents exists for every dyadic anchor
precision and independent ternary precision. Here e is the exact departure depth
since m is odd. The parameter j may also be required to exceed any given bound. -/
theorem realizable (e d h t bound : ℕ) (he : 5 ≤ e) (hh : 1 ≤ h) :
    ∃ j m : ℕ, bound ≤ j ∧ 0 < m ∧ m%2=1 ∧ 81 ∣ m ∧
      5167+7776*j+17 = 2^e*m ∧ 3^d*m ≡ 137 [MOD 2^h] ∧ 3^t ∣ 8*j+5 := by
  let r := e-5
  let N := 2^(r+h)
  let a := 3^d*81
  have pos2 (i : ℕ) : 0 < 2^i := Nat.pow_pos (by decide : 0 < 2)
  have pn : 0< N := pos2 _
  have pa : a.Coprime N := ((by decide : Nat.Coprime 3 2).pow d (r+h)).mul_left
    ((by decide : Nat.Coprime 81 2).pow_right (r+h))
  have pn3 : (a*3).Coprime N := pa.mul_left ((by decide : Nat.Coprime 3 2).pow_right _)
  obtain ⟨u,hu⟩ := linear_class pn3 pn (a*2) (2^r*137)
  obtain ⟨v,hv⟩ := linear_class ((by decide : Nat.Coprime 8 3).pow_right t)
    (Nat.pow_pos (by decide : 0 < 3)) 5 0
  obtain ⟨i,hi,hj⟩ := Nat.chineseRemainder ((by decide : Nat.Coprime 2 3).pow (r+h) t) u v
  let j := N*(3^t)*bound + i
  have hn : N ∣ N*(3^t)*bound := ⟨3^t*bound,by ring⟩
  have ht : 3^t ∣ N*(3^t)*bound := ⟨N*bound,by ring⟩
  have ju : j ≡ u [MOD N] := (((Nat.modEq_zero_iff_dvd.mpr hn).add_right i).trans (by simpa using hi))
  have jv : j ≡ v [MOD 3^t] := (((Nat.modEq_zero_iff_dvd.mpr ht).add_right i).trans (by simpa using hj))
  have cost : a*(3*j+2) ≡ 2^r*137 [MOD 2^r*2^h] := by
    rw [← pow_add]
    have p := ((ju.mul_left (a*3)).add_right (a*2)).trans hu
    convert p using 1
    ring
  have co : (2^r).Coprime a := (((by decide : Nat.Coprime 3 2).pow d r).mul_left
    ((by decide : Nat.Coprime 81 2).pow_right r)).symm
  have div : 2^r ∣ 3*j+2 := by
    apply co.dvd_of_dvd_mul_left
    exact Nat.modEq_zero_iff_dvd.mp ((cost.of_dvd (dvd_mul_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨w,hw⟩ := div
  have anchor : 3^d*(81*w) ≡ 137 [MOD 2^h] := by
    apply Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (pos2 r))
    rw [hw] at cost
    convert cost using 1
    dsimp [a]
    ring
  have two : 2 ∣ 2^h := by simpa only [pow_one] using (pow_dvd_pow 2 hh)
  have parity := (anchor.of_dvd two)
  change (3^d*(81*w))%2 = 137%2 at parity
  have odd3 := (show 3 ≡ 1 [MOD 2] from by decide).pow d
  change 3^d%2=1^d%2 at odd3
  simp only [one_pow] at odd3
  rw [Nat.mul_mod,odd3] at parity
  have odd : (81*w)%2=1 := by omega
  have posPeriod : 0< N*3^t := Nat.mul_pos pn (Nat.pow_pos (by decide : 0 < 3))
  refine ⟨j,81*w,?_,by omega,odd,dvd_mul_right _ _,?_,anchor,?_⟩
  · have hh' := Nat.mul_le_mul_right bound posPeriod
    dsimp [j]
    omega
  · have er : e = r+5 := by dsimp [r]; omega
    rw [er,pow_add]
    calc
      5167 + 7776*j + 17 = 2592*(3*j+2) := by ring
      _ = 2^r*2^5*(81*w) := by rw [hw]; ring
  · exact Nat.modEq_zero_iff_dvd.mp (((jv.mul_left 8).add_right 5).trans hv)

/-- All nonnegative forward translates by 2^(e−5+h) in j remain in this
one dyadic cylinder. The cofactor translation is exact, including its factor 243. -/
theorem cylinder {e d h j m : ℕ} (he : 5≤ e)
    (base : 5167+7776*j+17=2^e*m) (anchor : 3^d*m ≡ 137 [MOD 2^h]) (k : ℕ) :
    5167+7776*(j+2^(e-5+h)*k)+17 = 2^e*(m+243*2^h*k) ∧
    3^d*(m+243*2^h*k) ≡ 137 [MOD 2^h] := by
  constructor
  · have er : 2^e = 2^(e-5)*32 := by
      conv_lhs => rw [show e = (e-5)+5 by omega, pow_add]
      rfl
    rw [pow_add,Nat.mul_add (2^e),←base,er]
    ring
  · have z : 243*2^h*k ≡ 0 [MOD 2^h] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨243*k,by ring⟩
    exact ((z.add_left m).mul_left (3^d)).trans (by simpa using anchor)

end CollatzConjecture.Tripling303AnchorClasses

namespace CollatzConjecture.Tripling303PairedAnchors

open Function Tripling303AnchorPrices

private theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact (hp x).trans (ih (shortcutStep x))

theorem upper_entry (j : ℕ) :
    shortcutStep^[3] (9*(1531+2304*j)-1) = 5167+7776*j := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  unfold shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- Finite traces from the two fixed seeds give a single dyadic condition paying
both physical labels strictly below B, for any shortcut-invariant predicate. -/
theorem of_traces {e : ℕ} (he : 5 ≤ e) (up : ShortcutReachesOne (Tripling303AnchorPrices.upper e))
    (lo : ShortcutReachesOne (Tripling303AnchorPrices.lower e)) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ {j m h : ℕ}, H ≤ h →
      5167+7776*j+17=2^e*m → 3^(commonExp e)*m ≡ 137 [MOD 2^h] →
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ n : ℕ, 0< n → 38*n< 1531+2304*j → (P n ↔ P 1)) →
        (P (1531+2304*j) ↔ P 1) ∧ (P (5167+7776*j) ↔ P 1) := by
  obtain ⟨u,hu⟩ := up
  obtain ⟨l,hl⟩ := lo
  obtain ⟨H,JU,JL,_,_,payU,payL⟩ := Tripling303AnchorTransfer.paired hu hl
    (27*3^(upExp e)) (2^(e+3)) (27*3^(loExp e)) (2^(e+3))
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨max 1 H,le_max_left ..,?_⟩
  intro j m h prec base anchor P hp interval
  obtain ⟨hm,div⟩ := Tripling303Departures.cofactor base
  obtain ⟨⟨pu,cu,bu⟩,⟨pl,cl,bl⟩⟩ := Tripling303AnchorFit.physical he hm div base anchor
  have hh := (le_max_right 1 H).trans prec
  obtain ⟨upu,feeU⟩ := payU hh pu (by omega : 46≤ 1531+2304*j) cu bu
  obtain ⟨plo,feeL⟩ := payL hh pl (by omega : 46≤ 1531+2304*j) cl bl
  exact ⟨(iterate_label hp (e+3) _).trans ((iterate_label hp JL _).trans (interval _ plo feeL)),
    (iterate_label hp e _).trans ((iterate_label hp JU _).trans (interval _ upu feeU))⟩

private theorem reach_invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

private theorem one : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩

/-- At every departure depth there is an actual class intersecting every ternary
neighborhood in arbitrarily large parents. Both physical labels converge on that
class under the original-parent 38 interval. No anchor trace is a hypothesis. -/
theorem original_interval {e : ℕ} (he : 5 ≤ e) :
    ∃ H : ℕ, 1≤ H ∧
      (∀ t bound, ∃ j m : ℕ, bound≤ j ∧ 0< m ∧ m%2=1 ∧ 81∣m ∧
        5167+7776*j+17=2^e*m ∧ 3^(commonExp e)*m ≡ 137 [MOD 2^H] ∧ 3^t∣8*j+5) ∧
      ∀ {j m : ℕ}, 5167+7776*j+17=2^e*m → 3^(commonExp e)*m ≡ 137 [MOD 2^H] →
        (∀ n : ℕ, 0< n → 38*n< 1531+2304*j → (ReachesOne n ↔ ReachesOne 1)) →
        ReachesOne (1531+2304*j) ∧ ReachesOne (5167+7776*j) := by
  classical
  by_cases both : ShortcutReachesOne (Tripling303AnchorPrices.upper e) ∧ ShortcutReachesOne (Tripling303AnchorPrices.lower e)
  · obtain ⟨H,ph,transfer⟩ := of_traces he both.1 both.2
    refine ⟨H,ph,fun t b => Tripling303AnchorClasses.realizable e _ H t b he ph,?_⟩
    intro j m base anchor interval
    have lab := transfer le_rfl base anchor reach_invariant interval
    exact ⟨lab.1.mpr one,lab.2.mpr one⟩
  · refine ⟨1,by decide,fun t b => Tripling303AnchorClasses.realizable e _ 1 t b he le_rfl,?_⟩
    intro j m base _ interval
    exfalso
    apply both
    rcases traces_or_paid he (Tripling303Departures.envelopes base).1 with hits | pay
    · exact hits
    · have ap := anchor_pos e
      exact ⟨(reachesOne_iff_shortcut _).mp ((interval _ ap.1 pay.1).mpr one),
             (reachesOne_iff_shortcut _).mp ((interval _ ap.2 pay.2).mpr one)⟩

/-- A single M9 interval and strict Below at the original H=4 parent give the actual
(3;0,3) comparison on a nonempty dyadic subprogression at every departure depth. -/
theorem physical {e : ℕ} (he : 5≤ e)
    {tree : TriplingLowClockTree.NCover}
    (cert : TriplingChargedClassRank.gSafe TriplingClockTwoNine.marks 38 38 tree 2 1=true) :
    ∃ H : ℕ, 1≤ H ∧
      (∀ t bound, ∃ j m : ℕ, bound≤ j ∧ 0< m ∧ m%2=1 ∧ 81∣m ∧
        5167+7776*j+17=2^e*m ∧ 3^(commonExp e)*m ≡ 137 [MOD 2^H] ∧ 3^t∣8*j+5) ∧
      ∀ {j m : ℕ}, 5167+7776*j+17=2^e*m → 3^(commonExp e)*m ≡ 137 [MOD 2^H] →
        TriplingAgreementBelowWith (TriplingChargedClassRank.rank TriplingClockTwoNine.marks)
          ReachesOne (1531+2304*j) →
        (ReachesOne (1531+2304*j) ↔ ReachesOne (9*(1531+2304*j)-1)) := by
  obtain ⟨H,pos,nonempty,transfer⟩ := original_interval he
  refine ⟨H,pos,nonempty,?_⟩
  intro j m base anchor below
  have rank_ge : 1531+2304*j ≤ TriplingChargedClassRank.rank TriplingClockTwoNine.marks (1531+2304*j) := by
    unfold TriplingChargedClassRank.rank
    split <;> omega
  have lab := transfer base anchor (fun n p fee =>
    TriplingChargedClassRank.interval_of cert reach_invariant
      (TriplingChargedClassRank.prices _) below p (fee.trans_le rank_ge))
  have step := iterate_label reach_invariant 3 (9*(1531+2304*j)-1)
  rw [upper_entry] at step
  exact ⟨fun _ => step.mpr lab.2,fun _ => lab.1⟩

end CollatzConjecture.Tripling303PairedAnchors

namespace CollatzConjecture.Tripling303DenseFibres

open Function

private theorem reach_step (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

private theorem reach_iter (j n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact (reach_step n).trans (ih (shortcutStep n))

private theorem reach_one : ReachesOne 1 :=
  (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩

private theorem from_seeds (j₀ : ℕ) :
    ∃ h : ℕ, ∀ j, j ≡ j₀ [MOD 2^h] → 38*(5167+7776*j₀)< 1531+2304*j →
      (∀ n : ℕ, 0< n → 38*n< 1531+2304*j → (ReachesOne n ↔ ReachesOne 1)) →
      ReachesOne (1531+2304*j) ∧ ReachesOne (9*(1531+2304*j)-1) := by
  classical
  by_cases hits : ShortcutReachesOne (1531+2304*j₀) ∧ ShortcutReachesOne (5167+7776*j₀)
  · obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := hits
    obtain ⟨H,J,T,_,_,payB,payV⟩ := Tripling303AnchorTransfer.paired ht hu 1 1 4 1
      (by decide) (by decide)
    refine ⟨H,?_⟩
    intro j hj _ interval
    have hb := (hj.mul_left 2304).add_left 1531
    have hv := (hj.mul_left 7776).add_left 5167
    obtain ⟨lb,fb⟩ := payB (le_refl H) (by omega : 0< 1531+2304*j)
      (by omega : 46≤ 1531+2304*j) hb (by omega)
    obtain ⟨lv,fv⟩ := payV (le_refl H) (by omega : 0< 5167+7776*j)
      (by omega : 46≤ 1531+2304*j) hv (by omega)
    have rv := (reach_iter T _).mpr ((interval _ lv fv).mpr reach_one)
    have entry := reach_iter 3 (9*(1531+2304*j)-1)
    rw [Tripling303PairedAnchors.upper_entry] at entry
    exact ⟨(reach_iter J _).mpr ((interval _ lb fb).mpr reach_one), entry.mpr rv⟩
  · refine ⟨0,?_⟩
    intro j _ fee interval
    exfalso
    apply hits
    exact ⟨(reachesOne_iff_shortcut _).mp ((interval (1531+2304*j₀) (by omega) (by omega)).mpr reach_one),
      (reachesOne_iff_shortcut _).mp ((interval _ (by omega) fee).mpr reach_one)⟩

private theorem ternary (r H t bound : ℕ) :
    ∃ z : ℕ, bound≤ z ∧ 3^t∣8*(r+2^H*z)+5 := by
  let a := 8*2^H
  let b := 8*r+5
  let n := 3^t
  have co : a.Coprime n := ((by decide : Nat.Coprime 8 3).pow_right t).mul_left
    ((by decide : Nat.Coprime 2 3).pow H t)
  obtain ⟨v,hv,hn⟩ := Nat.chineseRemainder co 0 (b*(n-1))
  obtain ⟨z,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hv
  have np : 0< n := Nat.pow_pos (by decide)
  have eq : a*z+b ≡ 0 [MOD n] := by
    apply (hn.add_right b).trans
    rw [show b*(n-1)+b=n*b by
      calc _=b*((n-1)+1) := by ring
           _=_ := by rw [Nat.sub_add_cancel np,Nat.mul_comm]]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have dd := Nat.modEq_zero_iff_dvd.mp eq
  have lift : n∣8*(r+2^H*(z+n*bound))+5 := by
    rw [show 8*(r+2^H*(z+n*bound))+5=(a*z+b)+n*(a*bound) by dsimp [a,b]; ring]
    exact dvd_add dd (dvd_mul_right _ _)
  exact ⟨z+n*bound,(Nat.le_mul_of_pos_left bound np).trans (Nat.le_add_left _ _),lift⟩

/-- Every specified, nonempty dyadic cofactor cylinder of the physical H=4 chart
contains a whole finer cylinder where the two original labels reach 1 under M9
Below. Independent ternary precision is available arbitrarily far along that cylinder. -/
theorem physical {e j₀ m₀ k : ℕ} (origin : 5167+7776*j₀+17=2^e*m₀) (odd : m₀%2=1)
    {tree : TriplingLowClockTree.NCover}
    (cert : TriplingChargedClassRank.gSafe TriplingClockTwoNine.marks 38 38 tree 2 1=true) :
    ∃ r H : ℕ, r< 2^H ∧
      (∀ t bound, ∃ z : ℕ, bound≤ z ∧ 3^t∣8*(r+2^H*z)+5) ∧
      ∀ z : ℕ, let j := r+2^H*z
        j ≡ j₀ [MOD 2^k] ∧
        (∃ m : ℕ, m%2=1 ∧ 81∣m ∧ m ≡ m₀ [MOD 2^k] ∧ 5167+7776*j+17=2^e*m) ∧
        (TriplingAgreementBelowWith (TriplingChargedClassRank.rank TriplingClockTwoNine.marks)
            ReachesOne (1531+2304*j) →
          ReachesOne (1531+2304*j) ∧ ReachesOne (9*(1531+2304*j)-1)) := by
  obtain ⟨h,ph⟩ := from_seeds j₀
  let N := h+38*(5167+7776*j₀)+1
  let K := e+k+N
  let r := j₀+2^K
  have big : K< 2^K := Nat.lt_two_pow_self
  have oldlt : j₀< 2^K := by dsimp [K,N] at *; omega
  refine ⟨r,K+1,by dsimp [r]; rw [pow_succ]; omega,ternary r (K+1),?_⟩
  intro z
  let j := r+2^(K+1)*z
  let l := 1+2*z
  have jr : j=j₀+2^K*l := by dsimp [j,r,l]; rw [pow_succ]; ring
  have congrK : j ≡ j₀ [MOD 2^K] := by
    rw [jr,Nat.add_comm]; exact Nat.ModEq.modulus_mul_add
  have ej : e+k+N=K := rfl
  have kK : k≤ K := by dsimp [K]; omega
  change j ≡ j₀ [MOD 2^k] ∧ _ ∧ _
  refine ⟨congrK.of_dvd (Nat.pow_dvd_pow _ kK),?_,?_⟩
  · let m := m₀+2^k*(7776*2^N*l)
    have mEq : 5167+7776*j+17=2^e*m := by
      dsimp [m]
      rw [jr,show 5167+7776*(j₀+2^K*l)+17=(5167+7776*j₀+17)+7776*(2^K*l) by ring,
        origin,←ej,pow_add,pow_add]
      ring
    have parity : m%2=m₀%2 := by
      dsimp [m]; rw [show 2^k*(7776*2^N*l)=2*(3888*2^k*2^N*l) by ring]; omega
    have cm : m ≡ m₀ [MOD 2^k] := by
      dsimp [m]; rw [Nat.add_comm]; exact Nat.ModEq.modulus_mul_add
    exact ⟨m,parity.trans odd,(Tripling303Departures.cofactor mEq).2,cm,mEq⟩
  · intro below
    have hk : h≤ K := by dsimp [K,N]; omega
    have fee : 38*(5167+7776*j₀)< 1531+2304*j := by
      have ge : 2^K≤ j := by dsimp [j,r]; omega
      dsimp [K,N] at big; dsimp [K,N] at ge; omega
    have rank_ge : 1531+2304*j ≤ TriplingChargedClassRank.rank TriplingClockTwoNine.marks (1531+2304*j) := by
      unfold TriplingChargedClassRank.rank
      split <;> omega
    exact ph j (congrK.of_dvd (Nat.pow_dvd_pow _ hk)) fee (fun n pos price =>
      TriplingChargedClassRank.interval_of cert reach_step (TriplingChargedClassRank.prices _)
        below pos (price.trans_le rank_ge))

end CollatzConjecture.Tripling303DenseFibres

namespace CollatzConjecture.Tripling303CofactorResidues

/-- Every odd dyadic cofactor residue is represented on the H=4 physical chart
at every possible exact departure depth. -/
theorem represented (e k c : ℕ) (he : 5≤ e) (odd : c%2=1) :
    ∃ j m : ℕ, 5167+7776*j+17=2^e*m ∧ m%2=1 ∧ m ≡ c [MOD 2^k] := by
  let r := e-5
  let s := k+1
  let N := 2^(r+s)
  let target := 2^r*c
  have cop : Nat.Coprime 243 N := (by decide : Nat.Coprime 243 2).pow_right _
  obtain ⟨u,hu,h⟩ := Nat.chineseRemainder cop 0 (target+162*(N-1))
  obtain ⟨j,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hu
  have pn : 0< N := Nat.pow_pos (by decide)
  have aff : 81*(3*j+2) ≡ 2^r*c [MOD 2^r*2^s] := by
    rw [←pow_add,show 81*(3*j+2)=243*j+162 by ring]
    apply (h.add_right 162).trans
    rw [show target+162*(N-1)+162=N*162+target by
      calc _=162*((N-1)+1)+target := by ring
           _=_ := by rw [Nat.sub_add_cancel pn,Nat.mul_comm 162]]
    exact Nat.ModEq.modulus_mul_add
  have div : 2^r ∣ 3*j+2 := by
    apply ((by decide : Nat.Coprime 2 81).pow_left r).dvd_of_dvd_mul_left
    exact Nat.modEq_zero_iff_dvd.mp ((aff.of_dvd (dvd_mul_right _ _)).trans
       (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨w,hw⟩ := div
  have residue : 81*w ≡ c [MOD 2^s] := by
    apply Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (show 0< 2^r by positivity))
    simpa only [hw,show 81*(2^r*w)=2^r*(81*w) by ring] using aff
  have parity := residue.of_dvd (show 2∣2^s by dsimp [s]; rw [pow_succ]; exact dvd_mul_left _ _)
  refine ⟨j,81*w,?_,(show (81*w)%2=c%2 from parity).trans odd,residue.of_dvd (Nat.pow_dvd_pow _ (by dsimp [s]; omega))⟩
  rw [show e=r+5 by dsimp [r]; omega,pow_add]
  calc 5167 + 7776*j + 17 = 2592*(3*j+2) := by ring
       _ = _ := by rw [hw]; ring

/-- An entire physical cylinder with paid original-parent comparisons exists
inside every odd cofactor residue, with no compatible representative required as input. -/
theorem physical (e k c : ℕ) (he : 5≤ e) (odd : c%2=1)
    {tree : TriplingLowClockTree.NCover}
    (cert : TriplingChargedClassRank.gSafe TriplingClockTwoNine.marks 38 38 tree 2 1=true) :
    ∃ r H : ℕ, r< 2^H ∧
      (∀ t b, ∃ z : ℕ, b≤ z ∧ 3^t∣8*(r+2^H*z)+5) ∧
      ∀ z : ℕ, let j := r+2^H*z
        (∃ m : ℕ, m%2=1 ∧ 81∣m ∧ m ≡ c [MOD 2^k] ∧ 5167+7776*j+17=2^e*m) ∧
        (TriplingAgreementBelowWith (TriplingChargedClassRank.rank TriplingClockTwoNine.marks)
            ReachesOne (1531+2304*j) →
          ReachesOne (1531+2304*j) ∧ ReachesOne (9*(1531+2304*j)-1)) := by
  obtain ⟨j,m,base,po,modulo⟩ := represented e k c he odd
  obtain ⟨r,H,range,cofinal,cover⟩ := Tripling303DenseFibres.physical (k:=k) base po cert
  refine ⟨r,H,range,cofinal,?_⟩
  intro z
  obtain ⟨_,⟨w,oddw,divw,wm,physical⟩,labels⟩ := cover z
  exact ⟨⟨w,oddw,divw,wm.trans modulo,physical⟩,labels⟩

end CollatzConjecture.Tripling303CofactorResidues

#print axioms CollatzConjecture.Tripling303AnchorClasses.realizable
#print axioms CollatzConjecture.Tripling303AnchorPrices.gap_bounds
#print axioms CollatzConjecture.Tripling303AnchorPrices.traces_or_paid
#print axioms CollatzConjecture.Tripling303AnchorTransfer.paired
#print axioms CollatzConjecture.Tripling303AnchorFit.physical
#print axioms CollatzConjecture.Tripling303PairedAnchors.of_traces
#print axioms CollatzConjecture.Tripling303PairedAnchors.original_interval
#print axioms CollatzConjecture.Tripling303PairedAnchors.physical
#print axioms CollatzConjecture.Tripling303AnchorClasses.cylinder
#print axioms CollatzConjecture.Tripling303DenseFibres.physical
#print axioms CollatzConjecture.Tripling303CofactorResidues.represented
#print axioms CollatzConjecture.Tripling303CofactorResidues.physical
