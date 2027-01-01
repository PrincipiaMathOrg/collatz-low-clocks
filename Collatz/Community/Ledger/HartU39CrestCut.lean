import Collatz.Community.Ledger.UStarValuationClock
import Mathlib.NumberTheory.Multiplicity

-- BEGIN SUBMISSION BODY
/-! # A funded-gate cutoff at the Hart crest

The N=39 chart has an even entrance followed by a variable odd crest. At
`WalletUnifiedResidual.V J` no affordable gate is incident anywhere on that
forced prefix. A receiver whose forward word consists of odds and then
halvings must spend an exponential number of terminal halvings to hit the
crest. The reusable arithmetic statement works at any strict arm budget.
These exclusions do not rule out paths that use additional blocks.
-/
namespace CollatzConjecture.HartU39CrestCut
open Function
open WalletUnifiedResidual (V)
open TriplingNineStackedThree (Bottom)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 8192

def y (s : ℕ) : ℕ := 445 + 1458*s
def u (s : ℕ) : ℕ := 335584824664 + 1099511627776*s
def buyer (s : ℕ) : ℕ := 82 + 576*u s
def upper (s : ℕ) : ℕ := 3^41*y s - 1
def lower (s : ℕ) : ℕ := 3^19*y s + 1

theorem chart (s : ℕ) : 729*u s + 104 = 2^39*y s ∧
    81*buyer s + 14 = 2^45*y s ∧ buyer s = (2^45*y s - 14)/81 := by
  have h : 729*u s+104=2^39*y s := by simp only [u,y]; ring
  have b : 81*buyer s+14=2^45*y s := calc
    _ = 64*(729*u s+104) := by simp only [buyer]; ring
    _ = 64*(2^39*y s) := by rw [h]
    _ = _ := by ring
  refine ⟨h,b,?_⟩
  rw [← Nat.eq_sub_of_add_eq b, Nat.mul_div_cancel_left _ (by decide)]

theorem clocks (s : ℕ) :
    shortcutStep^[45] (buyer s) = lower s ∧
    shortcutStep^[45] (9*buyer s-1) = upper s :=
  ⟨UStarValuationClock.lower_clock (u s) 17 (y s) (chart s).1,
   UStarValuationClock.upper_clock (u s) 39 (y s) (chart s).1⟩

private theorem upper_succ (s : ℕ) : upper s+1 = 3^41*y s := by
  unfold upper
  have p : 0 < 3^41*y s := Nat.mul_pos (by decide) (by unfold y; omega)
  omega

/-- Exact valuation, stated as divisibility by consecutive powers. -/
theorem v3_upper (s : ℕ) : 3^41 ∣ upper s+1 ∧ ¬3^42 ∣ upper s+1 := by
  rw [upper_succ]
  refine ⟨dvd_mul_right _ _, fun d => ?_⟩
  rw [show (3:ℕ)^42=3^41*3 by decide] at d
  have h : 3 ∣ y s := Nat.dvd_of_mul_dvd_mul_left (by decide) d
  clear d
  unfold y at h
  omega

theorem exact_ratios (s : ℕ) :
    2^45*(upper s+1) = 3^45*buyer s + 14*3^41 ∧
    2^45*(324*lower s) = (81*324*3^19)*buyer s + 14*324*3^19 + 324*2^45 := by
  obtain ⟨_,b,_⟩ := chart s
  rw [upper_succ,lower]
  constructor
  · calc
      _ = 3^41*(2^45*y s) := by ring
      _ = _ := by rw [←b]; ring
  · calc
      _ = (324*3^19)*(2^45*y s)+324*2^45 := by ring
      _ = _ := by rw [←b]; ring

theorem interval_ratio (s : ℕ) : 0 < lower s ∧ 324*lower s < buyer s := by
  constructor
  · unfold lower; omega
  · unfold lower buyer u y
    linarith only [Nat.zero_le s]

private theorem price_eq (J : ℕ → ℕ) (c : ℕ) : V J c =
    if WalletUnifiedResidual.mark J c then
      (if WalletUniformScale.mark J c then c/128 else c/8)
    else TriplingNineStackedThree.rank c := rfl

private theorem stacked_eq (c : ℕ) : TriplingNineStackedThree.rank c =
    if TriplingNineStackedThree.Free c then TriplingNineStackedThree.weight (TriplingNineStackedThree.tier c)*c
    else TriplingNineStackedThree.weight 5*(152*c) := rfl

private theorem weight_pos (t : ℕ) : 0 < TriplingNineStackedThree.weight t := by
  have h : TriplingNineStackedThree.weight t = (match t with
    | 5 => 24583*2308*3073*3641^2
    | 4 => 2308*3073*3641^2
    | 3 => 3073*3641^2
    | 2 => 3641^2
    | 1 => 3641
    | _ => 1) := rfl
  rw [h]
  split <;> decide

/-- A lower bound independent of the clock and of which mark fires. -/
theorem price_floor (J : ℕ → ℕ) (c : ℕ) : c/128 ≤ V J c := by
  rw [price_eq]
  split
  · split <;> omega
  · rw [stacked_eq]
    split
    · exact (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (weight_pos _))
    · exact (Nat.div_le_self _ _).trans <|
        (show c ≤ 152*c by omega).trans (Nat.le_mul_of_pos_left _ (weight_pos _))

theorem funded_face_cut (J : ℕ → ℕ) {b c : ℕ} (bot : Bottom b)
    (paid : V J c < V J b) : c < 128*b := by
  have h := (price_floor J c).trans_lt paid
  rw [WalletBottomFork.face J b bot] at h
  omega

private theorem buyer_bottom (s : ℕ) : Bottom (buyer s) := Or.inr (Or.inr (by unfold buyer; omega))

private theorem big_half (s : ℕ) : 1152*buyer s+1 < upper s/2 := by
  have eq := upper_succ s
  have cp : 2304*buyer s+5 < 3^41*y s := by
    unfold buyer u y
    linarith only [Nat.zero_le s]
  rw [←eq] at cp
  clear eq
  omega

private theorem even_entrance {s k w : ℕ} (lock : 3^41*y s+1=2^(k+1)*w) :
    Even (upper s) ∧ upper s/2=2^k*w-1 := by
  rw [← upper_succ s, pow_succ, show (2:ℕ)^k*2*w=2*(2^k*w) by ring] at lock
  rw [Nat.even_iff]
  omega

private theorem step_eq (x : ℕ) : shortcutStep x = if Even x then x/2 else (3*x+1)/2 := rfl

private theorem halves (h z : ℕ) : shortcutStep^[h] (2^h*z) = z := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [iterate_succ_apply, pow_succ, show (2:ℕ)^h*2*z=2*(2^h*z) by ring, step_eq,
        if_pos (even_two_mul _), Nat.mul_div_cancel_left _ (by decide)]
      exact ih

/-- Arithmetic form of a word consisting of `a` odd letters followed by
`h` even letters. The shift equation keeps the exact prefix price. -/
theorem odd_even_word {a h A v : ℕ} (pos : 0 < v) (hd : 2^h ∣ 3^a*v-1)
    (endpoint : shortcutStep^[h+a] (2^a*v-1) = A) :
    2^a*(2^h*A+1) = 3^a*((2^a*v-1)+1) := by
  obtain ⟨z,hz⟩ := hd
  rw [iterate_add_apply, AdjacentMergeRow18717.odd_run a v pos, hz, halves] at endpoint
  have pv : 0 < 2^a*v := by positivity
  have qv : 0 < 3^a*v := by positivity
  subst z
  rw [Nat.sub_add_cancel (show 1 ≤ 2^a*v by omega), ← hz, Nat.sub_add_cancel (show 1 ≤ 3^a*v by omega)]
  ring

/-- Exact even entrance and odd crest; every vertex in that prefix is too
large to be either arm of a strictly affordable gate. -/
theorem no_incident_gate (J : ℕ → ℕ) {s k w c : ℕ} (pos : 0 < w)
    (lock : 3^41*y s+1=2^(k+1)*w) (paid : V J c < V J (buyer s)) :
    ∀ j ≤ k+1, c < shortcutStep^[j] (upper s) ∧ 9*c-1 < shortcutStep^[j] (upper s) := by
  have cost := funded_face_cut J (buyer_bottom s) paid
  have half := big_half s
  obtain ⟨even,eq⟩ := even_entrance lock
  clear lock paid
  intro j hj
  cases j with
  | zero => simp only [iterate_zero_apply]; omega
  | succ j =>
    rw [iterate_succ_apply,step_eq,if_pos even,eq]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
    have he : 2^k*w=2^j*(2^i*w) := by rw [hi,pow_add]; ring
    rw [he,AdjacentMergeRow18717.odd_run _ _ (by positivity)]
    have ge : 2^k*w ≤ 3^j*(2^i*w) := he.trans_le <|
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    omega

private theorem pow3_dvd_tail {k a h x A t : ℕ} (hk : t ≤ k) (ha : t ≤ a)
    (xp : 0 < x) (hx : 3^k ∣ x)
    (eq : 2^a*(2^h*(x-1)+1)=3^a*(A+1)) : 3^t ∣ 2^h-1 := by
  have cop := Nat.coprime_pow_primes t a (by decide : Nat.Prime 3) (by decide : Nat.Prime 2) (by decide)
  have whole : 3^t ∣ 2^a*(2^h*(x-1)+1) := by
    rw [eq]
    exact dvd_trans (pow_dvd_pow _ ha) (dvd_mul_right _ _)
  have left := cop.dvd_of_dvd_mul_left whole
  have right : 3^t ∣ 2^h*x := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hk) hx) _
  have add : (2:ℕ)^h*(x-1)+1+(2^h-1)=2^h*x := by
    have e := Nat.sub_add_cancel (show 1≤x by omega)
    have p : 0 < (2:ℕ)^h := by positivity
    have f : (2:ℕ)^h-1+1 = 2^h := Nat.sub_add_cancel p
    calc
      _ = 2^h*(x-1)+(2^h-1+1) := by omega
      _ = 2^h*((x-1)+1) := by rw [f]; ring
      _ = _ := by rw [e]
  have newRight : 3^t ∣ (2^h*(x-1)+1)+(2^h-1) := by rw [add]; exact right
  exact (Nat.dvd_add_iff_right left).mpr newRight

/-- Core cut. The endpoint loss `-1` uses natural subtraction. In particular
this does not assume that the odd prefix is short or the last block is fixed. -/
theorem odd_even_cut {k w a h A : ℕ} (wp : 0 < w) (w3 : ¬3 ∣ w)
    (small : A+1 < 2^k*w-1)
    (eq : 2^a*(2^h*(3^k*w-1)+1)=3^a*(A+1)) :
    k < a ∧ 0 < h ∧ h < a ∧ 3^k ∣ 2^h-1 ∧ 2^a ≤ A+1 := by
  let x := 3^k*w
  have xp : 0 < x := by dsimp [x]; positivity
  have short : A+1 < x-1 := small.trans_le (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide) k)) 1)
  have hd : 3^k ∣ x := dvd_mul_right _ _
  have mass : 2^a*(2^h*(x-1)+1)=3^a*(A+1) := eq
  have vanish : h ≠ 0 := by
    intro eh
    have e : 2^a*x=3^a*(A+1) := by simpa only [eh,pow_zero,one_mul,Nat.sub_add_cancel (show 1≤x by omega)] using mass
    by_cases le : a ≤ k
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
      have e' : 3^a*(2^a*(3^d*w))=3^a*(A+1) := by
        calc
          _ = 2^a*x := by dsimp [x]; rw [hd,pow_add]; ring
          _ = _ := e
      have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^a) e'
      have lower : 2^k*w ≤ 2^a*(3^d*w) := by
        have b : (2:ℕ)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
        calc
          _ = 2^a*(2^d*w) := by rw [hd,pow_add]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b)
      omega
    · have dd : 3^(k+1) ∣ 2^a*x := by
        rw [e]
        exact dvd_trans (pow_dvd_pow _ (by omega : k+1≤a)) (dvd_mul_right _ _)
      have co := Nat.coprime_pow_primes (k+1) a (by decide : Nat.Prime 3) (by decide : Nat.Prime 2) (by decide)
      have dx := co.dvd_of_dvd_mul_left dd
      change 3^(k+1) ∣ 3^k*w at dx
      rw [pow_succ] at dx
      exact w3 (Nat.dvd_of_mul_dvd_mul_left (by positivity) dx)
  have hp : 0 < h := by omega
  have p2 : 1 < (2:ℕ)^h := by
    have e : (2:ℕ)^1 ≤ 2^h := Nat.pow_le_pow_right (by decide) hp
    exact lt_of_lt_of_le (by decide) e
  have deep : k < a := by
    by_contra! low
    have dvd := pow3_dvd_tail low (le_refl a) xp hd mass
    have b : (3:ℕ)^a ≤ 2^h := (Nat.le_of_dvd (by omega) dvd).trans (Nat.sub_le _ _)
    have e : 3^a*(x-1) ≤ 3^a*(A+1) := calc
      _ ≤ 2^h*(x-1) := Nat.mul_le_mul_right _ b
      _ ≤ 2^a*(2^h*(x-1)+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
      _ = _ := mass
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left short (by positivity))) e
  have lag : h < a := by
    by_contra! le
    have b : (3:ℕ)^a ≤ 2^a*2^h := calc
      _ ≤ 4^a := Nat.pow_le_pow_left (by decide) _
      _ = 2^a*2^a := by rw [show (4:ℕ)=2*2 by decide,mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)
    have e : 3^a*(x-1) ≤ 3^a*(A+1) := calc
      _ ≤ (2^a*2^h)*(x-1) := Nat.mul_le_mul_right _ b
      _ = 2^a*(2^h*(x-1)) := by ring
      _ ≤ 2^a*(2^h*(x-1)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := mass
    exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left short (by positivity))) e
  have cp := Nat.coprime_pow_primes a a (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide)
  have dA : 2^a ∣ 3^a*(A+1) := by rw [←mass]; exact dvd_mul_right _ _
  exact ⟨deep,hp,lag,pow3_dvd_tail (le_refl k) deep.le xp hd mass,
    Nat.le_of_dvd (by omega) (cp.dvd_of_dvd_mul_left dA)⟩

private theorem even_of_div (h : ℕ) (d : 3 ∣ 2^h-1) : Even h := by
  have aux : ∀ n : ℕ, (2^n : ℕ)%3 = if n%2=0 then 1 else 2 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
  rw [Nat.even_iff]
  by_contra he
  have e := aux h
  rw [if_neg he] at e
  have p : 0 < (2:ℕ)^h := by positivity
  have dm := Nat.mod_eq_zero_of_dvd d
  generalize (2:ℕ)^h = x at e p dm
  omega

/-- Exact order condition for the terminal even block, via LTE on 4^g-1. -/
theorem halving_period {k h : ℕ} (kp : 0 < k) (hp : 0 < h) (d : 3^k ∣ 2^h-1) :
    2*3^(k-1) ∣ h := by
  have d3 : 3 ∣ 2^h-1 := dvd_trans (by simpa only [pow_one] using pow_dvd_pow 3 kp) d
  obtain ⟨g,hg⟩ := even_of_div h d3
  have gn : g ≠ 0 := by omega
  have x : (2:ℕ)^h=4^g := by rw [show h=2*g by omega,pow_mul]; rfl
  rw [x] at d
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have nn : (4:ℕ)^g-1 ≠ 0 := by
    have p : (4:ℕ)^1 ≤ 4^g := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ee := Nat.multiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1)
      (by decide : Odd (3:ℕ)) (by decide) (by decide) (by decide) gn
  simp only [one_pow] at ee
  have neq : (3:ℕ) ≠ 1 := by decide
  have m := (Nat.pow_dvd_iff_le_multiplicity neq nn).mp d
  rw [ee, show (4:ℕ)-1=3 by decide, Nat.multiplicity_self (by decide : 1 < (3:ℕ))] at m
  have dg : 3^(k-1) ∣ g := (Nat.pow_dvd_iff_le_multiplicity neq gn).mpr (by omega)
  rw [show h=2*g by omega]
  exact Nat.mul_dvd_mul_left _ dg

/-- An actual V J candidate with an odd block and a final halving block needs
at least `2*3^(k-1)` halvings, and more odds than halvings. This quantity
cannot exceed the logarithmic arm budget. The assumed word is expressed by
its forced affine identity. -/
theorem funded_odd_even_cut (J : ℕ → ℕ) {s k w a h c A : ℕ} (wp : 0 < w) (kp : 0 < k)
    (lock : 3^41*y s+1=2^(k+1)*w)
    (paid : V J c < V J (buyer s)) (arm : A=c ∨ A=9*c-1)
    (eq : 2^a*(2^h*(3^k*w-1)+1)=3^a*(A+1)) :
    2*3^(k-1) ∣ h ∧ 2*3^(k-1) ≤ h ∧ h < a ∧ 2^a ≤ 1152*buyer s := by
  have cost := funded_face_cut J (buyer_bottom s) paid
  have armSize : A+1 ≤ 1152*buyer s := by rcases arm with rfl|rfl <;> omega
  have half := big_half s
  have hs := (even_entrance lock).2
  have w3 : ¬3 ∣ w := by
    intro d
    have dd : 3 ∣ 2^(k+1)*w := dvd_mul_of_dvd_right d _
    rw [←lock] at dd
    have df : 3 ∣ 3^41*y s := dvd_trans (by decide : 3 ∣ 3^41) (dvd_mul_right _ _)
    exact (by decide : ¬3 ∣ (1:ℕ)) ((Nat.dvd_add_iff_right df).mpr dd)
  clear lock
  obtain ⟨_,hp,ha,dh,hA⟩ := odd_even_cut wp w3 (by omega : A+1 < 2^k*w-1) eq
  have per := halving_period kp hp dh
  exact ⟨per,Nat.le_of_dvd hp per,ha,hA.trans armSize⟩

/-- At any lift satisfying this size bound, the obstruction excludes the
entire receiver grammar, with no a priori limit on either block length.
The least solution in the chart for each exact k satisfies the size guard. -/
theorem no_odd_even_small_lift (J : ℕ → ℕ) {s k w a h c A : ℕ}
    (wp : 0 < w) (deep : 5 ≤ k) (size : y s < 1458*2^(k+1))
    (lock : 3^41*y s+1=2^(k+1)*w) (paid : V J c < V J (buyer s))
    (arm : A=c ∨ A=9*c-1) : 2^a*(2^h*(3^k*w-1)+1) ≠ 3^a*(A+1) := by
  intro eq
  have coeff : (1152*2^45*1458:ℕ) ≤ 81*2^60 := by decide +kernel
  have ht : 81*(1152*buyer s) < 81*2^(k+61) := calc
    _ < 1152*(81*buyer s+14) := by omega
    _ = (1152*2^45)*y s := by rw [(chart s).2.1]; ring
    _ < (1152*2^45)*(1458*2^(k+1)) := Nat.mul_lt_mul_of_pos_left size (by decide)
    _ = (1152*2^45*1458)*2^(k+1) := by ring
    _ ≤ (81*2^60)*2^(k+1) := Nat.mul_le_mul_right _ coeff
    _ = _ := by rw [show k+61=60+(k+1) by omega,pow_add]; ring
  have cap : 1152*buyer s < 2^(k+61) := Nat.lt_of_mul_lt_mul_left ht
  have grow : ∀ j : ℕ, j+66 ≤ 2*3^(j+4) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show j+1+4=j+4+1 by omega, pow_succ]
      omega
  have force : k+61 ≤ 2*3^(k-1) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le deep
    rw [hj, show 5+j+61=j+66 by omega, show 5+j-1=j+4 by omega]
    exact grow j
  obtain ⟨_,hmin,hlt,ab⟩ := funded_odd_even_cut J wp (by omega) lock paid arm eq
  have ak : k+61 ≤ a := force.trans (hmin.trans hlt.le)
  have bnd : (2:ℕ)^(k+61) ≤ 2^a := Nat.pow_le_pow_right (by decide) ak
  exact (Nat.not_le_of_gt cap) (bnd.trans ab)

theorem no_orbit_word_small_lift (J : ℕ → ℕ) {s k w a h c v : ℕ}
    (wp : 0 < w) (vp : 0 < v) (deep : 5 ≤ k) (size : y s < 1458*2^(k+1))
    (lock : 3^41*y s+1=2^(k+1)*w) (paid : V J c < V J (buyer s))
    (arm : 2^a*v-1=c ∨ 2^a*v-1=9*c-1) (tail : 2^h ∣ 3^a*v-1) :
    shortcutStep^[h+a] (2^a*v-1) ≠ 3^k*w-1 := by
  intro hit
  exact no_odd_even_small_lift J wp deep size lock paid arm (odd_even_word vp tail hit)

/-- Concrete reusable-cut control: 63 reaches 182 by six odds and two evens. -/
example : shortcutStep^[8] 63 = 182 := by decide +kernel

#print axioms chart
#print axioms clocks
#print axioms v3_upper
#print axioms exact_ratios
#print axioms interval_ratio
#print axioms price_floor
#print axioms no_incident_gate
#print axioms odd_even_cut
#print axioms halving_period
#print axioms funded_odd_even_cut
end CollatzConjecture.HartU39CrestCut
-- END
