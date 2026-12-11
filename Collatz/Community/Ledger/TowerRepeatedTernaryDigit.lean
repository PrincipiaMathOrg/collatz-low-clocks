import Collatz.Community.Ledger.PaidTowerFixedPoint
import Collatz.Community.Ledger.DeepTowerJumpTwo
import Mathlib.Data.Nat.ModEq

/-! # The canonical tower as a repeated final ternary digit

Removing all factors of two from the lower endpoint in the known positive
nine-progression leaves an odd ternary unit q. The upper endpoint reduces
to 3^j q + q%3, appending j−1 zeros and then a copy of the final digit. The admissible j are one progression of difference three
for each q. The direction from q to its extension alone suffices for the
global statement; this file does not assume that it holds. -/
namespace CollatzConjecture.TowerRepeatedTernaryDigit

open Function

/-- The least possible number of intervening powers beyond the two
required by the level-two comparison, indexed by the last two ternary digits. -/
def extra (r : ℕ) : ℕ := if r=1 ∨ r=2 then 0 else if r=5 ∨ r=7 then 1 else 2

/-- Choose the parity of the halving count so the lower endpoint is 2 modulo 3. -/
def multiplier (q : ℕ) : ℕ := if q%3=1 then 2 else 1

private theorem mult_mod (q : ℕ) : multiplier (q%9)=multiplier q := by
  unfold multiplier
  rw [show q%9%3=q%3 by omega]

private theorem four_mod (h : ℕ) : (4:ℕ)^h ≡ 4^(h%3) [MOD 9] := by
  have one : (4:ℕ)^(3*(h/3)) ≡ 1 [MOD 9] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (4:ℕ)^3 ≡ 1 [MOD 9] by decide).pow (h/3)
  have decomp := Nat.mod_add_div h 3
  calc
    4^h = 4^(h%3)*4^(3*(h/3)) := by rw [← pow_add,decomp]
    _ ≡ 4^(h%3)*1 [MOD 9] := one.mul_left _
    _ = _ := Nat.mul_one _

/-- Each odd-part address has one allowed phase modulo three. -/
theorem address_iff {q h : ℕ} (unit : q%3≠0) :
    (4^h*(multiplier q*q))%9=2 ↔ h%3=extra (q%9) := by
  have table : ∀ r : Fin 9, ∀ j : Fin 3, r.val%3≠0 →
      ((4^j.val*(multiplier r.val*r.val))%9=2 ↔ j.val=extra r.val) := by decide
  have hmod : 4^h*(multiplier q*q) ≡ 4^(h%3)*(multiplier (q%9)*(q%9)) [MOD 9] := by
    rw [mult_mod]
    exact (four_mod h).mul ((Nat.mod_modEq q 9).symm.mul_left (multiplier q))
  have u : (q%9)%3 ≠ 0 := by omega
  exact (show (4^h*(multiplier q*q))%9=2 ↔ (4^(h%3)*(multiplier (q%9)*(q%9)))%9=2 by rw [show _ = _ from hmod]).trans
    (table ⟨q%9,Nat.mod_lt _ (by decide)⟩ ⟨h%3,Nat.mod_lt _ (by decide)⟩ u)

private theorem even_label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have even : Even (2*n) := ⟨n,by omega⟩
  have step : shortcutStep (2*n)=n := by rw [shortcutStep,ite_eq_left even]; omega
  simpa only [step] using inv (2*n)

private theorem both {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h q : ℕ) :
    (P (4^h*q) ↔ P q) ∧ (P (9*(4^h*q)+2) ↔ P (3^(h+2)*q+2)) := by
  have lo := (FixedPointTowerShadow.iterate_pair h q).1
  rw [show (1+4^h*q)-1 = 4^h*q by omega] at lo
  have hi := (FixedPointTowerShadow.iterate_pair h (3*q)).2
  have eq : 3*(1+4^h*(3*q))-1 = 9*(4^h*q)+2 := by
    have e : 3*(1+4^h*(3*q)) = 9*(4^h*q)+3 := by ring
    omega
  have out : 2+3^(h+1)*(3*q)=3^(h+2)*q+2 := by rw [show h+2=(h+1)+1 by omega,pow_succ 3 (h+1)];ring
  rw [eq,out] at hi
  constructor
  · simpa only [lo] using OneFamilyChainEndToEnd.label_iterate inv (2*h) (4^h*q)
  · simpa only [hi] using OneFamilyChainEndToEnd.label_iterate inv (2*h) (9*(4^h*q)+2)

private theorem labels {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {q h : ℕ} (unit : q%3≠0) :
    let x := 4^h*(multiplier q*q)
    (P x ↔ P q) ∧ (P (9*x+2) ↔ P (3^(h+2)*q+q%3)) := by
  dsimp only
  by_cases one : q%3=1
  · rw [show multiplier q=2 by simp [multiplier,one],one]
    obtain ⟨l,r⟩ := both inv h (2*q)
    refine ⟨l.trans (even_label inv q),r.trans ?_⟩
    rw [show 3^(h+2)*(2*q)+2=2*(3^(h+2)*q+1) by ring]
    exact even_label inv _
  · have two : q%3=2 := by omega
    rw [show multiplier q=1 by simp [multiplier,one],one_mul,two]
    exact both inv h q

private theorem decompose (x : ℕ) (rx : x%9=2) :
    ∃ q h, Odd q ∧ q%3≠0 ∧ x=4^h*(multiplier q*q) ∧ h%3=extra (q%9) := by
  obtain ⟨k,q,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
  let h := k/2
  have one : (4:ℕ)^h ≡ 1 [MOD 3] := by simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] by decide).pow h
  have rx3 : x%3=2 := by omega
  have finish (unit : q%3≠0) (eq : x=4^h*(multiplier q*q)) :
      ∃ q h, Odd q ∧ q%3≠0 ∧ x=4^h*(multiplier q*q) ∧ h%3=extra (q%9) := by
    exact ⟨q,h,odd,unit,eq,(address_iff unit).mp (by rwa [←eq])⟩
  rcases Nat.mod_two_eq_zero_or_one k with ke|ko
  · have pow : (2:ℕ)^k=4^h := by rw [show k=2*h by dsimp [h];omega,pow_mul];rfl
    rw [pow] at form
    have r : x ≡ q [MOD 3] := by rw [form]; simpa only [one_mul] using one.mul_right q
    have two : q%3=2 := (show x%3=q%3 from r).symm.trans rx3
    apply finish (by omega)
    simpa [multiplier,two] using form
  · have pow : (2:ℕ)^k=4^h*2 := by rw [show k=2*h+1 by dsimp [h];omega,pow_succ,pow_mul];rfl
    rw [pow,Nat.mul_assoc] at form
    have r : x ≡ 2*q [MOD 3] := by rw [form]; simpa only [one_mul] using one.mul_right (2*q)
    have one' : q%3=1 := by change x%3=(2*q)%3 at r; omega
    apply finish (by omega)
    simpa [multiplier,one'] using form

/-- At a supplied digit address each original canonical tower comparison
is exactly the corresponding pair of labels. -/
theorem tower_iff_at_address {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w q h : ℕ} (unit : q%3≠0)
    (crest : 3^(s+2)*w=1+4*(4^h*(multiplier q*q))) :
    PhysicalBinaryRank.Tower P s w ↔ (P q ↔ P (3^(h+2)*q+q%3)) := by
  obtain ⟨lo,hi⟩ := labels (P:=P) (h:=h) inv unit
  have base := FixedPointTowerShadow.tower_iff inv (h:=1) crest
  have e : 2+3^(1+1)*(4^h*(multiplier q*q))=9*(4^h*(multiplier q*q))+2 := by
    change 2+9*(4^h*(multiplier q*q))=_
    omega
  rw [e] at base
  exact base.trans (iff_congr lo hi)

/-- Every nonfree canonical tower has its own digit rule. The original
crest fixes the lower endpoint, and the exponent obeys the same phase
condition as the global test. -/
theorem tower_has_digit_address {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (phase : (3^(s+2)*w)%4=1) :
    ∃ q h, Odd q ∧ q%3≠0 ∧ h%3=extra (q%9) ∧
      3^(s+2)*w=1+4*(4^h*(multiplier q*q)) ∧
      (PhysicalBinaryRank.Tower P s w ↔ (P q ↔ P (3^(h+2)*q+q%3))) := by
  let c := 3^(s+2)*w
  let x := c/4
  have cd : c=1+4*x := by dsimp [x]; omega
  have div : 9 ∣ c := by
    refine ⟨3^s*w,?_⟩
    dsimp [c]
    rw [pow_add]
    ring
  have rx : x%9=2 := by
    obtain ⟨i,eq⟩ := div
    omega
  obtain ⟨q,h,odd,unit,form,addr⟩ := decompose x rx
  have crest : 3^(s+2)*w=1+4*(4^h*(multiplier q*q)) := by rwa [←form]
  exact ⟨q,h,odd,unit,addr,crest,tower_iff_at_address inv unit crest⟩

/-- Conversely, every admissible address comes from a canonical tower
with an odd ternary-unit cofactor. -/
theorem digit_address_has_tower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {q h : ℕ} (unit : q%3≠0) (addr : h%3=extra (q%9)) :
    ∃ s w, Odd w ∧ w%3≠0 ∧ (3^(s+2)*w)%4=1 ∧
      3^(s+2)*w=1+4*(4^h*(multiplier q*q)) ∧
      (PhysicalBinaryRank.Tower P s w ↔ (P q ↔ P (3^(h+2)*q+q%3))) := by
  let x := 4^h*(multiplier q*q)
  let c := 1+4*x
  have rx : x%9=2 := (address_iff unit).mpr addr
  have div : 9 ∣ c := Nat.dvd_of_mod_eq_zero (by dsimp [c]; omega)
  obtain ⟨i,ci⟩ := div
  have ip : i≠0 := by dsimp [c] at ci; omega
  obtain ⟨s,w,wunit,form⟩ := Nat.exists_eq_pow_mul_and_not_dvd ip 3 (by decide)
  have crest : c=3^(s+2)*w := by rw [ci,form,pow_add]; ring
  have wo : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra! notOdd
    have z : w%2=0 := by omega
    have m : c%2=0 := by rw [crest,Nat.mul_mod,z]; simp
    dsimp [c] at m
    omega
  have phase : (3^(s+2)*w)%4=1 := by rw [←crest]; dsimp [c]; omega
  exact ⟨s,w,wo,fun r => wunit (Nat.dvd_of_mod_eq_zero r),phase,crest.symm,
    tower_iff_at_address inv unit crest.symm⟩

/-- One ternary rule on odd units. For q modulo nine equal to 1,2 the
first exponent is 2; for 5,7 it is 3; for 4,8 it is 4. Subsequent
exponents add three. -/
def DigitTest (P : ℕ→Prop) : Prop :=
  ∀ q : ℕ, Odd q → q%3≠0 → ∀ r : ℕ,
    P q → P (3^(extra (q%9)+3*r+2)*q+q%3)

theorem progression_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t : ℕ, P (9*t+2) → P (81*t+20)) ↔ DigitTest P := by
  constructor
  · intro all q _ unit r hq
    let h := extra (q%9)+3*r
    have small : extra (q%9)<3 := by unfold extra; split <;> first | decide | split <;> decide
    have modh : h%3=extra (q%9) := by dsimp [h]; omega
    let x := 4^h*(multiplier q*q)
    have rx : x%9=2 := (address_iff unit).mpr modh
    have ex : x=9*(x/9)+2 := by omega
    obtain ⟨lo,hi⟩ := labels (h:=h) inv unit
    apply hi.mp
    have rule := all (x/9)
    rw [←ex,show 81*(x/9)+20=9*x+2 by omega] at rule
    exact rule (lo.mpr hq)
  · intro test t ht
    let x := 9*t+2
    have rx : x%9=2 := by dsimp [x];omega
    obtain ⟨q,h,odd,unit,form,res⟩ := decompose x rx
    obtain ⟨lo,hi⟩ := labels (h:=h) inv unit
    rw [←form] at lo hi
    have hq := lo.mp ht
    have eh : extra (q%9)+3*(h/3)=h := by omega
    have ext := test q odd unit (h/3) hq
    rw [eh] at ext
    have actual := hi.mpr ext
    change P (9*(9*t+2)+2) at actual
    simpa only [show 9*(9*t+2)+2=81*t+20 by ring] using actual

/-- Proving all of the directed digit extensions is equivalent to global
convergence. No unconditional subfamily of extensions is asserted here. -/
theorem collatz_iff_digit_test : (∀ n, 0<n → ReachesOne n) ↔ DigitTest ReachesOne :=
  DeepTowerJumpTwo.collatz_iff_nine_progression.trans
    (progression_iff OneFamilyChainEndToEnd.reachesOne_shortcut_invariant)

#print axioms tower_has_digit_address
#print axioms digit_address_has_tower
#print axioms progression_iff
#print axioms collatz_iff_digit_test
end CollatzConjecture.TowerRepeatedTernaryDigit
