import Collatz.Community.Ledger.TernaryDonorWords
namespace CollatzConjecture.OriginalTwoRowWords
open Function
open private affine from Collatz.Community.Ledger.TernaryDonorWords
set_option maxHeartbeats 1600000

/-- false selects row303; true selects row314. -/
def base (r : Bool) : ℕ := if r then 119602 else 128971
def span (r : Bool) : ℕ := if r then 147456 else 589824
def child (r : Bool) : ℕ := if r then 29899 else 20404
def delta (r : Bool) : ℕ := if r then 36864 else 93312
def left (r : Bool) : ℕ := if r then 10 else 9
def back (r : Bool) : ℕ := if r then 8 else 0
def right (r : Bool) : ℕ := if r then 14 else 13
def upper (r : Bool) : ℕ := if r then 12 else 4
def source (r : Bool) (i : ℕ) := base r+span r*i
def donor (r : Bool) (i : ℕ) := child r+delta r*i

private theorem receipt (r : Bool) :
    2^(back r)∣delta r ∧ 2^(left r)∣span r ∧ 2^(upper r)∣9*delta r ∧ 2^(right r)∣9*span r ∧
    shortcutStep^[back r] (child r)=shortcutStep^[left r] (base r) ∧
    shortcutSlope (back r) (child r)*(delta r/2^(back r))=
      shortcutSlope (left r) (base r)*(span r/2^(left r)) ∧
    shortcutStep^[upper r] (9*child r-1)=shortcutStep^[right r] (9*base r-1) ∧
    shortcutSlope (upper r) (9*child r-1)*(9*delta r/2^(upper r))=
      shortcutSlope (right r) (9*base r-1)*(9*span r/2^(right r)) := by cases r <;> decide +kernel

theorem contacts (r : Bool) (i : ℕ) :
    shortcutStep^[back r] (donor r i)=shortcutStep^[left r] (source r i) ∧
    shortcutStep^[upper r] (9*donor r i-1)=shortcutStep^[right r] (9*source r i-1) := by
  obtain ⟨dl,bl,du,bu,eq1,c1,eq2,c2⟩:=receipt r
  have change9 (n d : ℕ) (p : 0<n) : 9*(n+d*i)-1=9*n-1+(9*d)*i := by
    rw [Nat.mul_add,Nat.mul_assoc];omega
  unfold donor source
  rw [change9 _ _ (by cases r <;> decide : 0<child r),change9 _ _ (by cases r <;> decide : 0<base r),
    affine _ _ _ _ dl,affine _ _ _ _ bl,affine _ _ _ _ du,affine _ _ _ _ bu,eq1,c1,eq2,c2]
  exact ⟨rfl,rfl⟩

theorem cost (r : Bool) (i : ℕ) : 81000*donor r i<60831*source r i := by
  cases r <;> simp only [donor,source,child,base,delta,span,Bool.false_eq_true,ite_false,ite_true] <;> omega

def seed (r : Bool) : ℕ := if r then 11470 else 2101
def exponent (t : ℕ) := 827+54*t
def value (r : Bool) (t : ℕ) := 2^(exponent t)-seed r

theorem dyadic (r : Bool) (t : ℕ) :
    (∃ i,value r t=source r i) ∧ ¬3^171 ∣ 32*value r t-5 := by
  have mod : (2:ℕ)^(exponent t) ≡ 2^827 [MOD 81] := by
    unfold exponent;rw [pow_add,pow_mul]
    have per : (2:ℕ)^54 ≡ 1 [MOD 81] := by decide +kernel
    simpa only [one_pow,Nat.mul_one] using (per.pow t).mul_left (2^827)
  have m : (2:ℕ)^(exponent t)%81=2^827%81 := mod
  have dv : 65536 ∣ (2:ℕ)^(exponent t) := pow_dvd_pow 2 (by unfold exponent;omega : 16≤exponent t)
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 24≤exponent t by unfold exponent;omega)
  constructor
  · refine ⟨value r t/span r,?_⟩
    cases r <;> simp only [value,source,span,base,seed,Bool.false_eq_true,ite_false,ite_true] <;> omega
  intro big
  obtain ⟨v,e⟩:=(by decide +kernel : (81:ℕ)∣3^171).trans big
  cases r <;> simp only [value,seed,Bool.false_eq_true,ite_false,ite_true] at e <;> omega

theorem not_mixed (r : Bool) (t e : ℕ) : value r t+12≠2^e := by
  have expo : 32≤exponent t := by unfold exponent;omega
  have bound:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 30≤exponent t-1 by omega)
  have exp : (2:ℕ)^(exponent t)=2*2^(exponent t-1) := by
    calc (2:ℕ)^(exponent t)=2^(1+(exponent t-1)) := congrArg (fun z : ℕ => (2:ℕ)^z) (by omega)
         _ = _ := by rw [pow_add];rfl
  intro same
  have upper : (2:ℕ)^e<2^(exponent t) := by cases r <;> simp [value,seed] at same <;> omega
  have small : e<exponent t := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp upper
  have lower:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show e≤exponent t-1 by omega)
  cases r <;> simp [value,seed] at same <;> omega

#print axioms contacts
#print axioms cost
#print axioms dyadic
#print axioms not_mixed
end CollatzConjecture.OriginalTwoRowWords
