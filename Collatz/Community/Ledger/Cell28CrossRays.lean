import Collatz.Community.Ledger.Cell28CrossLoop
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.Cell28CrossRays
open Cell28CrossLoop
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def spacing (j : ℕ) := 1024*4^j
def scale (j : ℕ) := 27*3^j
def period (j : ℕ) := spacing j*2147483648
def onRay (t j : ℕ) := ∃ m w,Cell28Triangle.x t=11+spacing j*m ∧ scale j*m=4065589829+2147483648*w

private theorem start (j : ℕ) : ∃ t m w,Cell28Triangle.x t=11+spacing j*m ∧
    scale j*m=4065589829+2147483648*w := by
  have ca : (spacing j).Coprime 12157665459056928801 :=
    Nat.Coprime.mul_left (by decide : Nat.Coprime 1024 12157665459056928801)
      ((by decide : Nat.Coprime 4 12157665459056928801).pow_left j)
  have cb : (scale j).Coprime 2147483648 :=
    Nat.Coprime.mul_left (by decide : Nat.Coprime 27 2147483648)
      ((by decide : Nat.Coprime 3 2147483648).pow_left j)
  obtain ⟨x,_,hx⟩:=Nat.exists_mul_mod_eq_of_coprime 458780416876107897 ca (by decide)
  obtain ⟨y,_,hy⟩:=Nat.exists_mul_mod_eq_of_coprime 4065589829 cb (by decide)
  let z:=Nat.chineseRemainder (by decide : Nat.Coprime 12157665459056928801 2147483648) x y
  let m:=z.val+12157665459056928801*2147483648
  have xs : m ≡ x [MOD 12157665459056928801] := by
    dsimp only [m];change (_+_)%_=x%_;rw [Nat.add_mul_mod_self_left];exact z.property.1
  have ys : m ≡ y [MOD 2147483648] := by
    dsimp only [m];change (_+_)%_=y%_;rw [Nat.mul_comm 12157665459056928801 2147483648,Nat.add_mul_mod_self_left];exact z.property.2
  have left : spacing j*m ≡ 458780416876107897 [MOD 12157665459056928801] := (xs.mul_left _).trans hx
  have right : scale j*m ≡ 4065589829 [MOD 2147483648] := (ys.mul_left _).trans hy
  have sp : 0<spacing j := by unfold spacing;positivity
  have sc : 0<scale j := by unfold scale;positivity
  have l:=Nat.le_mul_of_pos_left m sp
  have r:=Nat.le_mul_of_pos_left m sc
  have big : 458780416876107897≤ m := by dsimp [m];omega
  obtain ⟨t,ht⟩:=(Nat.modEq_iff_dvd' (show 458780416876107897≤ spacing j*m by omega)).mp left.symm
  obtain ⟨w,hw⟩:=(Nat.modEq_iff_dvd' (show 4065589829≤ scale j*m by omega)).mp right.symm
  refine ⟨t,m,w,?_,by omega⟩
  unfold Cell28Triangle.x
  omega

theorem progression (j : ℕ) : ∃ t,∀ q,onRay (t+period j*q) j := by
  obtain ⟨t,m,w,xt,kw⟩:=start j
  refine ⟨t,fun q=>⟨m+12157665459056928801*(2147483648*q),w+scale j*(12157665459056928801*q),?_,?_⟩⟩
  · unfold Cell28Triangle.x at xt ⊢
    unfold period
    rw [Nat.mul_add,←Nat.add_assoc,xt]
    ring
  · rw [Nat.mul_add,kw]
    ring

theorem cofinal (j bound : ℕ) : ∃ t,bound<t ∧ onRay t j := by
  obtain ⟨t,ray⟩:=progression j
  have pp : 0<period j := by unfold period spacing;positivity
  have le:=Nat.le_mul_of_pos_left (bound+1) pp
  exact ⟨_,by omega,ray (bound+1)⟩

private theorem separated {t j k : ℕ} (before : j<k) (first : onRay t j) (later : onRay t k) : False := by
  obtain ⟨m,w,old,phase⟩:=first
  obtain ⟨n,_,last,_⟩:=later
  have f : spacing k=spacing j*(4*4^(k-(j+1))) := by
    unfold spacing
    conv_lhs => rw [show k=j+1+(k-(j+1)) by omega,pow_add,pow_succ]
    ring
  rw [f] at last
  have e : spacing j*m=spacing j*((4*4^(k-(j+1)))*n) := by rw [←Nat.mul_assoc];omega
  have sp : 0<spacing j := by unfold spacing;positivity
  have mm:=Nat.eq_of_mul_eq_mul_left sp e
  have two : 2 ∣ m := by
    use 2*(4^(k-(j+1))*n)
    rw [mm]
    ring
  have even:=dvd_mul_of_dvd_right two (scale j)
  rw [phase] at even
  omega

theorem disjoint {t j k : ℕ} (a : onRay t j) (b : onRay t k) : j=k := by
  rcases lt_trichotomy j k with f | f | f
  · exact False.elim (separated f a b)
  · exact f
  · exact False.elim (separated f b a)

#print axioms disjoint
#print axioms progression
#print axioms cofinal
end CollatzConjecture.Cell28CrossRays
