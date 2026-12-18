import Collatz.Community.Ledger.OriginalSignedWallPairRigidity
import Collatz.Community.Ledger.OriginalSignedWallSingleChild
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! # A fixed ordinary child word determines the next binary grade

A word reaching either original signed arm determines every available
binary digit of C+6. If the translated word constant is nonzero, its
two-adic valuation is the exact child grade once enough parent digits
are available. If the constant vanishes, the same-center rigidity theorem
excludes a strict paired descent while the four clocks have the required
precision. No assumed formula for C enters the word test.
-/
namespace CollatzConjecture.OriginalSignedWallChildGrade

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff itinerary)
open OriginalSignedWallSingleChild (Chart SingleChild)
open private mag gain shift val from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep

def difference (a b : ℕ) := max a b-min a b

private theorem delta_mod (a b m : ℕ) : a≡b [MOD m] ↔ m∣difference a b := by
  rcases le_total a b with ab|ba
  · simp only [difference,max_eq_right ab,min_eq_left ab]
    exact Nat.modEq_iff_dvd' ab
  · simp only [difference,max_eq_left ba,min_eq_right ba]
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' ba)

private theorem address {s C K h : ℕ} (zero : 2^h∣3^s*C+K) :
    2^h∣C+6 ↔ K ≡ 6*3^s [MOD 2^h] := by
  have total : 3^s*(C+6)+K ≡ 6*3^s [MOD 2^h] := by
    have p:=(Nat.modEq_zero_iff_dvd.mpr zero).add_left (6*3^s)
    simpa only [show 6*3^s+(3^s*C+K)=3^s*(C+6)+K by ring,Nat.add_zero] using p
  constructor
  · intro dv
    have no : 3^s*(C+6) ≡ 0 [MOD 2^h] := Nat.modEq_zero_iff_dvd.mpr (dv.mul_left _)
    exact ((by simpa only [Nat.zero_add] using no.add_right K) : 3^s*(C+6)+K ≡ K [MOD 2^h]).symm.trans total
  · intro eq
    have no : 3^s*(C+6)≡0 [MOD 2^h] := Nat.ModEq.add_right_cancel' K
      (by simpa only [Nat.zero_add] using total.trans eq.symm)
    exact ((by decide : Nat.Coprime 2 3).pow h s).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp no)

private theorem fixed {s C K H : ℕ} (closed : 2^H∣3^s*C+K) (different : K≠6*3^s)
    (held : (difference K (6*3^s)).factorization 2 < H) :
    (C+6).factorization 2=(difference K (6*3^s)).factorization 2 := by
  let n:=difference K (6*3^s)
  have np : n≠0 := by dsimp only [n,difference];omega
  have cc : C+6≠0 := by omega
  have levels (h) (cap : h≤H) : h≤(C+6).factorization 2 ↔ h≤n.factorization 2 := by
    rw [←Nat.prime_two.pow_dvd_iff_le_factorization cc,←Nat.prime_two.pow_dvd_iff_le_factorization np]
    exact (address ((pow_dvd_pow 2 cap).trans closed)).trans (delta_mod _ _ _)
  have a:=(levels (n.factorization 2) held.le).mpr le_rfl
  have b:=levels (n.factorization 2+1) (by change n.factorization 2<H at held;omega)
  change (C+6).factorization 2=n.factorization 2
  omega

/-- This integer is the constant in the lower child's ordinary word at
the signed center of the chosen target arm. -/
def wordConstant (v : List Bool) (i : ℕ) (rev : Bool) :=
  offset v+2^v.length*(mag^[i] (if rev then 55 else 6))

private theorem closed {B C d w i : ℕ} {rev : Bool} {v : List Bool}
    (bp : 0<B) (mass : B+6=2^d*w) (pre : i≤d)
    (word : Route v C (T^[i] (if rev then 9*B-1 else B))) :
    2^(d-i+v.length)∣3^(odds v)*C+wordConstant v i rev := by
  let a:=if rev then 55 else 6
  let x:=if rev then 9*B-1 else B
  let m:=if rev then 9*w else w
  have form : x+a=2^d*m := by
    cases rev
    · simpa only [x,a,m,Bool.false_eq_true,ite_false] using mass
    · change 9*B-1+55=2^d*(9*w)
      rw [show 9*B-1+55=9*(B+6) by omega,mass];ring
  have endpt:=shift form i pre
  have raw : 2^v.length*T^[i] x=3^(odds v)*C+offset v := (route_iff ..).mp word
  refine ⟨gain i a*m,?_⟩
  change 3^(odds v)*C+(offset v+2^v.length*(mag^[i] a))=_
  calc _ = (3^(odds v)*C+offset v)+2^v.length*(mag^[i] a) := by ring
       _ = 2^v.length*(T^[i] x+mag^[i] a) := by rw [←raw];ring
       _ = _ := by rw [endpt,pow_add];ring

/-- Congruence at every available power of two is necessary and sufficient
for that power to divide the child's signed-center coordinate. -/
theorem word_address {B C d w i h : ℕ} {rev : Bool} {v : List Bool}
    (bp : 0<B) (mass : B+6=2^d*w) (pre : i≤d) (bits : h≤d-i+v.length)
    (word : Route v C (T^[i] (if rev then 9*B-1 else B))) :
    2^h∣C+6 ↔ wordConstant v i rev ≡ 6*3^(odds v) [MOD 2^h] :=
  address ((pow_dvd_pow 2 bits).trans (closed bp mass pre word))

/-- Every strictly cheaper successful fixed comparison eventually sends
the child to one finite, explicitly determined grade, in either order.
The other child arm can use any ordinary clock j. -/
theorem next_grade {B C d w i k j : ℕ} {rev : Bool} {v : List Bool}
    (bp : 0<B) (cp : 0<C) (lt : C<B) (mass : B+6=2^d*w) (ow : Odd w)
    (lo : i+8≤d) (hi : k+8≤d) (available : max v.length j+8≤d-i+v.length)
    (word : Route v C (T^[i] (if rev then 9*B-1 else B)))
    (other : T^[k] (if rev then B else 9*B-1)=T^[j] (9*C-1)) :
    let K:=wordConstant v i rev; let F:=6*3^(odds v); let g:=(difference K F).factorization 2
    K≠F ∧ (g<d-i+v.length → (C+6).factorization 2=g) := by
  let K:=wordConstant v i rev
  let F:=6*3^(odds v)
  have pre : i≤d := by omega
  have nonzero : K≠F := by
    intro same
    have dv : 2^(d-i+v.length)∣C+6 := (word_address bp mass pre le_rfl word).mpr
      (by change K ≡ F [MOD _];rw [same])
    obtain ⟨g,z,oz,cform⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : C+6≠0)
    have minG : d-i+v.length≤g := by
      rw [←val oz cform]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mp dv
    have vl : v.length+8≤g := by omega
    have jl : j+8≤g := by omega
    have link:=(itinerary word).1.symm
    have equal : B=C := by
      cases rev
      · simp only [Bool.false_eq_true,ite_false] at link other
        exact ((OriginalSignedWallPairRigidity.rigidity (rev:=false) bp cp mass cform ow oz lo hi vl jl).mp ⟨link,other⟩).2.1
      · simp only [ite_true] at link other
        exact ((OriginalSignedWallPairRigidity.rigidity (rev:=true) bp cp mass cform ow oz hi lo jl vl).mp ⟨other,link⟩).2.1
    omega
  exact ⟨nonzero,fun h => fixed (closed bp mass pre word) nonzero h⟩

/-- The two certified affine charts always leave the large-grade domain.
Their child's exact grade is 3 or 23, regardless of the original input. -/
theorem chart_grade {v : Chart} {B C : ℕ} (edge : SingleChild v B C) :
    (C+6).factorization 2=(if v=.decrease then 3 else 23) := by
  have dv : 2^v.data.shift∣3^v.data.degree*C+v.data.intercept := ⟨B+6,edge.equation⟩
  have h:=@fixed v.data.degree C v.data.intercept v.data.shift dv
  cases v <;> exact (h (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)

#print axioms word_address
#print axioms next_grade
#print axioms chart_grade
end CollatzConjecture.OriginalSignedWallChildGrade
