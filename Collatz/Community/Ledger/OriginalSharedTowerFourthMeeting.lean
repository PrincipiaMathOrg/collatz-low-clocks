import Collatz.Community.Ledger.OriginalSharpTowerTwoPairDescent

/-! # Recognizing ordinary meetings after positive-cycle laps

On a binary residue class an iterate of each affine arm is affine in
the class index. Two values therefore decide equality on the whole class.
The 66-step instance aligns a fourth arm with the three previously matched.
-/
namespace CollatzConjecture.OriginalSharedTowerFourthMeeting

open Function
open OriginalSinglePairReduction (upper)
open OriginalSharpTowerTwoPairDescent (Aligned)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 180000

private theorem cylinder (n r a b t : ℕ) : T^[n] (a+b*(r+2^n*t)) =
    T^[n] (a+b*r)+(shortcutSlope n (a+b*r)*b)*t := by
  rw [show a+b*(r+2^n*t)=(a+b*r)+2^n*(b*t) by ring,shortcutIterate_add_pow,Nat.mul_assoc]

/-- A test at the first two representatives is necessary and sufficient. -/
theorem two_values (n r a b c d : ℕ) :
    (∀ t : ℕ,T^[n] (a+b*(r+2^n*t))=T^[n] (c+d*(r+2^n*t))) ↔
    T^[n] (a+b*r)=T^[n] (c+d*r) ∧ T^[n] (a+b*(r+2^n))=T^[n] (c+d*(r+2^n)) := by
  constructor
  · intro all
    exact ⟨by simpa only [Nat.mul_zero,Nat.add_zero] using all 0,
      by simpa only [Nat.mul_one] using all 1⟩
  · rintro ⟨base,next⟩ t
    have one (x y : ℕ) : T^[n] (x+y*(r+2^n))=T^[n] (x+y*r)+shortcutSlope n (x+y*r)*y := by
      simpa only [Nat.mul_one] using cylinder n r x y 1
    rw [one,one,base] at next
    have slope:=Nat.add_left_cancel next
    rw [cylinder,cylinder,base,slope]

abbrev residue : ℕ := 18538617347847
abbrev scaledResidue : ℕ := 13514652046580463

private theorem checked {a b c d : ℕ}
    (base : T^[66] (a+b*residue)=T^[66] (c+d*residue))
    (next : T^[66] (a+b*(residue+2^66))=T^[66] (c+d*(residue+2^66)))
    {Q : ℕ} (phase : Q%2^66=residue) : T^[66] (a+b*Q)=T^[66] (c+d*Q) := by
  have form : Q=residue+2^66*(Q/2^66) :=
    (Nat.mod_add_div Q (2^66)).symm.trans (congrArg (fun x=>x+2^66*(Q/2^66)) phase)
  rw [form]
  exact (two_values ..).mpr ⟨base,next⟩ _

/-- All four paths meet on every member of the unbounded class. -/
theorem post {Q : ℕ} (phase : Q%2^66=residue) :
    T^[66] (1+3^18*Q)=T^[66] (1+3^6*Q) ∧
    T^[66] (1+3^6*Q)=T^[66] (2+3^12*Q) ∧
    T^[66] (2+3^12*Q)=T^[66] (2+Q) := by
  refine ⟨checked (by decide +kernel) (by decide +kernel) phase,
    checked (by decide +kernel) (by decide +kernel) phase,?_⟩
  simpa only [one_mul] using checked (a:=2) (b:=3^12) (c:=2) (d:=1)
      (by decide +kernel) (by decide +kernel) phase

theorem phases {Q q : ℕ} (multiple : q=3^6*Q) (phase : q%2^66=scaledResidue) :
    Q%2^66=residue ∧ q%2^42=OriginalSharedTowerTripleMeeting.residue := by
  have large : q ≡ scaledResidue [MOD 2^66] := phase
  have scaled : 3^6*Q ≡ 3^6*residue [MOD 2^66] :=
    multiple ▸ large.trans (by decide +kernel : scaledResidue ≡ 3^6*residue [MOD 2^66])
  exact ⟨Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow 66 6) scaled,
    large.of_dvd (pow_dvd_pow 2 (by decide : 42≤66))⟩

private theorem odd_step (v : ℕ) : T (1+2*v)=2+3*v := by
  have uneven : ¬Even (1+2*v) := by rw [Nat.even_iff];omega
  rw [shortcutStep,ite_eq_right uneven];omega

/-- Both sides of the fourth actual original pair reach the indicated
tips of the third pair at clocks differing by exactly twelve. -/
theorem fourth {B C D E k w Q : ℕ} (big : 12≤k) (multiple : 3^k*w=3^6*Q)
    (phase : Q%2^66=residue) (three : Aligned B C D k)
    (Chead : T^[112] (upper C)=1+4^k*w)
    (Ehead : 2^23*T^[145] E=2^23+3^5*(4^k*w))
    (other : T^[94] (upper E)=T^[82] D) :
    T^[2*k+176] (upper D)=T^[2*k+188] E ∧ T^[2*k+176] D=T^[2*k+188] (upper E) := by
  obtain ⟨a,ka⟩:=Nat.exists_eq_add_of_le big
  have eline : T^[145] E=1+4^a*(2*3^5*w) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2^23)
    rw [Ehead,ka,pow_add];ring
  have Qline : Q=3^(a+6)*w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3^6)
    rw [←multiple,ka,pow_add,pow_add];ring
  have low : T^[2*a+145] E=1+2*(3^a*3^5*w) := by
    rw [iterate_add_apply,eline,OriginalCycleCenterDescent.laps];ring
  have single : T^[1+(2*a+145)] E=2+Q := by
    rw [iterate_add_apply,low,iterate_one,odd_step,Qline,pow_add];ring
  have mid : T^[2*k+112] (upper C)=1+3^6*Q := by
    rw [iterate_add_apply,Chead,OriginalCycleCenterDescent.laps,multiple]
  have L : T^[2*k+178] (upper C)=T^[66] (1+3^6*Q) := by
    rw [show 2*k+178=66+(2*k+112) by ring,iterate_add_apply,mid]
  have R : T^[2*k+188] E=T^[66] (2+Q) := by
    rw [show 2*k+188=66+(1+(2*a+145)) by omega,iterate_add_apply,single]
  have crosses:=post phase
  have advance {x y i j : ℕ} (d : ℕ) (hit : T^[i] x=T^[j] y) : T^[d+i] x=T^[d+j] y :=
    (iterate_add_apply T d i x).trans ((congrArg (T^[d]) hit).trans (iterate_add_apply T d j y).symm)
  have carry:=advance 24 three.lower_second
  rw [show 24+(2*k+154)=2*k+178 by ring,show 24+(2*k+152)=2*k+176 by ring] at carry
  refine ⟨carry.symm.trans (L.trans ((crosses.2.1.trans crosses.2.2).trans R.symm)),?_⟩
  have last:=advance (2*k+94) other
  rw [show 2*k+94+94=2*k+188 by ring,show 2*k+94+82=2*k+176 by ring] at last
  exact last.symm

#print axioms two_values
#print axioms post
#print axioms fourth
end CollatzConjecture.OriginalSharedTowerFourthMeeting
