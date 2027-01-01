import Collatz.Community.Ledger.RayFortyExitParityControl
import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.RayFortyExitParityLift
open Function
open RayFortyExitParityControl (State step run initialWord bounded_alignment HH OO HO OH)
open private pow_odd foldl_none from Collatz.Community.Ledger.RayFortyExitParityControl

private def realize (st : State) (a b : ℕ) : Prop :=
  (b:ℤ)=(3:ℤ)^st.power*(a:ℤ)+st.offset ∧ (a:ℤ)%9=st.residue

private def bit (o : Bool) : ℤ := if o then 1 else 0

/-- The ordinary lower orbit implements the successive parity choices. -/
def Follows : List Bool → ℕ → Prop
  | [], _ => True
  | o::word, a => (a:ℤ)%2=bit o ∧ Follows word (shortcutStep a)

private theorem even_cast (a : ℕ) (phase : (a:ℤ)%2=0) :
    (shortcutStep a:ℤ)=(a:ℤ)/2 := by
  have even : a%2=0 := by omega
  simp only [shortcutStep,Nat.even_iff,ite_eq_left even,Int.natCast_ediv,Nat.cast_ofNat]

private theorem odd_cast (a : ℕ) (phase : (a:ℤ)%2=1) :
    (shortcutStep a:ℤ)=(3*(a:ℤ)+1)/2 := by
  have ne : a%2≠0 := by omega
  simp only [shortcutStep,Nat.even_iff,ite_eq_right ne,Int.natCast_ediv,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_mul,Nat.cast_one]

private theorem half_residue {a r : ℤ} (even : a%2=0) (unit : a%9=r) :
    (a/2)%9=5*r%9 := by omega

private theorem odd_residue {a r : ℤ} (odd : a%2=1) (unit : a%9=r) :
    ((3*a+1)/2)%9=5*(3*r+1)%9 := by omega

private theorem upper_parity {e : ℕ} {b a z : ℤ} (eq : z=(3:ℤ)^e*a+b) :
    z%2=((a%2)+(b%2))%2 := by
  rw [eq,Int.add_emod,Int.mul_emod,pow_odd,one_mul,Int.emod_emod]

private theorem step_sound {s t : State} {a b : ℕ} {o : Bool}
    (same : realize s a b) (phase : (a:ℤ)%2=bit o) (hit : step s o=some t) :
    realize t (shortcutStep a) (shortcutStep b) := by
  rcases s with ⟨e,offset,r⟩
  obtain ⟨label,residue⟩ := same
  change (b:ℤ)=(3:ℤ)^e*(a:ℤ)+offset at label
  change (a:ℤ)%9=r at residue
  have upper := upper_parity label
  cases o with
  | false =>
    have lowerEven : (a:ℤ)%2=0 := phase
    by_cases off : offset%2=0
    · have upperEven : (b:ℤ)%2=0 := by omega
      simp only [step,off,ite_true,Bool.false_eq_true,ite_false] at hit
      injection hit with named
      subst t
      constructor
      · change (shortcutStep b:ℤ)=(3:ℤ)^e*(shortcutStep a:ℤ)+offset/2
        rw [even_cast _ upperEven,even_cast _ lowerEven,label]
        exact HH e offset a off lowerEven
      · change (shortcutStep a:ℤ)%9=5*r%9
        rw [even_cast _ lowerEven]
        exact half_residue lowerEven residue
    · have offOdd : offset%2=1 := by omega
      have upperOdd : (b:ℤ)%2=1 := by omega
      simp only [step,ite_eq_right off,Bool.false_eq_true,ite_false] at hit
      injection hit with named
      subst t
      constructor
      · change (shortcutStep b:ℤ)=(3:ℤ)^(e+1)*(shortcutStep a:ℤ)+(3*offset+1)/2
        rw [odd_cast _ upperOdd,even_cast _ lowerEven,label]
        exact HO e offset a offOdd lowerEven
      · change (shortcutStep a:ℤ)%9=5*r%9
        rw [even_cast _ lowerEven]
        exact half_residue lowerEven residue
  | true =>
    have lowerOdd : (a:ℤ)%2=1 := phase
    by_cases off : offset%2=0
    · have upperOdd : (b:ℤ)%2=1 := by omega
      simp only [step,off,ite_true] at hit
      injection hit with named
      subst t
      constructor
      · change (shortcutStep b:ℤ)=(3:ℤ)^e*(shortcutStep a:ℤ)+(3*offset+1-3^e)/2
        rw [odd_cast _ upperOdd,odd_cast _ lowerOdd,label]
        exact OO e offset a off lowerOdd
      · change (shortcutStep a:ℤ)%9=5*(3*r+1)%9
        rw [odd_cast _ lowerOdd]
        exact odd_residue lowerOdd residue
    · have offOdd : offset%2=1 := by omega
      have upperEven : (b:ℤ)%2=0 := by omega
      cases e with
      | zero => simp [step,off] at hit
      | succ e =>
        simp only [step,ite_eq_right off,ite_true,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at hit
        injection hit with named
        subst t
        constructor
        · change (shortcutStep b:ℤ)=(3:ℤ)^e*(shortcutStep a:ℤ)+(offset-3^e)/2
          rw [even_cast _ upperEven,odd_cast _ lowerOdd,label]
          exact OH e offset a offOdd lowerOdd
        · change (shortcutStep a:ℤ)%9=5*(3*r+1)%9
          rw [odd_cast _ lowerOdd]
          exact odd_residue lowerOdd residue

private theorem run_sound {w : List Bool} {s t : State} {a b : ℕ}
    (same : realize s a b) (follows : Follows w a) (hit : run s w=some t) :
    realize t (shortcutStep^[w.length] a) (shortcutStep^[w.length] b) := by
  induction w generalizing s a b with
  | nil =>
    change some s=some t at hit
    cases hit
    exact same
  | cons o w ih =>
    cases first : step s o with
    | none => simp [run,first,foldl_none] at hit
    | some middle =>
      have tail : run middle w=some t := by simpa only [run,List.foldl_cons,first,Option.bind_some] using hit
      obtain ⟨lower,more⟩ := follows
      exact ih (step_sound same lower first) more tail

private theorem choose_bit (a S : ℕ) (oddS : S%2=1) (o : Bool) :
    ∃ p : ℕ, ((a+S*p:ℕ):ℤ)%2=bit o := by
  cases o <;> by_cases even : a%2=0
  · exact ⟨0,by simp only [bit,Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero]; omega⟩
  · exact ⟨1,by simp only [bit,Bool.false_eq_true,ite_false,Nat.mul_one]; omega⟩
  · exact ⟨1,by simp only [bit,ite_true,Nat.mul_one]; omega⟩
  · exact ⟨0,by simp only [bit,ite_true,Nat.mul_zero,add_zero]; omega⟩

private theorem slope_one {a : ℕ} {o : Bool} (phase : (a:ℤ)%2=bit o) :
    shortcutSlope 1 a=(if o then 3 else 1) := by
  change (if Even a then 1 else 3)*1=(if o then 3 else 1)
  rw [Nat.mul_one]
  cases o with
  | false =>
    have h : Even a := Nat.even_iff.mpr (by change (a:ℤ)%2=0 at phase; omega)
    simp only [ite_eq_left h,Bool.false_eq_true,ite_false]
  | true =>
    have h : ¬Even a := by rw [Nat.even_iff]; change (a:ℤ)%2=1 at phase; omega
    simp only [ite_eq_right h,ite_true]

/-- Each prescribed parity consumes one binary bit on an odd-slope chart.
    After the whole word the ordinary endpoint again has odd affine slope. -/
theorem affine_word (word : List Bool) (a S : ℕ) (oddS : S%2=1) :
    ∃ r d U : ℕ, U%2=1 ∧ ∀ z : ℕ,
      Follows word (a+S*(r+2^word.length*z)) ∧
      shortcutStep^[word.length] (a+S*(r+2^word.length*z))=d+U*z := by
  induction word generalizing a S with
  | nil =>
    exact ⟨0,a,S,oddS,fun _ => by simp only [List.length_nil,pow_zero,one_mul,zero_add,
      Follows,iterate_zero_apply,and_self]⟩
  | cons o word ih =>
    obtain ⟨p,basePhase⟩ := choose_bit a S oddS o
    let start := a+S*p
    let factor : ℕ := if o then 3 else 1
    let stride := factor*S
    have strideOdd : stride%2=1 := by
      cases o with
      | false => simpa only [stride,factor,Bool.false_eq_true,ite_false,one_mul] using oddS
      | true =>
        change (3*S)%2=1
        rw [Nat.mul_mod,oddS]
    have address (x : ℕ) : a+S*(p+2*x)=start+2^1*(S*x) := by dsimp only [start]; ring
    have same (x : ℕ) : ((a+S*(p+2*x):ℕ):ℤ)%2=bit o := by
      rw [address]
      push_cast
      change ((start:ℤ)+2*(S*x:ℕ))%2=bit o
      have pmod : (start:ℤ)%2=bit o := basePhase
      omega
    have first (x : ℕ) : shortcutStep (a+S*(p+2*x))=shortcutStep start+stride*x := by
      rw [address]
      have shift := shortcutIterate_add_pow 1 start (S*x)
      rw [iterate_one,slope_one basePhase] at shift
      exact shift.trans (by dsimp only [stride,factor]; rw [Nat.mul_assoc])
    obtain ⟨r,d,U,Uodd,tail⟩ := ih (shortcutStep start) stride strideOdd
    refine ⟨p+2*r,d,U,Uodd,?_⟩
    intro z
    have coord : (p+2*r)+2^(o::word).length*z=p+2*(r+2^word.length*z) := by
      rw [List.length_cons,pow_succ (2:ℕ)]
      ring
    rw [coord]
    constructor
    · change ((a+S*(p+2*(r+2^word.length*z)):ℕ):ℤ)%2=bit o ∧
        Follows word (shortcutStep (a+S*(p+2*(r+2^word.length*z))))
      exact ⟨same _,(first _).symm ▸ (tail z).1⟩
    · rw [List.length_cons,iterate_succ_apply,first]
      exact (tail z).2

private theorem forced_prefix {a : ℕ} {tail : List Bool} (o : Bool)
    (phase : Follows (initialWord o++tail) a) : if o then a%2=1 else a%4=2 := by
  cases o with
  | true =>
    change a%2=1
    have odd : (a:ℤ)%2=1 := phase.1
    omega
  | false =>
    change a%4=2
    have evenI : (a:ℤ)%2=0 := phase.1
    have even : a%2=0 := by omega
    have odd : (shortcutStep a:ℤ)%2=1 := phase.2.1
    rw [even_cast _ evenI] at odd
    omega

/-- The uniform control is realized on a dyadic subprogression of any such
    physical exit chart. The initial parity remains exact. -/
theorem affine_alignment {j S : ℕ} (jp : 1≤j) (oddS : S%2=1) (unitStride : S%9=0)
    (a : ℕ) (odd : Bool) :
    ∃ r d U clock : ℕ, clock≤32*(j+3)^2 ∧ U%2=1 ∧
      ∀ z : ℕ, let q := a+S*(r+2^clock*z); let y := d+U*z
        (if odd then q%2=1 else q%4=2) ∧ y%9=1 ∧
        shortcutStep^[clock] q=y ∧ shortcutStep^[clock] (3^(j+2)*q+2)=9*y-1 := by
  let res : ℤ := (a:ℤ)%9
  have resOk : 0≤res ∧ res<9 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  obtain ⟨tail,clock,control⟩ := bounded_alignment jp res resOk odd
  let word := initialWord odd++tail
  obtain ⟨r,d,U,uo,chart⟩ := affine_word word a S oddS
  refine ⟨r,d,U,word.length,clock,uo,?_⟩
  intro z
  dsimp only
  let q := a+S*(r+2^word.length*z)
  have qPhase : ((q:ℕ):ℤ)%9=res := by
    have sq : (S:ℤ)%9=0 := by omega
    change ((a+S*(r+2^word.length*z):ℕ):ℤ)%9=(a:ℤ)%9
    push_cast
    rw [Int.add_emod,Int.mul_emod,sq,zero_mul,Int.zero_emod,add_zero,Int.emod_emod]
  have init : realize ⟨j+2,2,res⟩ q (3^(j+2)*q+2) := by
    refine ⟨?_,qPhase⟩
    change ((3^(j+2)*q+2:ℕ):ℤ)=(3:ℤ)^(j+2)*(q:ℤ)+2
    push_cast
    rfl
  have hit := run_sound init (chart z).1 control
  have eq : (shortcutStep^[word.length] (3^(j+2)*q+2):ℤ) =
      9*(shortcutStep^[word.length] q:ℤ)-1 := hit.1
  have unit : (shortcutStep^[word.length] q:ℤ)%9=1 := hit.2
  have dyadic := forced_prefix odd (chart z).1
  have ranged : (shortcutStep^[word.length] q)%9=1 := by exact_mod_cast unit
  have lifted : shortcutStep^[word.length] (3^(j+2)*q+2) = 9*shortcutStep^[word.length] q-1 := by omega
  exact ⟨dyadic,by simpa only [q,(chart z).2] using ranged,
    (chart z).2,by simpa only [q,(chart z).2] using lifted⟩

#print axioms run_sound
#print axioms affine_word
#print axioms affine_alignment
end CollatzConjecture.RayFortyExitParityLift
