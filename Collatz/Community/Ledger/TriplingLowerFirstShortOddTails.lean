import Collatz.Community.Ledger.TriplingLowerFirstShortFiftyFour
import Collatz.Community.Ledger.TriplingLowerFirstShortJointDoubling

/-! Dyadic thresholds for the three signed odd-gap coordinates. -/

namespace CollatzConjecture.TriplingLowerFirstShortOddTails
open TriplingAffineRoute
open private residue from Collatz.Community.Ledger.TriplingLowerFirstShortCrest
open private link buy terminal upper from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

private theorem tail0 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (coord : 8*d=3*c+1) (deep : 2^99∣d)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨z,zz⟩:=deep
  have row : 717897987691852588770249*k+433529639941239699053435=649037107316853453566312041152512*z := by linarith only [physical,cv,coord,zz]
  have kr : k%649037107316853453566312041152512=279225855747260911279471378415837 := residue (r:=279225855747260911279471378415837) (by decide) row (by decide)
  let n:=k/649037107316853453566312041152512
  have kk : k=279225855747260911279471378415837+649037107316853453566312041152512*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let bound : Form := (12029372319030529268848683595507552952606148643717281811,27961268099211805599111040962608669912962864076581502976)
  let donor : Form := (146818124965205654385973145897649681760828608126910459,341266430625080616499784447825346237184768222622121984)
  let cofactor : Form := (432711270300189130633913668349471399370775,1005801093983363371687997619639577290473472)
  have bb : B=value bound n := by dsimp only [bound,value];linarith only [physical,parent,kk]
  have ub : 9*B-1=value (upper bound) n := by
    dsimp only [bound,value,upper] at bb ⊢;clear * -bb;omega
  rw [ub,bb]
  rw [bb] at below
  have left := (link hp bound donor 162 97 (by decide +kernel) n).trans
    (terminal hp hw bound donor (by decide) n below)
  have right := (link hp (upper bound) cofactor 51 0 (by decide +kernel) n).trans
    (terminal hp hw bound cofactor (by decide) n below)
  exact left.trans right.symm

private theorem tail2 {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35) (coord : 32*d=27*c+4) (deep : 2^47∣d)
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  obtain ⟨z,zz⟩:=deep
  have row : 6461081889226673298932241*k+3901766759471157291480275=576460752303423488*z := by linarith only [physical,cv,coord,zz]
  have kr : k%576460752303423488=217945986230852445 := residue (r:=217945986230852445) (by decide) row (by decide)
  let n:=k/576460752303423488
  have kk : k=217945986230852445+576460752303423488*n := by rw [←kr];exact (Nat.mod_add_div _ _).symm
  clear_value n
  let bound : Form := (9389364773519701488722423318407462680595,24834594913169465967604879497273513345024)
  let donor : Form := (5371730287421442585031980368349102079,14208069330435305753492688289275052032)
  let cofactor : Form := (337746962244576485450816023,893330826186800816380182528)
  have bb : B=value bound n := by dsimp only [bound,value];linarith only [physical,parent,kk]
  have ub : 9*B-1=value (upper bound) n := by
    dsimp only [bound,value,upper] at bb ⊢;clear * -bb;omega
  rw [ub,bb]
  rw [bb] at below
  let gate : Form := (4125488860739667905304560922892110397426,10911797245774314818682384606163239960576)
  have left := (link hp bound gate 112 49 (by decide +kernel) n).trans
    ((buy hw bound gate (by decide) n below).trans
    ((link hp (upper gate) donor 18 10 (by decide +kernel) n).trans
    (terminal hp hw bound donor (by decide) n below)))
  have right := (link hp (upper bound) cofactor 51 0 (by decide +kernel) n).trans
    (terminal hp hw bound cofactor (by decide) n below)
  exact left.trans right.symm

/-- The original comparison holds on each of the three dyadic tails of the
signed odd-gap coordinate. -/
theorem paid {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {k v B c d : ℕ}
    (physical : v=935833603+1549681956*k) (parent : 2048*(2^40*v)=81*B+509)
    (cv : 512*c=3^31*v+35)
    (sector : (8*d=3*c+1 ∧ 2^99∣d) ∨ (16*d=9*c+2 ∧ 4∣d) ∨ (32*d=27*c+4 ∧ 2^47∣d))
    (below : TriplingAgreementBelowWith W P B) : P B↔P (9*B-1) := by
  rcases sector with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact tail0 hp hw physical parent cv a b below
  · exact TriplingLowerFirstShortJointDoubling.agreement_of_four hp hw physical parent cv a b below
  · exact tail2 hp hw physical parent cv a b below

/-- The signed-gap part of the original comparison reduces to three bounded
dyadic valuations. Its other obligation has height forty through fifty-three. -/
theorem reduced {P : ℕ→Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    {k v B c : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (cv : 512*c=3^31*v+35)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    (P B↔P (9*B-1)) ↔
      (∀ d : ℕ, ((8*d=3*c+1 ∧ ¬2^99∣d) ∨ (16*d=9*c+2 ∧ ¬4∣d) ∨
        (32*d=27*c+4 ∧ ¬2^47∣d)) → (P (32*d-5)↔P 1)) ∧
      (∀ q Y J u : ℕ, 81*c=32*q+4 → Odd q → 3*q+1=4*Y → Y=2^J*u → Odd u →
        40≤J → J<54 → (3^J*u)%4=3 → (P (27*Y-1)↔P 1)) := by
  have full:=TriplingLowerFirstShortFiftyFour.reduced hp physical parent cv below
  constructor
  · intro ans
    obtain ⟨first,last⟩:=full.mp ans
    refine ⟨?_,last⟩
    intro d a
    apply first d
    rcases a with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr a)
  · rintro ⟨first,last⟩
    apply full.mpr
    refine ⟨?_,last⟩
    intro d coord
    have upper (deep : (8*d=3*c+1 ∧ 2^99∣d) ∨ (16*d=9*c+2 ∧ 4∣d) ∨
        (32*d=27*c+4 ∧ 2^47∣d)) := (full.mp
      (paid hp shallowAdaptiveTriplingWeight_compatible physical parent cv deep below)).1 d coord
    rcases coord with a|a|a
    · by_cases dv : 2^99∣d
      · exact upper (Or.inl ⟨a,dv⟩)
      · exact first d (Or.inl ⟨a,dv⟩)
    · by_cases dv : 4∣d
      · exact upper (Or.inr (Or.inl ⟨a,dv⟩))
      · exact first d (Or.inr (Or.inl ⟨a,dv⟩))
    · by_cases dv : 2^47∣d
      · exact upper (Or.inr (Or.inr ⟨a,dv⟩))
      · exact first d (Or.inr (Or.inr ⟨a,dv⟩))

#print axioms reduced

#print axioms paid
end CollatzConjecture.TriplingLowerFirstShortOddTails
