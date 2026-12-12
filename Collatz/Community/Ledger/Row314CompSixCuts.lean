import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Row314CompSixRank

namespace CollatzConjecture.Row314CompSixCuts
open Row314CommonRank (parent Paid)
open ThreeRow224Price (Live)
open private donorLive affineMeet from Collatz.Community.Ledger.Row314SmallerTransfers
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

theorem path {L m : ℕ} {fee : ℕ → ℕ} {h j : ℕ} {a c : TriplingLowerAffineForm}
    {i k n l : ℕ} (t : ℕ) (source : a.value t=parent h) (helper : c.value t=parent j)
    (ap : 0<a.seed) (cp : 0<c.seed) (lo : a.Joins c i k) (hi : a.upper.Joins c.upper n l)
    (price_le : fee (parent j)≤fee (parent h)) (cost : 0<fee (parent h))
    (sl : Live (parent h)) (hl : Live (parent j)) (lt : j<h) :
    Paid (ThreeRow314Price.weight L fee m) h := by
  have high := affineMeet hi t
  rw [upper_value ap t,upper_value cp t,source,helper] at high
  have low := affineMeet lo t
  rw [source,helper] at low
  have order : ThreeRow314Price.weight L fee m (parent j) <
      ThreeRow314Price.weight L fee m (parent h) := by
    rw [ThreeRow314Price.at_open314 hl (by unfold parent; omega),
      ThreeRow314Price.at_open314 sl (by unfold parent; omega)]
    exact (Nat.mul_le_mul_right (parent j) price_le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by unfold parent; omega) cost)
  exact Or.inr (Or.inr (Or.inl ⟨parent j,by unfold parent; omega,by unfold parent; omega,
    order,low,high⟩))

def Six (h : ℕ) : Prop :=
  ∃ t, h=226+512*t ∨ h=307+2048*t ∨ h=4775+8192*t ∨ h=6661+9216*t ∨ h=3921+20736*t ∨ h=937+73728*t

theorem disjoint {h : ℕ} (s : Six h) : h%32768≠20871 := by
  obtain ⟨t,tr⟩ := s
  rcases tr with e|e|e|e|e|e <;> omega

private theorem price_pos (b : ℕ) : 0<Row314CompSixRank.price b := by
  unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
  split_ifs <;> decide

private theorem source226 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (226+512*t) := by
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  apply path (a:=a) (c:=c) (j:=127+288*t) (i:=10) (k:=6) (n:=14) (l:=10) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (127+288*t))=1 := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_neg (by unfold parent; omega)]
    exact helper.symm ▸ price_pos _
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source307 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (307+2048*t) := by
  let a : TriplingLowerAffineForm := ⟨88498,589824⟩
  let c : TriplingLowerAffineForm := ⟨74674,497664⟩
  apply path (a:=a) (c:=c) (j:=259+1728*t) (i:=16) (k:=11) (n:=14) (l:=9) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (259+1728*t))=Row314CompSixRank.scale := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_pos (by unfold parent; omega)]
    have caller : Row314CompSixRank.price (parent (307+2048*t))=Row314CompSixRank.scale := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_pos (by unfold parent; omega)]
    exact le_of_eq (helper.trans caller.symm)
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source4775 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (4775+8192*t) := by
  let a : TriplingLowerAffineForm := ⟨1375282,2359296⟩
  let c : TriplingLowerAffineForm := ⟨290098,497664⟩
  apply path (a:=a) (c:=c) (j:=1007+1728*t) (i:=14) (k:=7) (n:=18) (l:=11) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (1007+1728*t))=1 := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_neg (by unfold parent; omega)]
    exact helper.symm ▸ price_pos _
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source6661 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (6661+9216*t) := by
  let a : TriplingLowerAffineForm := ⟨1918450,2654208⟩
  let c : TriplingLowerAffineForm := ⟨426322,589824⟩
  apply path (a:=a) (c:=c) (j:=1480+2048*t) (i:=15) (k:=16) (n:=14) (l:=15) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (1480+2048*t))=1 := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_neg (by unfold parent; omega)]
    exact helper.symm ▸ price_pos _
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source3921 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (3921+20736*t) := by
  let a : TriplingLowerAffineForm := ⟨1129330,5971968⟩
  let c : TriplingLowerAffineForm := ⟨892306,4718592⟩
  apply path (a:=a) (c:=c) (j:=3098+16384*t) (i:=13) (k:=19) (n:=11) (l:=17) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (3098+16384*t))=1 := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_neg (by unfold parent; omega)]
    exact helper.symm ▸ price_pos _
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source937 {L : ℕ}
    (t : ℕ) : Paid (Row314CompSixRank.weight L) (937+73728*t) := by
  let a : TriplingLowerAffineForm := ⟨269938,21233664⟩
  let c : TriplingLowerAffineForm := ⟨59986,4718592⟩
  apply path (a:=a) (c:=c) (j:=208+16384*t) (i:=18) (k:=19) (n:=15) (l:=16) t
  · dsimp [a,TriplingLowerAffineForm.value,parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have helper : Row314CompSixRank.price (parent (208+16384*t))=1 := by
      rw [Row314CompSixRank.price,if_neg (by unfold Row314OwnThreeFourFive.Raised parent; omega),if_neg (by unfold parent; omega)]
    exact helper.symm ▸ price_pos _
  · exact price_pos _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

theorem six_paid {L h : ℕ} (cover : Six h) : Paid (Row314CompSixRank.weight L) h := by
  obtain ⟨t,eq⟩ := cover
  rcases eq with eq|eq|eq|eq|eq|eq <;> subst h
  · exact source226 t
  · exact source307 t
  · exact source4775 t
  · exact source6661 t
  · exact source3921 t
  · exact source937 t

open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- Both side rows are paid. Only live parents of row 314 outside the three
whole-height certificates, companion six, the special branch and the funded paths remain. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → h%16≠3 → h%8≠5 → h%16≠1 → h%32≠9 → h%32768≠20871 →
    ¬Paid (Row314CompSixRank.weight L) h →
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P (parent h) → Q P (parent h)

theorem row_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} :
    Row314CompSixRank.Row314 L P ↔ Remaining L P := by
  constructor
  · intro all h gd sixth third fourth fifth special _ below
    exact all h gd sixth third fourth fifth special below
  intro cases h gd sixth third fourth fifth special below
  by_cases hit : Paid (Row314CompSixRank.weight L) h
  · exact Row314CommonRank.pay inv hit below
  · exact cases h gd sixth third fourth fifth special hit below

theorem collatz_iff {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining L ReachesOne :=
  (Row314CompSixRank.collatz_iff_row big).trans (row_iff invariant)

theorem open_steps_iff {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314CompSixRank.open_steps_iff_row big).trans (row_iff invariant)


/-- These two index classes are own height one and own height two with companion height five. -/
def TwoClasses (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, (h%2=0 ∨ h%8=7) → h%32768≠20871 → ¬Paid (Row314CompSixRank.weight L) h →
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P (parent h) → Q P (parent h)

private theorem guard_two {h : ℕ} (family : h%2=0 ∨ h%8=7) : Row314CommonRank.Guard h := by
  rintro (own|comp|⟨g,w,e,_⟩)
  · norm_num at own
    omega
  · norm_num at comp
    omega
  · have dvd : (4194304:ℕ) ∣ 4^(g+11)*w := by
      apply dvd_mul_of_dvd_left _ w
      change (4:ℕ)^11 ∣ 4^(g+11)
      exact Nat.pow_dvd_pow 4 (by omega)
    obtain ⟨z,hz⟩ := dvd
    rw [hz] at e
    unfold Row314SeedContraction.parent at e
    omega

theorem remaining_iff_two {L : ℕ} {P : ℕ → Prop} : Remaining L P ↔ TwoClasses L P := by
  constructor
  · intro rest h family special fund below
    exact rest h (guard_two family) (by omega) (by omega) (by omega) (by omega) special fund below
  intro rest h gd sixth third fourth fifth special fund below
  have own : ¬ (64∣46+162*h) := fun hit => gd (Or.inl hit)
  have comp : ¬ (128∣56+216*h) := fun hit => gd (Or.inr (Or.inl hit))
  apply rest h _ special fund below
  by_contra! no
  by_cases p : h%16=11
  · exact comp (by omega)
  by_cases q : h%32=25
  · exact own (by omega)
  omega

theorem collatz_iff_two {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ TwoClasses L ReachesOne :=
  (collatz_iff big).trans remaining_iff_two

theorem open_steps_iff_two {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ TwoClasses L ReachesOne :=
  (open_steps_iff big).trans remaining_iff_two

#print axioms collatz_iff_two
#print axioms open_steps_iff_two

#print axioms six_paid
#print axioms open_steps_iff
end CollatzConjecture.Row314CompSixCuts
