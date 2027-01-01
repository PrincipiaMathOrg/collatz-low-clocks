import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314CompSixCuts

namespace CollatzConjecture.Row314StratifiedBottom
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314StratifiedPrice
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private guard_two from Collatz.Community.Ledger.Row314CompSixCuts
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048

def Row314 (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    h%16 ≠ 3 → h%8 ≠ 5 → h%16 ≠ 1 → h%32 ≠ 9 → h%32768 ≠ 20871 → TriplingAgreementBelowWith (weight A X G L) P (82+288*h) → Q P (82+288*h)

def Remaining (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight A X G L) P (244+576*t) → Q P (244+576*t)) ∧ Row314 A X G L P

def SettledSix (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, h%16=3 → Live (parent h) → TriplingAgreementBelowWith (weight A X G L) P (parent h) → Q P (parent h)

theorem residue_agreement_iff_remaining {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2^30<L) (six : SettledSix A X G L P) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining A X G L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun h _ _ _ _ _ _ _ => all _ (by omega) (by omega)⟩
  rintro ⟨three,other⟩
  have lp : 0<L := by omega
  have cap (c : ℕ) : ThreeRow314Price.coefficient L (price A X G) ceiling c ≤ ceiling*L^4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (bounded A X G c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos (by decide) (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · by_cases a : k%2=0
    · have e : 244+288*k = 244+576*(k/2) := by omega
      rw [e] at below ⊢
      exact three _ below
    have old := ThreeRow314Price.below_preserved (by decide : 0<ceiling) (bounded A X G)
      (by rintro ⟨_,bad⟩; omega : ¬(Live (244+288*k) ∧ (244+288*k)%288=82)) below
    by_cases d : k%4=3
    · have e : 244+288*k = 1108+1152*(k/4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv big _ old
    by_cases f : k%8=5
    · have e : 244+288*k = 1684+2304*(k/8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv big _ old
    by_cases s : k%16=9
    · have e : 244+288*k = 2836+4608*(k/16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv big _ old
    have e : 244+288*k = 532+9216*(k/32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv big _ old
  · rcases liveB.2 with r|r <;> omega
  · by_cases eq : h % 32768 = 20871
    · exact special_paid inv eq below
    by_cases five : h%32 = 9
    · exact ownFive_paid inv five below
    by_cases four : h%16=1
    · exact ownFour_paid inv four below
    by_cases third : h%8=5
    · exact ownThree_paid inv third below
    by_cases sixth : h%16=3
    · have live : Live (82+288*h) := ⟨Or.inr (Or.inr ⟨h,rfl,need⟩),Or.inr (by omega)⟩
      exact six h sixth live below
    exact other h need sixth third four five eq below

theorem collatz_iff_remaining {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ} (big : 2^30<L) (six : SettledSix A X G L ReachesOne) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining A X G L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant big six).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant big six).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ} (big : 2^30<L) (six : SettledSix A X G L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining A X G L ReachesOne :=
  ⟨fun h => (collatz_iff_remaining big six).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_remaining big six).mpr h)⟩


theorem collatz_iff_row {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ} (big : 2^77<L) (six : SettledSix A X G L ReachesOne) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Row314 A X G L ReachesOne := by
  rw [collatz_iff_remaining (G:=G) (L:=L) (by omega) six]
  refine ⟨And.right,fun row => ⟨?_,row⟩⟩
  intro t below
  exact Row314OwnFourFive.height_three invariant big t (ThreeRow314Price.below_preserved (by decide : 0<ceiling) (bounded A X G)
    (by rintro ⟨_,bad⟩; omega : ¬(Live (244+576*t) ∧ (244+576*t)%288=82)) below)

theorem open_steps_iff_row {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ} (big : 2^77<L) (six : SettledSix A X G L ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314 A X G L ReachesOne :=
  ⟨fun h => (collatz_iff_row big six).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_row big six).mpr h)⟩



private theorem source226 {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (t : ℕ) (required : Row314FootRank.Foot (parent (226+512*t))) : Paid (weight A X G L) (226+512*t) := by
  let a : TriplingLowerAffineForm := ⟨65170,147456⟩
  let c : TriplingLowerAffineForm := ⟨36658,82944⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=127+288*t) (i:=10) (k:=6) (n:=14) (l:=10) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · have keep : Keep A X (parent (127+288*t)) := Or.inr (Or.inl ⟨t,rfl,required⟩)
    have helper : price A X G (parent (127+288*t))=1 :=
      at_floor G (by unfold parent Row314JointPrice.parent; omega)
        (by unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega)
        keep (.inr (.inl ⟨t,rfl,required⟩))
    exact helper.symm ▸ positive A X G _
  · exact positive A X G _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega

private theorem source4775 {A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (t : ℕ) (required : Keep A X (parent (4775+8192*t))) : Paid (weight A X G L) (4775+8192*t) := by
  let a : TriplingLowerAffineForm := ⟨1375282,2359296⟩
  let c : TriplingLowerAffineForm := ⟨290098,497664⟩
  apply Row314CompSixCuts.path (a:=a) (c:=c) (j:=1007+1728*t) (i:=14) (k:=7) (n:=18) (l:=11) t
  · dsimp [a,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · dsimp [c,TriplingLowerAffineForm.value,Row314CommonRank.parent,Row314SeedContraction.parent]; omega
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · classical
    have base : Row314JointPrice.Base (Row314StratifiedPrice.Extra A X) (parent (4775+8192*t)) := by
      rcases required with b|⟨j,e,_⟩|⟨j,e,_⟩
      · exact b
      all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
    have keep : Keep A X (parent (1007+1728*t)) := .inr (.inr ⟨t,rfl,base⟩)
    have hd : parent (1007+1728*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have hs : parent (4775+8192*t)%2304=2098 := by unfold parent Row314JointPrice.parent; omega
    have gd : ¬Row314OwnThreeFourFive.Raised (parent (1007+1728*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    have gs : ¬Row314OwnThreeFourFive.Raised (parent (4775+8192*t)) := by
      unfold Row314OwnThreeFourFive.Raised parent Row314JointPrice.parent; omega
    by_cases low : Floor A (parent (4775+8192*t))
    · have srcA : A (parent (4775+8192*t)) := by
        rcases low with v|⟨u,e,_⟩|⟨u,e,_⟩
        · exact v
        all_goals change 82+288*(4775+8192*t)=82+288*(_) at e; omega
      have hp := at_floor G hd gd keep (.inr (.inr ⟨t,rfl,srcA⟩))
      exact hp.symm ▸ positive A X G _
    by_cases mid : Middle (parent (4775+8192*t))
    · have foot : Row314FootRank.Foot (parent (4775+8192*t)) := by
        rcases mid with f|⟨u,e,_⟩
        · exact f
        change 82+288*(4775+8192*t)=82+288*(_) at e
        omega
      have hp := at_middle G hd gd keep (.inr ⟨t,rfl,foot⟩)
      have sp : price A X G (parent (4775+8192*t))=middleCharge := by simp [price,hs,gs,required,low,mid]
      exact sp.symm ▸ hp
    have sp : price A X G (parent (4775+8192*t))=gradeCharge := by simp [price,hs,gs,required,low,mid]
    exact sp.symm ▸ at_kept G hd gd keep
  · exact positive A X G _
  · exact donorLive _ (by omega) (by omega) (by omega)
  · exact donorLive _ (by omega) (by omega) (by omega)
  · omega


def Sparse (A X : ℕ → Prop) (G : ℕ → ℕ) (Extra : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h%2=0 ∧ Row314FootRank.Foot (parent h)) ∨ (h%8=7 ∧ Keep A X (parent h))) →
    h%32768≠20871 → ¬Row314CompSixCuts.Six h → ¬Paid (weight A X G L) h → ¬Extra h →
    TriplingAgreementBelowWith (weight A X G L) P (parent h) → Q P (parent h)

theorem reduce {A X : ℕ → Prop} {G : ℕ → ℕ} {Extra : ℕ → Prop} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (one : ∀ h, h%2=0 → ¬Row314FootRank.Foot (parent h) → Live (parent h) →
      TriplingAgreementBelowWith (weight A X G L) P (parent h) → Q P (parent h))
    (five : ∀ h, h%8=7 → h%32768≠20871 → ¬Keep A X (parent h) → Live (parent h) →
      TriplingAgreementBelowWith (weight A X G L) P (parent h) → Q P (parent h))
    (extra : ∀ h, Extra h → Live (parent h) →
      TriplingAgreementBelowWith (weight A X G L) P (parent h) → Q P (parent h)) :
    Row314 A X G L P ↔ Sparse A X G Extra L P := by
  constructor
  · intro all h family special _ _ _ below
    have weak : h%2=0 ∨ h%8=7 := family.imp And.left And.left
    exact all h (guard_two weak) (by omega) (by omega) (by omega) (by omega) special below
  intro rest h gd sixth third fourth fifth special below
  have fam : h%2=0 ∨ h%8=7 := by
    have own : ¬ (64∣46+162*h) := fun hit => gd (Or.inl hit)
    have comp : ¬ (128∣56+216*h) := fun hit => gd (Or.inr (Or.inl hit))
    by_contra! no
    by_cases p : h%16=11
    · exact comp (by omega)
    by_cases q : h%32=25
    · exact own (by omega)
    omega
  have act : Live (parent h) := ⟨Or.inr (Or.inr ⟨h,rfl,gd⟩),Or.inr (by unfold parent Row314JointPrice.parent; omega)⟩
  by_cases fund : Paid (weight A X G L) h
  · exact Row314CommonRank.pay inv fund below
  by_cases passed : Extra h
  · exact extra h passed act below
  by_cases tight : (h%2=0 ∧ Row314FootRank.Foot (parent h)) ∨ (h%8=7 ∧ Keep A X (parent h))
  · by_cases named : Row314CompSixCuts.Six h
    · obtain ⟨t,tag⟩ := named
      rcases tag with e|e|e|e|e|e <;> subst h
      · rcases tight with a|b
        · exact (fund (source226 t a.2)).elim
        · omega
      · omega
      · rcases tight with a|b
        · omega
        · exact (fund (source4775 t b.2)).elim
      · omega
      · omega
      · omega
    exact rest h tight special named fund passed below
  rcases fam with a|b
  · exact one h a (fun foot => tight (Or.inl ⟨a,foot⟩)) act below
  · exact five h b special (fun keep => tight (Or.inr ⟨b,keep⟩)) act below

#print axioms reduce
end CollatzConjecture.Row314StratifiedBottom
