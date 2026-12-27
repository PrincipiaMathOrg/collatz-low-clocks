import Collatz.Community.Ledger.Zero81RankPurchases
namespace CollatzConjecture.Zero81LiveClasses
open Zero81HeightThreeCells Zero81RankPurchases
open TriplingNineStackedThree
def sample : Cell := ⟨61349605894,94143178827,25794389054107,39582418599936,36,0,39,3,true,1891652940,10460353203⟩
theorem valid : good sample=true := by decide +kernel

theorem safe_of_residue (x : ℕ) (h : x%9216≠1819) : Safe x := by
  constructor
  · intro old
    have e:=Nat.mod_mod_of_dvd x (by decide : 9216∣82944)
    rw [old] at e
    exact h e.symm
  · intro old
    have checked : ∀ a∈([1819,11035,57115,66331,93979,158491,167707,176923,241435] : List ℕ), a%9216=1819 := by decide +kernel
    have e:=checked _ old
    rw [Nat.mod_mod_of_dvd x (by decide : 9216∣248832)] at e
    exact h e

theorem safe (n : ℕ) : Safe (C sample n) := by
  apply safe_of_residue
  change (25794389054107+39582418599936*n)%9216≠1819
  omega

theorem full (n : ℕ) : Removed (244+576*(61349605894+94143178827*n)) :=
  ⟨sample,n,valid,(physical sample n).symm,safe n⟩

theorem old_guard (n : ℕ) : ¬2^8∣56+72*(2*(61349605894+94143178827*n)) := (height _).2

theorem both {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (n : ℕ) :
    let b:=244+576*(61349605894+94143178827*n)
    (TriplingAgreementBelowWith EvenCoverActualParent.W P b → (P b↔P (9*b-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b↔P (9*b-1))) := by
  have e : B sample n=244+576*(61349605894+94143178827*n) := physical sample n
  dsimp only
  rw [←e]
  exact ⟨original valid inv n,successor valid inv n (safe n)⟩

theorem named (u : ℕ) :
    ∃ n,2^(770+54*(1891652940+10460353203*u))=B sample n+12 ∧ Removed (B sample n) := by
  obtain ⟨n,e⟩:=power valid u
  exact ⟨n,e,sample,n,valid,rfl,safe n⟩

theorem complementary (u : ℕ) : let s:=1891652940+10460353203*u
    s%81=0 ∧ s%129140163≠2289060 ∧ s%43046721≠18090783 := by dsimp;omega
#print axioms full
#print axioms both
#print axioms named
#print axioms complementary
end CollatzConjecture.Zero81LiveClasses
