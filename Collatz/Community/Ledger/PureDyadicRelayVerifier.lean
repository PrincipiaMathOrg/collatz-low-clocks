import Collatz.Community.Ledger.PureDyadicAdjacentRelay

namespace CollatzConjecture.PureDyadicRelayVerifier
open Function MixedLateSquare TriplingNineStackedThree
open private stride affineContact sourceShape from Collatz.Community.Ledger.PureDyadicAdjacentRelay
open private label from Collatz.Community.Ledger.HeightThreeCurrentWallet

set_option exponentiation.threshold 8000
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

abbrev low (s : ℕ) := PureSuccessorLower5120.lowerExit s
abbrev high (s : ℕ) := PureExitSandwich.U (grade s)

def Evidence (s t l u : ℕ) : Prop :=
    (shortcutStep^[l] (low s)=shortcutStep^[l] (low t) ∧
      shortcutSlope l (low s)*3^(808+66*s)=shortcutSlope l (low t)*3^(808+66*t)) ∧
    (shortcutStep^[u] (high s)=shortcutStep^[u] (high t) ∧
      shortcutSlope u (high s)*3^(517+42*s)=shortcutSlope u (high t)*3^(517+42*t))

theorem exitContacts {s t l u p : ℕ} (e : Evidence s t l u)
    (lo : l≤p+3) (hi : u≤p+3) (v : ℕ) :
    shortcutStep^[l] (low (s+2^p*v))=shortcutStep^[l] (low (t+2^p*v)) ∧
    shortcutStep^[u] (high (s+2^p*v))=shortcutStep^[u] (high (t+2^p*v)) := by
  obtain ⟨q,hq⟩ := stride l p (11*v) lo
  obtain ⟨r,hr⟩ := stride u p (7*v) hi
  have lowShape (k : ℕ) : low k=3^(808+66*k)-1 := by
    unfold low PureSuccessorLower5120.lowerExit MixedLateSquare.grade
    rw [show 11*(73+6*k)+5=808+66*k by ring]
  have highShape (k : ℕ) : high k=3^(517+42*k)-17 := by
    unfold high PureExitSandwich.U MixedLateSquare.grade
    rw [show 7*(73+6*k)+6=517+42*k by ring]
  have lowShift (k : ℕ) : low (k+2^p*v)=3^(808+66*k)*(1+2^l*q)-1 := by
    rw [lowShape,show 808+66*(k+2^p*v)=(808+66*k)+6*(2^p*(11*v)) by ring,
      pow_add,hq]
  have highShift (k : ℕ) : high (k+2^p*v)=3^(517+42*k)*(1+2^u*r)-17 := by
    rw [highShape,show 517+42*(k+2^p*v)=(517+42*k)+6*(2^p*(7*v)) by ring,
      pow_add,hr]
  have lowLarge (k : ℕ) : 1≤(3:ℕ)^(808+66*k) := Nat.succ_le_of_lt (by positivity)
  have highLarge (k : ℕ) : 17≤(3:ℕ)^(517+42*k) :=
    (show (17:ℕ)≤3^517 by decide +kernel).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨⟨lm,ls⟩,um,us⟩ := e
  rw [lowShape,lowShape] at lm ls
  rw [highShape,highShape] at um us
  rw [lowShift,lowShift,highShift,highShift]
  exact ⟨affineContact l _ _ 1 q (lowLarge s) (lowLarge t) lm ls,
    affineContact u _ _ 17 r (highLarge s) (highLarge t) um us⟩

private theorem exitShape (t : ℕ) :
    shortcutStep^[exponent t] (source t)=low t ∧
    shortcutStep^[exponent t] (9*source t-1)=high t :=
  MixedLateMargins.exit (grade t)

theorem parentContacts {s t l u p : ℕ} (e : Evidence s t l u)
    (lo : l≤p+3) (hi : u≤p+3) (v : ℕ) :
    let g := s+2^p*v
    let h := t+2^p*v
    shortcutStep^[l+exponent g] (source g)=shortcutStep^[l+exponent h] (source h) ∧
    shortcutStep^[u+exponent g] (9*source g-1)=shortcutStep^[u+exponent h] (9*source h-1) := by
  dsimp only
  simp only [iterate_add_apply, (exitShape _).1, (exitShape _).2]
  exact exitContacts e lo hi v

theorem rankGap {s t : ℕ} (smaller : s<t) :
    (2:ℕ)^(66*(t-s))*source s<source t := by
  have exp : 812+66*t=66*(t-s)+(812+66*s) := by omega
  have kt : 1≤66*(t-s) := by omega
  have k₂ : 2≤(2:ℕ)^(66*(t-s)) :=
    (show (2:ℕ)^1≤2^(66*(t-s)) from Nat.pow_le_pow_right (by decide) kt)
  have al : 12≤(2:ℕ)^(812+66*s) :=
    (show (12:ℕ)≤2^812 by decide +kernel).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [sourceShape,sourceShape,exp]
  have expand : (2:ℕ)^(66*(t-s)+(812+66*s))=2^(66*(t-s))*2^(812+66*s) := pow_add ..
  rw [expand,Nat.mul_sub]
  have leftLe := Nat.mul_le_mul_left ((2:ℕ)^(66*(t-s))) al
  have strict : 12<(2:ℕ)^(66*(t-s))*12 := by omega
  omega

private theorem transfer {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {a b l₁ l₂ u₁ u₂ : ℕ}
    (L : shortcutStep^[l₁] a=shortcutStep^[l₂] b)
    (U : shortcutStep^[u₁] (9*a-1)=shortcutStep^[u₂] (9*b-1))
    (paid : P a ↔ P (9*a-1)) : P b ↔ P (9*b-1) := by
  have dl := label inv l₁ a
  have du := label inv u₁ (9*a-1)
  have pl := label inv l₂ b
  have pu := label inv u₂ (9*b-1)
  rw [L] at dl
  rw [U] at du
  exact (pl.trans dl.symm).trans (paid.trans (du.trans pu.symm))

theorem purchases {s t l u p : ℕ} (smaller : s<t) (e : Evidence s t l u)
    (lo : l≤p+3) (hi : u≤p+3) (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let C := source (s+2^p*v)
    let B := source (t+2^p*v)
    (2:ℕ)^(66*(t-s))*C<B ∧
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let g := s+2^p*v
  let h := t+2^p*v
  have phase := PureCurrentIndices.shape g
  have positive : 0<source g := by omega
  have unit : source g%9=1 := by omega
  have gap := rankGap (s:=g) (t:=h) (by unfold g h; omega)
  rw [show h-g=t-s by unfold g h; omega] at gap
  have mono : source g≤(2:ℕ)^(66*(t-s))*source g := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (source g)
      (Nat.succ_le_of_lt (show 0<(2:ℕ)^(66*(t-s)) by positivity))
  have small := mono.trans_lt gap
  have ends := parentContacts e lo hi v
  have original (k : ℕ) : EvenCoverActualParent.W (source k)=81000*source k := by
    rw [PureCurrentIndices.shape k]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre k)
  have successor (k : ℕ) : ThreeHeightSixRank.W (source k)=4617*source k := by
    rw [PureCurrentIndices.shape k]
    exact SuccessorExactEvenGate.callerPrice (PureCurrentIndices.centre k)
  refine ⟨gap,?_,?_⟩
  · intro below
    apply transfer inv ends.1 ends.2
    apply below _ positive unit
    change EvenCoverActualParent.W (source g)<EvenCoverActualParent.W (source h)
    rw [original,original]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  · intro below
    apply transfer inv ends.1 ends.2
    apply below _ positive unit
    change ThreeHeightSixRank.W (source g)<ThreeHeightSixRank.W (source h)
    rw [successor,successor]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)

#print axioms exitContacts
#print axioms parentContacts
#print axioms rankGap
#print axioms purchases
end CollatzConjecture.PureDyadicRelayVerifier
