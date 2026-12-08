import Mathlib
import Collatz.Ledger.TriplingIntervalRoute
import Collatz.Ledger.TriplingUpperHalvingReturn

namespace CollatzConjecture.TriplingClockThirteenPoleTariff
open TriplingAffineRoute
open private walk walk_label avoids avoids_sound from Collatz.Ledger.TriplingIntervalRoute

abbrev modulus : ℕ := 156728328192
abbrev residue : ℕ := 88647547411
abbrev B (k : ℕ) := residue+modulus*k
abbrev helper : Form := (110684454868,195689447424)
private abbrev target : Form := (1558257670,2754990144)
private def word : List ℕ := "DDDIIDIDIDDIIRHHOHHHHOOOOOOOHOHHOHHH".toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

/-- Residues on which the original compatibility test, the R6 price layers, the
clock-two charge or the proposed extra pole charge could raise this purchase. -/
def marks : List (ℕ × ℕ) :=
  [(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),
   (2^40,2^40-17),(2^40,2^40-8),(2^40,2^40-1),(2^40,0),
   (256,0),(512,128),(512,192),(512,384),
   (705841640443892003065823232,444678841622456290934438419),
   (73728,59923),(36864,4627),(9795520512,5385623059),
   (20266198323167232,5912132844161260),(9216,19),(2359296,226540),
   (4608,2323),(9216,550),(9216,3268),(72,55),(modulus,residue)]

theorem helperAvoids {m r : ℕ} (marked : (m,r) ∈ marks) (k : ℕ) : value helper k % m ≠ r := by
  have all : ∀ p ∈ marks, avoids helper p.1 p.2=true := by decide +kernel
  exact avoids_sound (all _ marked) k

theorem baselinePrice {base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base) (k : ℕ) :
    base (value helper k)=value helper k := by
  have light : TriplingAffineRoute.light helper=true := by decide +kernel
  exact Nat.le_antisymm (TriplingAffineRoute.light_sound hb light k)
    ((extendedTriplingWeight_ge _).trans (hb.1 _))

theorem minimumWallet (k : ℕ) : value helper k+1 ≤ 5*(B k)/4 := by
  change 110684454868+195689447424*k+1 ≤ 5*(88647547411+156728328192*k)/4
  omega

/-- A single paid reverse tripling comparison suffices on the full clock-two
amendment residual from n-981c647132. Both 38-interval uses cost less than
this helper. All comparisons use the original outer parent's strict Below. -/
theorem agreement {P : ℕ→Prop} {V : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith V P (B k))
    (interval : ∀ n, 0 < n → 38*n < V (B k) → (P n ↔ P 1))
    (price : V (value helper k) ≤ value helper k) (room : value helper k < V (B k)) :
    P (B k) ↔ P (9*(B k)-1) := by
  have walkOk : walk (fun c => decide (c=helper)) (residue,modulus) word=some target := by decide +kernel
  have walkProof := walk_label hp (k:=k) (fun c pos adm pass => by
    have same : c=helper := of_decide_eq_true pass
    subst c
    exact below _ pos adm (price.trans_lt room)) word (residue,modulus) target walkOk
  have lowCost : 38*value target k ≤ value helper k := by dsimp only [value,target,helper];omega
  have low := interval (value target k) (by dsimp only [value,target];omega) (lowCost.trans_lt room)
  let v := 292173313+516560652*k
  have upperCost : 38*v ≤ value helper k := by dsimp only [value,helper,v];omega
  have upper : P (9*(B k)-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (u:=B k) (v:=v)
      (by dsimp only [B,residue,modulus];omega) (by decide : 2 ≤ 13) (by decide : 3=0+2 ∨ 3=0+3)
      (by dsimp [B,residue,modulus,v];norm_num;omega))
  exact (walkProof.trans low).trans
    (upper.trans (interval v (by dsimp only [v];omega) (upperCost.trans_lt room))).symm

/-- Apply any chosen tariff exactly on the one specified residue class. -/
def reprice (old charge : ℕ→ℕ) (n : ℕ) : ℕ :=
  if n%modulus=residue then max (old n) (charge n) else old n

theorem atTariff {P : ℕ→Prop} {old charge : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (k : ℕ)
    (free : old (value helper k) ≤ value helper k) (budget : 5*(B k)/4 ≤ charge (B k))
    (below : TriplingAgreementBelowWith (reprice old charge) P (B k))
    (interval : ∀ n, 0 < n → 38*n < reprice old charge (B k) → (P n ↔ P 1)) :
    P (B k) ↔ P (9*(B k)-1) := by
  apply agreement hp k below interval
  · have off := helperAvoids (m:=modulus) (r:=residue) (by decide) k
    rwa [reprice,ite_eq_right off]
  · have hit : (B k)%modulus=residue := by dsimp [B,residue,modulus];omega
    rw [reprice,ite_eq_left hit]
    exact (minimumWallet k).trans (budget.trans (le_max_right ..))

#print axioms helperAvoids
#print axioms baselinePrice
#print axioms minimumWallet
#print axioms agreement
#print axioms atTariff
end CollatzConjecture.TriplingClockThirteenPoleTariff
