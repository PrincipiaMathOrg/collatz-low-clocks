import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

/-! Middle depths 15–19 of the d+2 phase at upper clock 17. -/
namespace CollatzConjecture.TriplingClockSeventeenMiddlePhaseTwo
open Function TriplingAffineRoute TriplingDescentWords
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private def routeWord (s : String) : Tree := .leaf (s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6)

private def middleCheck (a s _ : ℕ) (w : List ℕ) := TriplingOriginalBudgetIntervalRoute.checkBudgetRoute a s 32 38 w

private theorem middleCofactor {d u v A : ℕ}
    (hv : Odd v) (physical : 3^(d+2)*u=1+2^17*v) (adm : (2^d*u)%9=1)
    (binary : (3^(d+2)*A)%262144=131073) (ternary : (2^d*A)%9=1)
    (inv2 : Nat.Coprime 262144 (3^(d+2))) (inv3 : Nat.Coprime 9 (2^d))
    (small : A<2359296) : u=A+2359296*(u/2359296) := by
  have m : (3^(d+2))*u ≡ (3^(d+2))*A [MOD 262144] := by
    change (3^(d+2)*u)%262144=(3^(d+2)*A)%262144
    rw [physical,binary]
    obtain ⟨t,ht⟩ := hv
    omega
  have b : u ≡ A [MOD 262144] := Nat.ModEq.cancel_left_of_coprime inv2 m
  have m' : 2^d*u ≡ 2^d*A [MOD 9] := adm.trans ternary.symm
  have t : u ≡ A [MOD 9] := Nat.ModEq.cancel_left_of_coprime inv3 m'
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 262144 9)).mp ⟨b,t⟩
  change u%2359296=A%2359296 at both
  rw [Nat.mod_eq_of_lt small] at both
  omega

private theorem middleDonorPaid {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B n a s j : ℕ} (tree : Tree) (pass : accepts middleCheck 0 tree a s=true)
    (row : n=a+s*j) (cost : 32*n≤B) (below : TriplingAgreementBelowWith W P B) : P n ↔ P 1 := by
  obtain ⟨a',s',k,w,repr,check⟩ := covers_tree tree a s j pass
  change TriplingOriginalBudgetIntervalRoute.checkBudgetRoute a' s' 32 38 w=true at check
  have budget := cost.trans ((extendedTriplingWeight_ge _).trans (hw.1 _))
  rw [row,repr] at budget ⊢
  obtain ⟨y,pos,fee,lab⟩ := TriplingOriginalBudgetIntervalRoute.interval_route_sound_of_budget hp hw check k budget below
  exact lab.trans (TriplingInitialInterval38.initial_interval hp hw below pos (fee.trans_le budget))

private theorem middlePhysical {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {h d u v : ℕ}
    (depth : d=h+5) (room : 38<2^d) (hv : Odd v)
    (physical : 3^(d+2)*u=1+2^17*v) (donor : P (2^h*u-1) ↔ P 1)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! hu; rw [show u=0 by omega,mul_zero] at physical; omega
  have lower := TriplingInitialInterval38.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right room hu).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have hs : 3^(h+7)*u=1+2^17*v := by rwa [show h+7=d+2 by omega]
  have upper := (TriplingOriginalBudgetIntervalRoute.donor_label hp hu hv hs).symm.trans donor
  have lab (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact (ih x).trans (hp _)
  have left := lab d (2^d*u)
  rw [shortcutFork_halvings] at left
  exact left.trans (lower.trans (upper.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2≤17) (Or.inl rfl) physical).symm))

private def middleDepth15Tree : Tree := (routeWord "OOOOOOOOOOHOHOHHOHOHOOOHHOHHIDDDDDIIDIDIDIIRHH")

private theorem middleDepth15Verified : accepts middleCheck 0 middleDepth15Tree 2185997311 2415919104=true := by
  decide +kernel

/-- Complete physical depth 15, phase 17, upper clock 17 at the original parent rank. -/
theorem triplingClock17Depth15Phase17PhysicalAgreement {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (adm : (2^15*u)%9=1) (hv : Odd v) (physical : 3^17*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^15*u)) :
    P (2^15*u) ↔ P (9*(2^15*u)-1) := by
  have coords := middleCofactor (d:=15) (A:=2134763) hv physical adm
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have paid := middleDonorPaid hp hw (B:=2^15*u) (n:=2^10*u-1) (j:=u/2359296) middleDepth15Tree middleDepth15Verified
    (show 2^10*u-1=2185997311+2415919104*(u/2359296) by clear * - coords; omega)
    (show 32*(2^10*u-1)≤2^15*u by clear * - u; omega) below
  exact middlePhysical hp hw (h:=10) (d:=15) rfl (by decide) hv physical paid below

#print axioms triplingClock17Depth15Phase17PhysicalAgreement

private def middleDepth16Tree : Tree := (routeWord "OOOOOOOOOOOHOHOHHOHOHOOOHHOHHIDDDDDIIDIDIDIIRHHOOHH")

private theorem middleDepth16Verified : accepts middleCheck 0 middleDepth16Tree 2173159423 4831838208=true := by
  decide +kernel

/-- Complete physical depth 16, phase 18, upper clock 17 at the original parent rank. -/
theorem triplingClock17Depth16Phase18PhysicalAgreement {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (adm : (2^16*u)%9=1) (hv : Odd v) (physical : 3^18*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^16*u)) :
    P (2^16*u) ↔ P (9*(2^16*u)-1) := by
  have coords := middleCofactor (d:=16) (A:=1061113) hv physical adm
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have paid := middleDonorPaid hp hw (B:=2^16*u) (n:=2^11*u-1) (j:=u/2359296) middleDepth16Tree middleDepth16Verified
    (show 2^11*u-1=2173159423+4831838208*(u/2359296) by clear * - coords; omega)
    (show 32*(2^11*u-1)≤2^16*u by clear * - u; omega) below
  exact middlePhysical hp hw (h:=11) (d:=16) rfl (by decide) hv physical paid below

#print axioms triplingClock17Depth16Phase18PhysicalAgreement

private def middleDepth17Tree : Tree := (routeWord "OOOOOOOOOOOOHOHOHHOHOHOOOHHOHHIDDDDDIIDIDIDIIRHHOOHH")

private theorem middleDepth17Verified : accepts middleCheck 0 middleDepth17Tree 8607051775 9663676416=true := by
  decide +kernel

/-- Complete physical depth 17, phase 19, upper clock 17 at the original parent rank. -/
theorem triplingClock17Depth17Phase19PhysicalAgreement {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (adm : (2^17*u)%9=1) (hv : Odd v) (physical : 3^19*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^17*u)) :
    P (2^17*u) ↔ P (9*(2^17*u)-1) := by
  have coords := middleCofactor (d:=17) (A:=2101331) hv physical adm
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have paid := middleDonorPaid hp hw (B:=2^17*u) (n:=2^12*u-1) (j:=u/2359296) middleDepth17Tree middleDepth17Verified
    (show 2^12*u-1=8607051775+9663676416*(u/2359296) by clear * - coords; omega)
    (show 32*(2^12*u-1)≤2^17*u by clear * - u; omega) below
  exact middlePhysical hp hw (h:=12) (d:=17) rfl (by decide) hv physical paid below

#print axioms triplingClock17Depth17Phase19PhysicalAgreement

private def middleDepth18Tree : Tree := (.three (routeWord "GHOOHOOHOOHOOHHHOHH") (.three (.three (routeWord "DIDIDGOHOHHORH") (routeWord "GHOOHOOHOOHOOHHHOHH") (routeWord "GHOOHOOHOOHOOHHHOHH")) (routeWord "GHOOHOOHOOHOOHHHOHH") (routeWord "DIDIII")) (.three (.three (routeWord "GHOOHOOHOOHOOHHHOHH") (routeWord "ODDDDDDIDROOHHOOHOOHOOHOOHOOHOHHOROOHH") (routeWord "GHOOHOOHOOHOOHHHOHH")) (routeWord "GHOOHOOHOOHOOHHHOHH") (routeWord "GHOOHOOHOOHOOHHHOHH")))

private theorem middleDepth18Verified : accepts middleCheck 0 middleDepth18Tree 6453862399 19327352832=true := by
  decide +kernel

/-- Complete physical depth 18, phase 20, upper clock 17 at the original parent rank. -/
theorem triplingClock17Depth18Phase20PhysicalAgreement {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (adm : (2^18*u)%9=1) (hv : Odd v) (physical : 3^20*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^18*u)) :
    P (2^18*u) ↔ P (9*(2^18*u)-1) := by
  have coords := middleCofactor (d:=18) (A:=787825) hv physical adm
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have paid := middleDonorPaid hp hw (B:=2^18*u) (n:=2^13*u-1) (j:=u/2359296) middleDepth18Tree middleDepth18Verified
    (show 2^13*u-1=6453862399+19327352832*(u/2359296) by clear * - coords; omega)
    (show 32*(2^13*u-1)≤2^18*u by clear * - u; omega) below
  exact middlePhysical hp hw (h:=13) (d:=18) rfl (by decide) hv physical paid below

#print axioms triplingClock17Depth18Phase20PhysicalAgreement

private def middleDepth19Tree : Tree := (.three (.three (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (.three (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (routeWord "ODDDDDDIDROOHHOOHOOHOOHOOHOOHOOOHOHOHHOHOOHOHHOR"))) (.three (.three (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI") (routeWord "DIDIDGOHOHHORH")) (routeWord "DIDIII") (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI")) (routeWord "GHOOHOOHOOHOOHOHOHOOOHHHHI"))

private theorem middleDepth19Verified : accepts middleCheck 0 middleDepth19Tree 37230657535 38654705664=true := by
  decide +kernel

/-- Complete physical depth 19, phase 21, upper clock 17 at the original parent rank. -/
theorem triplingClock17Depth19Phase21PhysicalAgreement {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (adm : (2^19*u)%9=1) (hv : Odd v) (physical : 3^21*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P (2^19*u)) :
    P (2^19*u) ↔ P (9*(2^19*u)-1) := by
  have coords := middleCofactor (d:=19) (A:=2272379) hv physical adm
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have paid := middleDonorPaid hp hw (B:=2^19*u) (n:=2^14*u-1) (j:=u/2359296) middleDepth19Tree middleDepth19Verified
    (show 2^14*u-1=37230657535+38654705664*(u/2359296) by clear * - coords; omega)
    (show 32*(2^14*u-1)≤2^19*u by clear * - u; omega) below
  exact middlePhysical hp hw (h:=14) (d:=19) rfl (by decide) hv physical paid below

#print axioms triplingClock17Depth19Phase21PhysicalAgreement

/-- All five middle d+2 profiles, with the physical depth left as a variable. -/
theorem triplingClock17MiddleFiveDepths15To19PhaseTwoPhysicalAgreement
    {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d u v : ℕ}
    (lo : 15≤d) (hi : d≤19) (adm : (2^d*u)%9=1) (hv : Odd v)
    (physical : 3^(d+2)*u=1+2^17*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  interval_cases d
  · exact triplingClock17Depth15Phase17PhysicalAgreement hp hw adm hv physical below
  · exact triplingClock17Depth16Phase18PhysicalAgreement hp hw adm hv physical below
  · exact triplingClock17Depth17Phase19PhysicalAgreement hp hw adm hv physical below
  · exact triplingClock17Depth18Phase20PhysicalAgreement hp hw adm hv physical below
  · exact triplingClock17Depth19Phase21PhysicalAgreement hp hw adm hv physical below

#print axioms triplingClock17MiddleFiveDepths15To19PhaseTwoPhysicalAgreement

end CollatzConjecture.TriplingClockSeventeenMiddlePhaseTwo
