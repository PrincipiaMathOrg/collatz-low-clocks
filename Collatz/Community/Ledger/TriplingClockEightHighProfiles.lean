import Collatz.Community.Ledger.TriplingClockEightFourthProfile
import Collatz.Community.Ledger.TriplingClockEightPairReduction
import Collatz.Community.Ledger.TriplingClockNineZeroPriceBank

namespace CollatzConjecture.TriplingClockEightHighProfiles
open TriplingAffinePairRoute TriplingAffineRoute TriplingAffinePriceBank Function
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

private def rows : Array (ℕ × Route) := #[
  (275, .interval [] []),
  (2993, .interval [] []),
  (1969, .interval [] []),
  (1339, .interval [] []),
  (827, .interval [] []),
  (3689, .join (decode "OHOOOOHHIDIIDGO") (decode "IDDD")),
  (1129, .join (decode "OHOOOOHHIDIIDG") (decode "IDDDI")),
  (2083, .interval [] []),
  (3107, .split (.interval (decode "I") (decode "ODDDDIDIDIRHOHOOHHHHH")) (.split (.split (.split (.interval (decode "I") (decode "OHHHH")) (.interval (decode "I") (decode "IDDDIRHOOHOOOHHH"))) (.interval (decode "I") (decode "ODDDDIDIDIRHOHOOHHHHOHH"))) (.split (.split (.split (.split (.interval (decode "I") (decode "OHODDIRHOOHOHODDDDDDDDIIRHHOHOHHH")) (.interval (decode "I") (decode "OHODDIRHOOHOHH"))) (.interval (decode "I") (decode "OHOHOODDDDIDIDIRHOHOOHHHHI"))) (.interval (decode "I") (decode "OHODDIRHOOHH"))) (.split (.split (.join (decode "OOHHHHOHHOHODDIIDGOHHH") (decode "IDIDIIGHOHOHOOOOHODDIIIRHHHIIDDDIDROOHHOHHHHODDD")) (.split (.split (.interval (decode "I") (decode "IDIDIIGHOHOHOOOOHODDIIIRHHHI")) (.split (.split (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOODDD") (decode "IGHOHOOOOHODDIIIRHHHIIIDDIDIDGOHOHHHOH")) (.split (.split (.split (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHHIII")) (.split (.join (decode "OOHHHHOHHIGIDGOHOHHORHO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHHIIIII")) (.split (.split (.split (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOOOOO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHH")) (.join (decode "OOHHHHOHHIGIDGOHOHHORDIDID") (decode "OHODDIRDIDDGOOHHIDIIIGHOOOOHHHOHOOHOHHHOHHHHIIIIIIIDDDDIDDDDDIIRH"))) (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHHIII"))) (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHHIII"))))) (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOOO") (decode "IDIDIIGHOHOHGHOOHHOHHHHHHII"))) (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOODDD") (decode "IGHOHOOOOHODDIIIRHHHIIIDDIDIDGOHOHHHOH")))) (.join (decode "OOHHHHOHHIGIDGOHOHHORHOOODDD") (decode "IGHOHOOOOHODDIIIRHHHIIIDDIDIDGOHOHHHOH")))) (.join (decode "OOHHHHOHHOHOO") (decode "IDIDIIGHOHOHOOOOHODDIIIRHHHIIDDDIDROOHHOHHHHHODD")))) (.split (.interval (decode "I") (decode "OHODDIRHOOOHHI")) (.split (.split (.interval (decode "I") (decode "IDIDIIGHOHOHGHOOHHHHHHIII")) (.interval (decode "I") (decode "OHODDIRHOOOHOHHI"))) (.split (.split (.split (.interval (decode "I") (decode "OHODDIRHOOOHOOOHHIDDDDDIDIDDIRHODDDDDDIIRHHOHOHHHH")) (.join (decode "OOHHHHOHHIGHOHOHHODD") (decode "OHODDIRHOOOHOOOHODDIIIDDDDIDDIDIRHOROOHODDIRHOOHOHH"))) (.split (.split (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDIIDG") (decode "OHODDIRHOOOHOOOOHODDIIIIDDDDIDDIDIRHOROOHODDI")) (.split (.split (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHHH")) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHHODDDDDDDDIIRHHOHOHHHOH"))) (.split (.split (.split (.split (.split (.split (.interval (decode "I") (decode "OHODDIRHOODDDGOOOHOHHHHHHOHHHOHH")) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOOHHHOH"))) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOOHHHH"))) (.interval (decode "I") (decode "OHODDIRHOODDDGOOOHOHHHHHHOHHHHI"))) (.split (.split (.split (.split (.split (.split (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHODDIDDIIGHOHHHOOHHHH")) (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOOHOH"))) (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOOHH"))) (.split (.split (.split (.split (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOOOHOHH")) (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDIIDGOH") (decode "OHODDIRHOOOHOOOOHHODDDDDDIDDIDIIIIIDIRHOHHOHOD"))) (.split (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDIIDGOH") (decode "OHODDIRHOOOHOOOOHHODDDDDDIDDIDIIIIIDIRHOHHOHOD")) (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDIIDGOHHI") (decode "OHODDIRHOOOHOOOOHHODDDDDDIDDIDIIIIIDIRHOHHOH")))) (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOOOHH"))) (.split (.join (decode "OOHHHHOHHIGIDGOHOHHOHOHOHHOH") (decode "IGHOHOOHOHGHOHOHOHHHOHHHHIIIDIDIII")) (.split (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOOOOHHI")) (.split (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDII") (decode "OHODDIRHOOOHOOOOHHOOHODDIIDDDDDDIIRDIDIIDDIIRHHOHH")) (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDIIDDIDDGOO") (decode "OHODDIRHOOOHOOOOHHOOHODDIIDDDDDDIIRDIDIIDD"))))))) (.interval (decode "I") (decode "OHOOOOHHOOOHHHHHOH"))) (.join (decode "OOHHHHOHHOHOHGOOOHHIDIIIIGID") (decode "OHOOOOHHOOOHHHHHHIDDIDIDIDDIDIDIR"))) (.split (.split (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOOHOHHH")) (.join (decode "OOHHHHOHHOHOHGOOOHHIDIIIIGIDG") (decode "OHOOOOHHOOOHHHHOHHIDIDIDIDIDDIDIDI"))) (.join (decode "OOHHHHOHHOHOHGOOOHHIDIIIIGID") (decode "IGHOHOOHOHOOHOHOHHHHIIDIDIDIDDIDIDIR"))))) (.interval (decode "I") (decode "OHODDIRHODDDGOOOHHHHHOHOHHHHI"))) (.split (.split (.split (.split (.split (.interval (decode "I") (decode "IGHOHOOHOHOOHODDIRHOOHHOHOHH")) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOHOOHHH"))) (.split (.interval (decode "I") (decode "IGHOHOOHOHOOHOHHHOHHH")) (.split (.interval (decode "I") (decode "IDIDIIGHOHOHGHOOHHHGOHHHOOHHHOHHHHI")) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOHOOHOHHI"))))) (.interval (decode "I") (decode "IGHOHOOHOHOOHODDIRHOOHHOHHI"))) (.interval (decode "I") (decode "IGHOHOOHOHOOHOHHHHII"))) (.interval (decode "I") (decode "OHODDIRHOOOHOOOOHHOHHI")))))) (.interval (decode "I") (decode "IDIDIIGHOHOHGHOOHHHHOOHHIDIDDIIDDDIDIIDIIIIIGHOOHOHHHHOHOOHHOHHI")))) (.split (.split (.interval (decode "I") (decode "OHODDIRHOOOHOOHHH")) (.interval (decode "I") (decode "IGHOHOOHODDIRHOOHHHH"))) (.join (decode "OOHHHHOHHIGHOHOHHODDDDIDII") (decode "OHODDIRHOOOHOOHODDIIDDDDIDDIDIRHOROOHODDIRH")))))))))),
  (353, .interval (decode "I") (decode "IDDDIRHORH")),
  (865, .split (.split (.interval (decode "") (decode "OHODDIRHODDDDIDIIDIRHOHHH")) (.split (.split (.split (.join (decode "OHOHODDIDGIDGOHHHOOHHOOOHHIDIRHOHH") (decode "IGHOHHHHIDDDDIIIIDIIDDIIGHOHHHHHHOHHOHOHO")) (.split (.join (decode "OHOHODDIDGIDGOHHHOOHHOOOHHIDIR") (decode "IGHOHHHHIDDDDIIIIDIIDDIIGHOHHHHHHOHHOHOHODDID")) (.join (decode "OHOHOOOHODDIIIDGOHHO") (decode "IDDDIRHOOHOOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHHOHOHODDIDDDDI")))) (.split (.join (decode "OHOHOOOHODDIIIDGOHHOOHHHHHHID") (decode "OHHOHHIDDDDDIIIIDIIDDIIGHOHHHHHHOHHOHOH")) (.split (.interval (decode "") (decode "IDDDIRHOOHOOOHOOHODDIIDDIDIDIDIIDDIRHOOOHHHOOHODDIRHI")) (.split (.split (.join (decode "OHOHOOOHOOHHOHHIDDGIDDIDIIGHOHO") (decode "OHHIDDGOOHOHHORHODDDDDDIIIDDIIRHHOHHOHHODDDD")) (.split (.split (.join (decode "OHOHOOOHOOHHIDDGOOH") (decode "IDIDIIGHOHOHGHOOOHOHHHHHHIDIDIIIDROOOHHHOODDDDIDI")) (.join (decode "OHOHOOOHOOHHOHHIDDGIDGOHHIDIIGHO") (decode "IDDDIRHOOHOOOHOOHHOOHODDIIIDGOHHIDIID"))) (.join (decode "OHOHOOOHOOHHOHHIDDDIDIDDDDDGOOOOO") (decode "IDIDIIGHOHOHGHOOOHOHHHHIDGOHHIDIDDIDDID")))) (.split (.interval (decode "") (decode "IDDDIRHOOHOOOHOOHHHH")) (.join (decode "OHOHOO") (decode "IDDDIRHOOHOOOHOOHHHODDIDDIDDDDDIIIIDROOOHODDIIRHHOHHOOHHHHHODDIDDIIDI"))))))) (.join (decode "OHOHOOOHOOHODDIDDDDIDIIDDIRHOOOHHHOHHHH") (decode "IDDDIRHOOHOOOHHIDDDDDIDIIDIRHOHHHHOHHO")))) (.split (.split (.interval (decode "") (decode "OOHODDIIRHHOH")) (.split (.split (.split (.interval (decode "") (decode "IDDDIRHOOHOOHHODDDGOOOHHIDIIIIDIDIDIIDDIRHOOOHHHOOHODDIRHI")) (.interval (decode "") (decode "IDIDIIGHOHOHOOHHHHHHI"))) (.split (.join (decode "OHOHODDIDGIDGOHHHOOHH") (decode "IDDDIRHOOHOOHHOOHODDIIDDDDDDIRHORHOOOHOHHODDDDDDII")) (.interval (decode "") (decode "IDDDIRHOOHOOHHOOHHI")))) (.split (.interval (decode "") (decode "IDDDIRHOOHOOHHOHODDIDDDDDDIRHORHI")) (.interval (decode "") (decode "IDDDIRHOOHOOHHOHH"))))) (.split (.split (.interval (decode "") (decode "IDDDIRHOOHOOHOHHI")) (.split (.interval (decode "") (decode "IDDDIRHOOHOOHOHOODDDDIDDDIIIIDROOOHODDIIRHHOHHI")) (.interval (decode "") (decode "IDDDIRHOOHOOHODDIIDGOHHHHOHHIDIDIDDDIDIIDIRHOHHH")))) (.split (.interval (decode "") (decode "IDDDIRHOOHOOHODDIIDGOHHHHHHIDDIDDDIDIIDIRHOHHH")) (.interval (decode "") (decode "OOOHODDIIIIDDDDIIIDROOOHHOHHHHHH")))))),
  (4555, .interval (decode "") (decode "IDDDIRHORH")),
  (2507, .join (decode "OOHOHGOOHHIDIIIGHOODDDDID") (decode "IDDDIRHORHODDDDIDIIDGOHHIDIIGHOHO")),
  (2201, .interval (decode "") (decode "IDDDIRHORHI"))]
private def row (d e : ℕ) := rows[(d-1)*2+(e-2)]? |>.getD (0,.interval [] [])
private def stride (g : ℕ) := 9*2^(g+1)
private def upperSeed (g d e : ℕ) := (3^(d+e)*(row d e).1-1)/2^g
private def upperStride (d e : ℕ) := 18*3^(d+e)
private def Good (r : Rule) (d e : ℕ) : Prop :=
  let a := (row d e).1
  0<a ∧ a<stride 8 ∧ (3^(d+e)*a)%2^(8+1)=1+2^8 ∧ Nat.Coprime (2^(8+1)) (3^(d+e)) ∧
    (2^d*a)%9=1 ∧ Nat.Coprime 9 (2^d) ∧ 3^(d+e)*a=1+2^8*upperSeed 8 d e ∧
    TriplingAffinePairRoute.accepts r (row d e).2 (2^d*a,2^d*stride 8) (a,stride 8)
      (upperSeed 8 d e,upperStride d e)=true
private instance (r : Rule) (d e : ℕ) : Decidable (Good r d e) := by unfold Good;infer_instance
private def Certified (r : Rule) : Prop := ∀ d : Fin 7, ∀ e : Fin 2,
  6≤(d.val+1)+(e.val+2) → (d.val+1≠4 ∨ e.val+2≠3) → Good r (d.val+1) (e.val+2)
private instance (r : Rule) : Decidable (Certified r) := by unfold Certified;infer_instance
private theorem checked : Certified TriplingClockNineZeroPriceBank.rule := by decide +kernel
private theorem paired_row {P : ℕ → Prop} {V : ℕ → ℕ} {rule : Rule}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices rule V)
    (cert : Certified rule) {d D u v : ℕ} (pos : 1≤d) (hd : d≤7) (hv : Odd v) (proper : 6≤D) (away : d≠4 ∨ D≠7)
    (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (physical : 3^D*u=1+2^8*v)
    (rank : 2^d*u≤V (2^d*u))
    (interval : ∀ n, 0<n → 38*n<V (2^d*u) → (P n ↔ P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P u ↔ P v := by
  let e := D-d
  have he : e=2 ∨ e=3 := by dsimp [e]; omega
  have hD : D=d+e := by dsimp [e];omega
  have ok := cert ⟨d-1,by omega⟩ ⟨e-2,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  dsimp only at ok
  rw [show d-1+1=d by omega,show e-2+2=e by omega] at ok
  obtain ⟨_,small,r2,gcd2,r9,gcd9,seedShape,path⟩ := ok
  let a := (row d e).1
  have hbin : 3^(d+e)*u ≡ 3^(d+e)*a [MOD 2^(8+1)] := by
    change (3^(d+e)*u)%2^(8+1)=(3^(d+e)*a)%2^(8+1)
    rw [←hD,physical, hD, r2]
    obtain ⟨k,hk⟩ := hv
    have form : 1+2^8*v=(1+2^8)+2^(8+1)*k := by rw [hk,pow_succ];ring
    have large : 1<2^8 := by decide
    rw [form,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
  have h9 : 2^d*u ≡ 2^d*a [MOD 9] := adm.trans r9.symm
  have congr := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 9 (2^(8+1)) from (by decide : Nat.Coprime 9 2).pow_right _)).mp
      ⟨h9.cancel_left_of_coprime gcd9,hbin.cancel_left_of_coprime gcd2⟩
  change u%stride 8=a%stride 8 at congr
  rw [Nat.mod_eq_of_lt small] at congr
  let k := u/stride 8
  have origin : a+stride 8*k=u := by change (row d e).1+stride 8*(u/stride 8)=u;rw [←congr];exact Nat.mod_add_div _ _
  have vOrigin : upperSeed 8 d e+upperStride d e*k=v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 8)
    apply Nat.add_left_cancel (n:=1)
    calc
      1+2^8*(upperSeed 8 d e+upperStride d e*k) =
          (1+2^8*upperSeed 8 d e)+(3^(d+e))*(stride 8*k) := by
            unfold upperStride stride;rw [pow_succ];ring
      _ = 3^(d+e)*(a+stride 8*k) := by rw [←seedShape];dsimp [a];ring
      _ = 1+2^8*v := by rw [origin,←hD,physical]
  have wallet : value (2^d*a,2^d*stride 8) k = 2^d*u := by
    dsimp [value];rw [←origin];ring
  have hit := TriplingAffinePairRoute.sound hp price below interval (row d e).2
    (2^d*a,2^d*stride 8) (a,stride 8) (upperSeed 8 d e,upperStride d e) k
    (wallet ▸ rank) path
  change P (a+stride 8*k) ↔ P (upperSeed 8 d e+upperStride d e*k) at hit
  rwa [origin,vOrigin] at hit

/-- Every physical exponent at least six except the depth-four, exponent-seven
profile has a complete
paired-word proof under the same original-parent rank. -/
theorem comparison {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (positive : 1≤d) (depth : d≤7) (odd : Odd v)
    (high : 6≤D) (away : d≠4 ∨ D≠7) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockNineZeroPriceBank.rank base) P (2^d*u)) :
    P u ↔ P v := by
  have price := TriplingClockNineZeroPriceBank.prices hb
  have budget := (extendedTriplingWeight_ge (2^d*u)).trans
    ((hb.1 _).trans (TriplingClockNineZeroPriceBank.bounds hb _).1)
  exact paired_row hp price checked positive depth odd high away phase adm shape budget
    (fun _ pos small => TriplingClockNineZeroPriceBank.initial_interval hp price below pos small) below

/-- Every clock-eight profile in the active positive-depth range with upper depth at least six
preserves both cofactor labels under the original strict parent hypothesis. -/
theorem all_high {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    {d D u v : ℕ} (positive : 1≤d) (depth : d≤7) (odd : Odd v)
    (high : 6≤D) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (shape : 3^D*u=1+256*v)
    (below : TriplingAgreementBelowWith (TriplingClockNineZeroPriceBank.rank base) P (2^d*u)) :
    P u ↔ P v := by
  by_cases away : d≠4 ∨ D≠7
  · exact comparison hp hb positive depth odd high away phase adm shape below
  · have hd : d=4 := by omega
    have hD : D=7 := by omega
    subst d; subst D
    exact TriplingClockEightFourthProfile.comparison hp hb odd adm shape below

#print axioms comparison
#print axioms all_high
end CollatzConjecture.TriplingClockEightHighProfiles
