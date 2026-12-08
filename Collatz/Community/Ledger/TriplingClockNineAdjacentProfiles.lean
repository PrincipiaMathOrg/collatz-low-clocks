import Collatz.Community.Ledger.TriplingClockNinePairReduction

/-! Adjacent cofactor profiles at clock nine, using the same parent price throughout. -/
namespace CollatzConjecture.TriplingClockNineAdjacentProfiles
open TriplingAffinePairRoute TriplingAffinePriceBank TriplingAffineRoute
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval
open private decode from Collatz.Community.Ledger.TriplingDyadicRankHighClocks
open private child child_value from Collatz.Community.Ledger.TriplingClockNinePairReduction

private inductive Cover where
  | solved (r : Route)
  | split (left right : Cover)
  | deep

private def check (r : Rule) (allow : Bool) : Cover → Form → Form → Form → Bool
  | .solved rt,b,x,y => accepts r rt b x y
  | .deep,_,_,y => allow && decide ((y.1+1)%1099511627776=0 ∧ y.2%1099511627776=0)
  | .split l u,b,x,y => check r allow l (child b 0) (child x 0) (child y 0) &&
      check r allow u (child b 1) (child x 1) (child y 1)

private theorem sound {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (pay : ∀ n,0<n → 38*n<V B → (P n↔P 1))
    (c : Cover) (b x y : Form) (k : ℕ) (allow : Bool) (room : value b k ≤ V B)
    (deep : allow=true → 1099511627776∣value y k+1 → (P (value x k) ↔ P (value y k)))
    (ok : check r allow c b x y=true) : P (value x k) ↔ P (value y k) := by
  induction c generalizing b x y k with
  | solved path => exact TriplingAffinePairRoute.sound hp prices below pay path b x y k room ok
  | deep =>
    obtain ⟨enabled,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,step⟩ := of_decide_eq_true test
    apply deep enabled
    change 1099511627776 ∣ y.1+y.2*k+1
    rw [show y.1+y.2*k+1=(y.1+1)+y.2*k by omega]
    exact dvd_add (Nat.dvd_of_mod_eq_zero lo) (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero step) k)
  | split l u il iu =>
    obtain ⟨ol,ou⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.even_or_odd k with ⟨j,h⟩|⟨j,h⟩
    · have e : k=2*j+0 := by omega
      simpa only [child_value,←e] using il _ _ _ j (by rwa [child_value,←e])
        (by simpa only [child_value,←e] using deep) ol
    · have e : k=2*j+1 := by omega
      simpa only [child_value,←e] using iu _ _ _ j (by rwa [child_value,←e])
        (by simpa only [child_value,←e] using deep) ou

private def j (a b : String) : Route := .join (decode a) (decode b)
private def i (a b : String) : Route := .interval (decode a) (decode b)
def expanded (r : Rule) : Rule := ⟨fun _ => true,fun x => if r.permit x then r.fee x else if light x then 152 else 1048576⟩
theorem lift_prices {r : Rule} {V base : ℕ→ℕ} (hb : TriplingRaisedWeightCompatible base)
    (priced : Prices r V) (cap : ∀ n,V n≤ max (base n) (152*n)) : Prices (expanded r) V := by
  intro x k _
  change V (value x k) ≤ (if r.permit x then r.fee x else if light x then 152 else 1048576) * value x k
  by_cases h : r.permit x=true
  · simpa only [h,ite_true] using priced x k h
  rw [ite_eq_right h]
  by_cases lt : light x=true
  · rw [ite_eq_left lt]
    have upper := light_sound hb lt k
    exact (cap _).trans (max_le (upper.trans (by omega)) le_rfl)
  rw [ite_eq_right lt]
  exact (cap _).trans (max_le (hb.2.1 _) (by omega))
theorem cap_raise (w base : ℕ→ℕ) (m r f : ℕ) (cap : ∀ n,w n≤ max (base n) (152*n))
    (fee : f≤152) (n : ℕ) : TriplingClockTwelvePriceBank.raiseRank w m r f n≤ max (base n) (152*n) := by
  unfold TriplingClockTwelvePriceBank.raiseRank
  split
  · exact max_le (cap n) ((Nat.mul_le_mul_right n fee).trans (le_max_right ..))
  · exact cap n
theorem pole_cap (base : ℕ→ℕ) (n : ℕ) : TriplingClockTenPolePriceBank.rank base n ≤ max (base n) (152*n) := by
  apply cap_raise _ _ _ _ _ _ (by decide)
  intro b
  apply cap_raise _ _ _ _ _ _ (by decide)
  intro y
  apply cap_raise _ _ _ _ _ _ (by decide)
  intro z
  apply cap_raise _ _ _ _ _ _ (by decide)
  intro a
  unfold TriplingAffinePriceBank.rank
  split
  · exact le_rfl
  split
  · exact max_le (le_max_left ..) ((show 4*a≤152*a by omega).trans (le_max_right ..))
  · exact le_max_left ..

private abbrev rule := expanded TriplingClockTenPolePriceBank.rule
private abbrev rank := TriplingClockTenPolePriceBank.rank
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

private def c14 : Cover :=
  (.solved (.split (.split (i "OHOHHHOHOHODDIDDDDIRHOOHHHOH" "OHHI") (.split (.split (i "OHOHHHOHOHODDIDDDDIRHOOHHHOH" "OHOHH") (.split (.split (i "OHOHHHOHOHOHOH" "OHODDDDDDIDROOHHOOHOHHHHII") (.split (j "OHOHHHOHOHOHOHG" "OHOHOOHODDI") (i "OHOHHHOHOHOHOH" "OHOHOOHH"))) (.split (.split (.split (i "OHOHHHOHOHOHOH" "ODDIDGOHOOHHHOOHODDIRHORH") (.split (i "OHOHHHOHOHOHOH" "OHOHOHOOHH") (j "OHOHHHOHOHOHO" "OHOHOHOOHODDIRDID"))) (i "OHOHHHOHOHOHOH" "OHOHOHOH")) (j "OHOHHHOHO" "OHODDDDDDIDROOHHOOHOHGOHHIDIIDDDIIDIRHOHH")))) (.split (.split (i "OHOHHHOHOHOHH" "OHOOHHI") (j "OHOHHHOHOHOHGOHHID" "OHOO")) (.split (.split (.split (.split (j "OHOHHHOHOHO" "OHOOOOOHODDIIIIRD") (j "OHOHHHOHODDIDGOHOOH" "OHOOOOOHHIDIDDDDD")) (.split (j "OHOHHHOHODD" "DDDIDGOHOOHHHOHHOOHHIDIDDIRHOODDDDDDIIDIRHO") (.split (j "OHOHHHOHODDIDGOHOOHHHHHHOOHODDIII" "OHOOO") (j "OHOHHHOHOHOHGOOOOOHHIDIIIII" "OHO")))) (.split (j "OHOHHHOHOD" "OHOOOOHHIDDDDDDDIIDIRHOH") (.split (j "OHOHHHOHOHOHGOOO" "OHOOOOHODD") (.split (j "OHOHHHOHODDIDGOHOOHHHHHHIIDGOHHHHHODDIDD" "DDDIDGOHOOHHHOHHODDDDIDIIIIIDROOOHOHHOHOO") (j "OHOHHHOHOH" "OHOOOOHODDIIIRDI"))))) (j "OHOHHHOHODDIDGOHOOHHHHHODDIIDIIDDIIGHOHHH" "OHODDD"))))) (.split (.split (.split (.split (.split (j "OHOHHHOHOHGOO" "OOOOOHODDII") (.split (.split (.split (.split (i "OHOHHHOHOHH" "OOOOOHHIDIIIDGOHHIDIIGHOHOOHODDIRHOOOOHHIDIIIDDIIDIIIIDGOHHOHHOHOHHOR") (j "OHOHHHOHOHGIDGOHHO" "OOOOOHHHGIDDID")) (.split (i "OHOHHHOHOHH" "OOOOOHHHOHHI") (j "OHOHHHOHOHHHHHODDIIDGOHHIDIIGIDGOHOH" "OOOOOHHHOHODDIDDIDID"))) (i "OHOHHHOHOHH" "OOOOOHHHHI")) (.split (i "OHOHHHOHOHH" "OOOOOHHIDIIIDGOHHIDIIGHOHOOHODDIRHOOHHIDIDDIIDIIIIDGOHHOHHOHOHHH") (j "OHOHHHOHOHGIDGOHHOHOHHHH" "ODDIDGOHOOOHHHHORHO")))) (.split (.split (.split (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHOHHIDDDIDIIDIIIIDGOHHIDIIGHOHOOOHHHOOHHIDDGOOHHIDIIIDIDDDIIIRHHHII") (.split (.split (.split (.split (i "OHOHHHOHOHH" "DDDIDGOHOOHHOHHHGOHHHHHHHHI") (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHHOOHHIDDGOOHHIDIIIDIDDDIIIRHHHII")) (.split (i "OHOHHHOHOHH" "OOOOOOHHOHODDIIDGOHHHHOHODDIIDDIIDROOOOHODDIIIRHHHI") (.split (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHIDDGOOHOHHHOHHHHIII") (.split (j "OHOHHHOHOH" "OOOOOOHHOHODDIIDGOHHHHOHHHGIDDIDIIIDIIIIIR") (i "OHOHHHOHOHH" "OOOOOOHHOHOHOHGIDDDDIIIRHHHI"))) (.split (i "OHOHHHOHOHH" "OOOOOOHHOHOHOHHH") (j "OHOHHHOHODDIDGOHOOHO" "OOOOOOHHOHODDIIDGOHHHHOHHIGIDDDDIIIIDI"))))) (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHIDDGOOHOHHHHIDGOHHIDIIDIDDDIIIRHHHII") (.split (j "OHOHHHOHOHGIDGOHHOHOOOHHHOOHODDIR" "OOOOOOHHOHODDIIDGOHHHHHHID") (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHIDDGOOHOHHHHHHIDIDIDDIIIDIDDIDDIRHOOOOHOOHOHHHH")))) (.split (.split (j "OHOHHHOHOHGIDG" "DDDIDGOHOOHHOHHHHOOHHHOODDDDIDDDIIIIDIDROOHODDI") (i "OHOHHHOHOHH" "OOOOOOHHOHHHODDDDDDIDIIDDDIIDIIRHHOOOHHIDROOHOH")) (.split (j "OHOHHHOHO" "DDDIDGOHOOHHOHHHHOOHHHHODDDDDDIIIDIDDIRHORD") (i "OHOHHHOHOHH" "DDDIDGOHOOHHOHHHHOOHHHHH"))))) (.split (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHOOHHIDIDGOHODDIIIDDIIDROOOOHODDIIIRHHHII") (i "OHOHHHOHOHH" "OOOOOOHHHHODDDDIDIDDDDIIRHHOHOHOHHOHH")) (.split (.split (j "OHOHHHOHOHHHHHHODDDDIDIDDGOOHHHHHHOO" "OOOOOOHHHOHODDIDDIDRODDIDDIDIRHOROOHODDIRHOOHOOOHODD") (.split (i "OHOHHHOHOHH" "OOOOOOHHHOHHH") (j "OHOHHHOHOHGOOOOOHOHHORDIDDDIIIIII" ""))) (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHOHHOOOHHIDIR") (.split (j "OHOHHHOHOHHHHHHIDDGOOHOHHOROOD" "OOOOOOHHIDIIIIDGOHHIDIIGHOHGHOOOHHHHHHIDDDDIRHORDIDIIDGOHHHOHHH") (.split (i "OHOHHHOHOHH" "OOOOOOHHIDIIIIDGOHHIDIIGHOHOOOHHOHHOHHIDDDDDIRHOR") (.split (.split (j "OHOHHHOHOHHHHHHIDDGOOHOHHOROOODDDGO" "OOOOOOHHHOOOOOHODDIII") (j "OHOHHHOHOHGOOOOOHOHHHHOOHODDIIIIID" "OOOOOOHH")) (j "OHOHHHOHOHHHHHHOHOHOOHHIDDGIDGIDGOH" "DDDIDGOHOOHHOHHHGOHHOHHHHHHIDDDDD")))))))) (j "OHOHHHOHOHGOOOOOHHIDIIII" "OO")) (.split (.split (.split (.split (i "OHOHHHOHOHH" "OOOOOOOHHIDIIIIIDGOHHOHOHHHHI") (.split (.split (.split (j "OHOHHHOHOHGIDGOHHOHOOHHHHOOHH" "GHOOHOOHHOHHOHO") (j "OHOHHHOHOHGIDGOHHOHOOHHHHOO" "OOOOOOOHHOOOHHID")) (.split (.split (i "OHOHHHOHOHH" "GIDGOHOHOHOOHHHOOOOHHIDIIDDIDDDIIIRHHHIII") (.split (.split (j "OHOHHHOHOHGIDGOHHID" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHOODDDDIDDDIDIIIIDIDROO") (.split (.split (.split (j "OHOHHHOHOHGID" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHOODDDDIDDDIDIIIIDIDROOHODDIR") (.split (.split (.split (j "OHOHHHOHOHGIDGOHHIDII" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHOODDDDIDDDIDIIIIDIDR") (j "OHOHHHOHOHHHHHHHGIDGOHOHOO" "GHOOHOOHHOHHIDDDIDIIDIIGHOHGHOOHOHOHOOHOHHHOHHHHIIIIIIDDDDID")) (j "OHOHHHOHOHGIDGOHHIDIIGHOHOOO" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHOODDDDIDDDIDI")) (j "OHOHHHOHOHGIDG" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHOODDDDIDDDIDIIIIDIDROOHODDI"))) (j "OHOHHHOHOHHHHHHHOOOHHIDIDGOH" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHRHHHIDDDDI")) (j "OHOHHHOHOHHHHHHHOOOHHIDIDGOHOHHHH" "GIDGOHOHOHOOHHHOOOOHODDIIIRHHHRHHHI"))) (j "OHOHHHOHOHHHHHHHGHOOOHOOHHIDDGDDD" "GIDGOHOHOHOOHHHOOOOHODDIIIR"))) (.split (j "OHOHHHOHOHGIDGOHHO" "OOOOOOOHHOOOOHHIDIIIDDDDIID") (j "OHOHHHOHOHGIDGOHHOHOOHHHHOOOHHID" "GHOOHOOHHOHHOO")))) (.split (j "OHOHHHOHO" "OOOOOOOHHOOHHIDIDDDDIIDIDDIRHORD") (j "OHOHHHOHOHGIDGOHHOHOOHHHHOHHIDD" "GHOOHOOHHOH")))) (i "OHOHHHOHOHH" "OOOOOOOHHIDIIIIIDGOHHIDIIGHOHOOOOOHODDIIIIRHHHH")) (j "OHOHHHOHOHG" "OOOOOOOHODDIIIIII")) (i "OHOHHHOHOHH" "DDDIDGOHOOHHOHHHHHHIII")))) (.split (.split (j "OHOHHHOHOHGOOOHHIDIII" "O") (.split (.split (.split (j "OHOHHHOHOHGO" "OOOOHODDII") (.split (j "OHOHHHOHOHGOO" "OOOOHODDI") (.split (i "OHOHHHOHOHH" "OOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHI") (j "OHOHHHOHOHGO" "OOOOHODDII")))) (j "OHOHHHOHOHGO" "OOOOHODDII")) (j "OHOHHHOHOHGOOOHHIDIIII" ""))) (.split (.split (.split (j "OHOHHHOHODDIDGOHOOHOOH" "GHOOHHHHOODDDDD") (.split (.split (.split (j "OHOHHHOHOHGIDGOHHIDIIGHOHOOOH" "GIDGOHOHOHHHHHHHOODDDDIDD") (i "OHOHHHOHOHH" "OOOOHHOOHHHODDIDDIDIDROOHOHHH")) (i "OHOHHHOHOHH" "GIDGOHOHOHHHHHHHHI")) (i "OHOHHHOHOHH" "GHOOHHHHOHH"))) (i "OHOHHHOHOHH" "GHOOHHHHH")) (.split (i "OHOHHHOHOHH" "OOOOHHHH") (j "OHOHHHOHOHHHHOHODDIIIDGOHHI" "OOOOHHHODDDDDDDDIIRHHOHOHHHODDIIDIDROOH"))))) (.split (j "OHOHHHOHOHGOOH" "OOOHOD") (.split (.split (.split (i "OHOHHHOHOHH" "OOOHHOHH") (j "OHOHHHOHOHHHODDIIGIDGOHOHHHHOH" "OOOHHOHOD")) (.split (.split (j "OHOHHHOHOHHHODDIIGIDGOHOHHHHOOHHIDII" "OOOHH") (i "OHOHHHOHOHH" "OOOHHOOHHI")) (.split (.split (j "OHOHHHOHOHHHODDIIGIDGOHOHHHHO" "OOOHHOOOHODDII") (j "OHOHHHOHOHHHODDIIGHOHHHH" "OOOHHOOOHHIDIIDGOHHIDIIDIDIIIIDGOHHOHHOOOHHIDIRHO")) (.split (.split (.split (j "OHOHHHOHOHHHODDIIGHO" "OOOHHIDIDGOHOHOOOOHODDIIIRHHHIIDDIIGHOHHHHRDDDDDDD") (j "OHOHHHOHOHHHODDIIGHOHHHHIDDIDI" "DDDIDGOHOOHHOHOHHHOHHHHIIIDDDDIDROOHHIDDDIDDDIRHO")) (.split (j "OHOHHHOHOHHHODDIIGIDGOHOHHHHOOOOOH" "OOOHHOOOOOHOD") (j "OHOHHHOHOHHHODDIIGHOHHHHIDG" "GIDGOHOHOOHHHOHHHHIDDIIDIIDIDIIIIDGOHHOHHOOOHHIDI"))) (.split (j "OHOHHHOHOHHHODDIIGIDGOHOHHHHOOOOHHIDII" "OOOHHOO") (j "OHOHHHOHOHHHODDIIGHOHHHHIDGOHODD" "OOOHHOOOOHHIDIIIDGOHHIDIIDIDIIIIDGOHHOHHOOO")))))) (.split (i "OHOHHHOHOHH" "OOOHHHH") (j "OHOHHHOHOHHHODDIIG" "OOOHHHODDDDDDIDIRHO"))))) (.split (.split (i "OHOHHHOHOHH" "OOHHH") (.split (i "OHOHHHOHOHH" "GHOHHHHI") (.split (i "OHOHHHOHOHH" "OOHHOHH") (.split (j "OHOHHHOHODDIDGOHOOHOHHHHH" "GHOHHHOHOD") (i "OHOHHHOHOHH" "GHOHHHOHH"))))) (j "OHOHHHOHOHGOHHI" "OOH")))))
private theorem p14 : check rule false c14 (1378,18432) (689,9216) (109,1458)=true := by decide +kernel

private def c24 : Cover :=
  (.solved (.split (.split (i "OHOHHHOHOH" "OHH") (i "OHOHHHOHOH" "OHODDIDDIDIRH")) (.split (.split (.split (.split (i "OHOHHHOHOH" "OOOOHODDIIIIDDIDIRH") (j "OHOHGOOHHHHHHOHODDI" "OOO")) (.split (.split (.split (j "OHOHHHOHOHGOOOOOHHIDI" "OOOOO") (j "OH" "OOOOOOHHIDIIIDDDDDDIIRDI")) (.split (i "OHOHHHOHOH" "DDDIDGOHOOHHOHHHHHHI") (.split (j "OHOHGOOHHHHHHOOOOHOD" "OOOOOOOH") (j "OHOHHHOHOHGOO" "OOOOOOOHODDIIII")))) (.split (j "OHOHGOOHHHHHHOOHO" "OOOOOHH") (j "OHOHHHOHOHGOOOOHH" "OOOOOHO")))) (.split (j "OHOHGOOHHHHHH" "OOOHHID") (j "OHOHHHOHOHGOOHHID" "OOO"))) (.split (i "OHOHHHOHOH" "OOHH") (j "OHOHHHOHOHGOHH" "OOHO")))))
private theorem p24 : check rule false c24 (35524,36864) (8881,9216) (1405,1458)=true := by decide +kernel

private def c25 : Cover :=
  (.split (.solved (.split (.split (.split (.split (.split (i "OOHOOHHHOHOHOHODDIDDDDIIRHHOH" "OHOHOHH") (.split (.split (.split (j "OOHOOHHHOIDIDDGOOHHHHOHHHOHHH" "OHOHOHOOHHI") (j "OOHOOHHHOHOHOHOHGOHH" "OHOHOHOOHO")) (j "OOHOOHHHOIDIDDGOOHHHHOHHHOHGIDGOHHIDIIDDDIIDIRHOHHI" "")) (.split (j "OOHOOHHHOHODDIDGOHOOHHHOOHODDIRDIDIIDDII" "OHOHODDDDDDIDR") (j "OOHOOHHHOHOHODDDDDDIDROOH" "OHOHOHOHODDIDDIDIID")))) (.split (.split (j "OOHOOHHHOIDIDDGOOHHHHOHHHH" "OHOHOOHHID") (j "OOHOOHHHOHOHOHGOHH" "OHOHOOHO")) (.split (.split (.split (.split (j "OOHOOHHHOHOHOHGOOOOHHIDIII" "OHOHOO") (j "OOHOOHHHOHODDIDGO" "OHOHOOOOOHHIDIDDDDDDIID")) (.split (j "OOHOOHHHOID" "ODDIDGOHOOHHHOHHOOHHIDIDDIRDDDIDDDDIIRHHO") (.split (j "OOHOOHHHOHODDIDGOHOOHHHHHHOOHODDIIII" "OHOHOO") (j "OOHOOHHHOHOHOHGOOOOOHHIDI" "OHOHOOOOO")))) (.split (j "OOHOOHHHOHODDIDGOHOOHHHHHHHODDIIII" "OHOH") (.split (j "OOHOOHHHOHOHOHGOOOHHIDIIII" "OHOH") (.split (j "OOHOOHHHOHOHOHG" "OHOHOOOOHODDIII") (.split (.split (j "OOHOOHHHOHOHOHGOOOHHIDIIIIDI" "OH") (.split (j "OOHOOHHHOHOHOHGOOO" "OHOHOOOOHODD") (.split (j "OOHOOHHHOHOHOHGOOOHHIDIIIIDID" "O") (j "OOHOOHHHOHODDIDGOHOOHHHHHHHHOHODDIIDGOH" "OHOHOOOOHOOOHHHODDIDDIDIDROOHOD")))) (j "OOHOOHHHOHOHOHGOOOHHID" "OHOHOOOO")))))) (j "OOHOOHHHO" "OHOHODDDDDDIDROOHHOOHOOHHIDDDDDIIDIRHOHHID")))) (.split (.split (i "OOHOOHHHOHOHOOHODDIR" "OHOHHH") (j "OOHOOHHHO" "OHOHHHODDIIDID")) (.split (j "OOHOOHHHOIDIDDGOOHHHHOHHO" "OHOHGOHHID") (i "OOHOOHHHOHOHODDDDDDIDROOHHOOHOOHHIDDDDDIIDIRHOHHHOH" "OHOHHI")))) (.split (j "OOHOOHHHOIDID" "OHGIDDDDIIRH") (.split (j "OOHOOHHHOIDIDDGOO" "OHGIDDDD") (.split (.split (j "OOHOOHHHOIDIDDGOOHHHHO" "OHG") (.split (.split (j "OOHOOHHHOHOHHHHIDDIIDGOHHHHHODDIDDIIDRO" "ODDIDGOHOOHHOHHHHHHIIIIDDDDIDDIRHOOOOHHIDIII") (j "OOHOOHHHOIDI" "OHGIDDDDIIRHH")) (j "OOHOOHHHOID" "OHGIDDDDIIRHHO"))) (.split (.split (.split (.split (.split (j "OOHOOHHHOIDIDDG" "OHGIDDDDII") (.split (.split (j "OOHOOHHHOHOHGOOOHHIDIIIIDI" "") (j "OOHOOHHHODDI" "OHOOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDDDDDDDIIDIRH")) (j "OOHOOHHHOIDIDDGOOHHHHORDI" ""))) (j "OOHOOHHHOI" "OHGIDDDDIIRHHOH")) (j "OOHOOHHHOIDIDDGOOHHHH" "OHGI")) (j "OOHOOHHHOIDIDDG" "OHGIDDDDII")) (j "OOHOOHHHOIDIDDGOOHHHH" "OHGI")))))) (.split (j "OOHOOHHHOIDID" "OHGIDDDDIIRH") (.split (j "OOHOOHHHOHOOHHID" "OHH") (i "OOHOOHHHOHOOHODDIRH" "OHHH"))))) (.split (.split (.solved (.split (j "OOHOOHHHOIDIDDGOOHHH" "OOOHHIDDDD") (j "OOHOOHHHOHGOOH" "OOOHOD"))) (.split (.solved (.split (.split (j "OOHOOHHHO" "OOOOHODDIIIRD") (.split (.split (j "OOHOOHHHOH" "OOOOHODDIIIR") (.split (j "OOHOOHHHOHGOOOHHIDII" "OO") (.split (.split (j "OOHOOHHHOID" "OOOOHOOOHHHODDIDDIDIDROOHODDIRHOOHHIDIDDIDDDDDDIIRHHO") (j "OOHOOHHHO" "OOOOHODDIIIRD")) (j "OOHOOHHHOHGOOOHHIDIII" "O")))) (j "OOHOOHHHOHGOOOHHID" "OOOO"))) (j "OOHOOHHHOIDID" "OOOOHHIDIDDDDDDIIRH"))) (.split (.solved (.split (j "OOHOOHHHOIDID" "OOOOOHHIDIIDDDDDDIIRH") (j "OOHOOHHHOHGOOOOHHIDII" "OOO"))) (.split (.solved (.split (j "OOHOOHHHOIDIDDGOOHHHHHHOO" "OOOOOOHHIDI") (j "OOHOOHHHOHGOOO" "OOOOOOHODDII"))) (.split (.split (.solved (j "OOHOOHHHOHHHHIDDIIGHOHHHOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHIDIIGHOHOHOOOOHODDIIIRHHH")) (.split (.split (.solved (j "OOHOOHHHOHHHHIDDIIGHOHHH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHIDIIGHOHOHOOOOHODDIIIRHHHII")) (.split (.split (.solved (j "OOHOOHHHOHHH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHHHIIRDDDD")) (.split (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDI")) (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDII" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOO")) (.split (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDG" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIII")) (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDIIII" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOH")) (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIR")) (.split (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDII")) (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHOD")) (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHI" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOH")) (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDG" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIII")) (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODD")) (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDII")) (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHOD")) (.split (.split (.split (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDIIII" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOH")) (.split (.deep) (.solved (j "OOHOOHHHOHHHHHHHGOODDD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIR")))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDI" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOO"))) (.solved (j "OOHOOHHHOHHHHHHHGOODDD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIR")))) (.solved (j "OOHOOHHHOHHHHHHHGOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHHH")))) (.solved (j "OOHOOHHHOHHHHHHHGOODD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRH")))) (.solved (j "OOHOOHHHOHHHHHHHGOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHHH")))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDI" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOO")))))) (.solved (j "OOHOOHHHOHHHHHHHGOOD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHH"))) (.solved (j "OOHOOHHHOHHHHHHHGOOD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHH"))))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODD")))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDIII" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHO"))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHIDIII" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHO"))))) (.solved (j "OOHOOHHHOHHHHHH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRHHHIIRD"))) (.solved (j "OOHOOHHHOHHHHHHHGOODDDGOOOHHI" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOH")))) (.solved (j "OOHOOHHHOHHHHHHHGOODD" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHHGHOHOOOOHODDIIIRH")))) (.solved (j "OOHOOHHHOHHHHIDDIIGH" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHIDIIGHOHOHOOOOHODDIIIRHHHIIDDDI")))) (.solved (j "OOHOOHHHOHHHHIDDIIGHOHHHOO" "GIDDIDIIIIGHOOHHOOHOHOOOOHODDIIIRHHHIIIDIIDGOHHIDIIGHOHOHOOOOHHIDIDDDDDDIIRHHOHOHHHH"))))))) (.solved (.split (.split (.split (.split (i "OOHOOHHHOHHI" "OOHHHOH") (j "OOHOOHHHOIDIDDGOOHHHH" "GHOHHOHODDIIID")) (i "OOHOOHHHOHHI" "OOHHHH")) (.split (j "OOHOOHHHOIDIDDGOOHHHH" "GHOHHHODDIID") (i "OOHOOHHHOHHI" "GHOHHHHII"))) (j "OOHOOHHHOHG" "OOHODDI")))))
private theorem p25 : check rule true c25 (14572,36864) (3643,9216) (1729,4374)=true := by decide +kernel

private def c35 : Cover :=
  (.solved (.split (.split (.split (i "OOHOOHHHOHOH" "DIDDDIIDGOHHHHOHHHOHHI") (j "OOHOOHHHOIDIDDGOOHHH" "DIDDDIIDGOHHHHOHHHOHODDID")) (.split (.split (j "OOHOOHHHOHOOHHI" "OHHH") (i "OOHOOHHHOHOOHODDIR" "OHH")) (j "OOHOOHHHOIDIDDGOO" "OHGIDDDD"))) (.split (j "OOHOOHHHOIDIDDGOOHHHHHHIDDDDIDDD" "DIDDDIIDGOH") (i "OOHOOHHHOHH" "DIDDDIIDGOHHHHOHHHHH"))))
private theorem p35 : check rule false c35 (61912,73728) (7739,9216) (3673,4374)=true := by decide +kernel


/-- The four affine routes and their strict original-parent price tests. -/
def Certified (r : Rule) : Prop :=
  check r false c14 (1378,18432) (689,9216) (109,1458)=true ∧
    check r false c24 (35524,36864) (8881,9216) (1405,1458)=true ∧
    check r true c25 (14572,36864) (3643,9216) (1729,4374)=true ∧
    check r false c35 (61912,73728) (7739,9216) (3673,4374)=true

instance (r : Rule) : Decidable (Certified r) := by unfold Certified;infer_instance

theorem certified : Certified rule := ⟨p14,p24,p25,p35⟩

/-- The two exponent-four profiles and the stronger exponent-five profile hold throughout.
In the remaining exponent-five profile only the displayed negative-one progression is required. -/
theorem cofactors_of_certified {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (prices : Prices r V) (cert : Certified r) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v)
    (hard : d=2 → D=5 → 1099511627776∣v+1 → (P u ↔ P v))
    (floor : 2^d*u≤V (2^d*u)) (pay : ∀ n,0<n → 38*n<V (2^d*u) → (P n↔P 1))
    (below : TriplingAgreementBelowWith V P (2^d*u)) : P u ↔ P v := by
  have pv := Nat.odd_iff.mp odd
  obtain ⟨ok14,ok24,ok25,ok35⟩ := cert
  let k := u/9216
  have applyRoute := sound hp prices below pay
  have profiles : (d=1 ∧ D=4) ∨ (d=2 ∧ D=4) ∨ (d=2 ∧ D=5) ∨ (d=3 ∧ D=5) := by omega
  rcases profiles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · norm_num at adm shape
    have hu : u=689+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=109+1458*k := by clear * -hu shape;omega
    have paid := applyRoute c14 (1378,18432) (689,9216) (109,1458) k false
      (by change 1378+18432*k≤V (2^1*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok14
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=8881+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=1405+1458*k := by clear * -hu shape;omega
    have paid := applyRoute c24 (35524,36864) (8881,9216) (1405,1458) k false
      (by change 35524+36864*k≤V (2^2*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok24
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=3643+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=1729+4374*k := by clear * -hu shape;omega
    have paid := applyRoute c25 (14572,36864) (3643,9216) (1729,4374) k true
      (by change 14572+36864*k≤V (2^2*u);apply le_trans _ floor;norm_num;omega)
      (by intro _ deep;simpa only [value,←hu,←hv] using hard rfl rfl (by simpa only [value,←hv] using deep)) ok25
    simpa only [value,←hu,←hv] using paid
  · norm_num at adm shape
    have hu : u=7739+9216*k := by dsimp [k];clear * -adm shape pv;omega
    have hv : v=3673+4374*k := by clear * -hu shape;omega
    have paid := applyRoute c35 (61912,73728) (7739,9216) (3673,4374) k false
      (by change 61912+73728*k≤V (2^3*u);apply le_trans _ floor;norm_num;omega)
      (by intro h;contradiction) ok35
    simpa only [value,←hu,←hv] using paid

/-- At the pole rank only the deep negative-one cofactor in the depth-two,
exponent-five profile remains among the four adjacent comparisons. -/
theorem adjacent_iff {P : ℕ → Prop} {base : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hb : TriplingRaisedWeightCompatible base) {d D u v : ℕ} (odd : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3) (region : D=4 ∨ D=5)
    (shape : 3^D*u=1+512*v) (below : TriplingAgreementBelowWith (rank base) P (2^d*u)) :
    (P (v+1) ↔ P v) ↔ (d=2 → D=5 → 1099511627776∣v+1 → (P v↔P 1)) := by
  have prices := TriplingClockTenPolePriceBank.prices hb
  have floor := (extendedTriplingWeight_ge (2^d*u)).trans ((hb.1 _).trans (TriplingClockTenPolePriceBank.bounds hb _).1)
  have pay (n : ℕ) (pos : 0<n) (cost : 38*n<rank base (2^d*u)) :=
    TriplingClockTenPolePriceBank.initial_interval hp prices below pos cost
  have folded : P u ↔ P (v+1) := by
    simpa only [Nat.add_comm 1 v] using labels hp (TriplingClockTenTwoForms.prefix_nine region shape)
  have left (hd : d=2) (hD : D=5) (deep : 1099511627776∣v+1) : P (v+1) ↔ P 1 := by
    have dv : 8∣v+1 := (by decide : 8∣1099511627776).trans deep
    obtain ⟨z,hz⟩ := dv
    have pos := odd.pos
    have f : 243*u=1+512*v := by simpa only [hD,show (3:ℕ)^5=243 by decide] using shape
    have raw : 38*z<2^d*u := by rw [hd];norm_num;omega
    rw [hz]
    exact (labels hp (shortcutFork_halvings 3 z)).trans (pay z (by omega) (raw.trans_le floor))
  constructor
  · intro both hd hD deep
    exact both.symm.trans (left hd hD deep)
  · intro hard
    exact folded.symm.trans (cofactors_of_certified hp (lift_prices hb prices (pole_cap base)) certified
      odd adm phase region shape
      (fun hd hD deep => folded.trans ((left hd hD deep).trans (hard hd hD deep).symm))
      floor pay below)

#print axioms lift_prices
#print axioms certified
#print axioms cofactors_of_certified
#print axioms adjacent_iff
end CollatzConjecture.TriplingClockNineAdjacentProfiles
