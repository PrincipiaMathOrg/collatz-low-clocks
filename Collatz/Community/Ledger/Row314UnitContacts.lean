import Collatz.Community.Ledger.Row314CommonSparse
import Collatz.Community.Ledger.Row314Ray29Transfer
import Collatz.Community.Ledger.Row314PhysicalCore

namespace CollatzConjecture.Row314UnitContacts
open Row314CriticalOriginal (old L lp original_buyer)
open Row314CriticalTransfer (Valid Inv)
open Row314CommonRank (Below)
open Row314FourIntervalCore (clock_label)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private mod_val upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314Ray40Price (buyer)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)

set_option maxRecDepth 80000
set_option maxHeartbeats 65000000
set_option exponentiation.threshold 8192

def Room (b g x : ℕ) : Prop := 0 < x ∧ x%3≠0 ∧ g*x < b

def Near (b g : ℕ) : Prop :=
  ∃ x y, Room b g x ∧ Room b g y ∧
    ∀ P, Row314CriticalTransfer.Inv P → Below old P b → (Q P b ↔ (P x ↔ P y))

def fits (f z : Form) (k : ℕ) : Prop :=
  0 < z.constant ∧ z.constant%3≠0 ∧ z.slope%3=0 ∧
    k*z.constant < f.constant ∧ k*z.slope ≤ f.slope

instance (f z : Form) (k : ℕ) : Decidable (fits f z k) := by
  unfold fits
  infer_instance

def can (f : Form) (i k : ℕ) (x : Form) (j : ℕ) (y : Form) (l : ℕ) : Bool :=
  decide (0 < f.constant ∧ 2^i ∣ f.slope ∧ 2^j ∣ x.slope ∧ 2^l ∣ y.slope ∧
    fits f x k ∧ fits f y k ∧ endpoint f i=endpoint x j ∧ endpoint (upper f) i=endpoint y l)

theorem room {f z : Form} {k : ℕ} (h : fits f z k) (t : ℕ) :
    Room (value f t) k (value z t) := by
  obtain ⟨p,u,v,lt,le⟩ := h
  refine ⟨by unfold value; omega,?_,?_⟩
  · intro miss
    have a := mod_val z t 3 _ rfl v
    exact u (a.symm.trans miss)
  unfold value
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)

theorem connect (f : Form) (i k : ℕ) (x : Form) (j : ℕ) (y : Form) (l : ℕ)
    (ok : can f i k x j y l=true) (t : ℕ) : Near (value f t) k := by
  obtain ⟨p,d,a,c,v,w,e,h⟩ := of_decide_eq_true ok
  refine ⟨_,_,room v t,room w t,?_⟩
  intro P inv _
  have ld := clock_label inv f i t d
  have rd := clock_label inv (upper f) i t (dvd_mul_of_dvd_right d 9)
  rw [e] at ld
  rw [upper_value f t p,h] at rd
  exact iff_congr (ld.trans (clock_label inv x j t a).symm)
    (rd.trans (clock_label inv y l t c).symm)

/-- Every listed arm pair has a common old budget. -/
inductive Listed : ℕ → ℕ → Prop where
  | row0 (t : ℕ) : Listed (169400530+143327232*t) 1
  | row1 (t : ℕ) : Listed (217176274+143327232*t) 1
  | row2 (t : ℕ) : Listed (301156498+254803968*t) 6
  | row3 (t : ℕ) : Listed (386091154+254803968*t) 6
  | row4 (t : ℕ) : Listed (5086988434+4831838208*t) 378
  | row6 (t : ℕ) : Listed (23149533394+11609505792*t) 1
  | row7 (t : ℕ) : Listed (41154726034+20639121408*t) 6
  | row8 (t : ℕ) : Listed (94931992018+77309411328*t) 252
  | row9 (t : ℕ) : Listed (136744552594+77309411328*t) 336
  | row10 (t : ℕ) : Listed (154156157074+77309411328*t) 958
  | row11 (t : ℕ) : Listed (161728380370+154618822656*t) 99
  | row12 (t : ℕ) : Listed (173067324562+97844723712*t) 79
  | row13 (t : ℕ) : Listed (200822465746+173946175488*t) 16
  | row14 (t : ℕ) : Listed (280554874066+173946175488*t) 4
  | row15 (t : ℕ) : Listed (357017716882+309237645312*t) 29
  | row16 (t : ℕ) : Listed (498764220562+309237645312*t) 8
  | row17 (t : ℕ) : Listed (1112012375698+660451885056*t) 1
  | row18 (t : ℕ) : Listed (1387729143442+1174136684544*t) 6
  | row19 (t : ℕ) : Listed (1451960903314+1391569403904*t) 1438
  | row20 (t : ℕ) : Listed (1471344879250+1391569403904*t) 639
  | row21 (t : ℕ) : Listed (1625963701906+1391569403904*t) 639
  | row22 (t : ℕ) : Listed (1761198548626+1391569403904*t) 1438
  | row23 (t : ℕ) : Listed (1779108038290+1174136684544*t) 6
  | row24 (t : ℕ) : Listed (1779342873490+1391569403904*t) 67
  | row25 (t : ℕ) : Listed (2089820169874+1391569403904*t) 639
  | row26 (t : ℕ) : Listed (2225055016594+1391569403904*t) 1438
  | row27 (t : ℕ) : Listed (2379673839250+1391569403904*t) 1438
  | row28 (t : ℕ) : Listed (2399057815186+1391569403904*t) 639
  | row29 (t : ℕ) : Listed (5004055690642+2972033482752*t) 136
  | row30 (t : ℕ) : Listed (6005282197906+4696546738176*t) 74
  | row31 (t : ℕ) : Listed (6244781145490+5283615080448*t) 40
  | row32 (t : ℕ) : Listed (6728384849554+4174708211712*t) 639
  | row33 (t : ℕ) : Listed (7346860140178+4174708211712*t) 639
  | row34 (t : ℕ) : Listed (7482094986898+4174708211712*t) 1438
  | row35 (t : ℕ) : Listed (8005986172306+5283615080448*t) 40
  | row36 (t : ℕ) : Listed (8100570277522+4174708211712*t) 1438
  | row37 (t : ℕ) : Listed (8896099005586+5283615080448*t) 10
  | row38 (t : ℕ) : Listed (11101833147538+9393093476352*t) 49
  | row39 (t : ℕ) : Listed (14232864306322+9393093476352*t) 49
  | row40 (t : ℕ) : Listed (27023769890578+21134460321792*t) 336
  | row41 (t : ℕ) : Listed (189640977565330+95105071448064*t) 6
  | row42 (t : ℕ) : Listed (853384399043986+427972821516288*t) 40
  | row43 (t : ℕ) : Listed (1517127820522642+760840571584512*t) 49

theorem near {b g : ℕ} (h : Listed b g) : Near b g := by
  cases h with
  | row0 t => exact connect ⟨169400530,143327232⟩ 16 1 ⟨53599387,45349632⟩ 8 ⟨152632628,129140163⟩ 0 (by decide +kernel) t
  | row1 t => exact connect ⟨217176274,143327232⟩ 16 1 ⟨68715931,45349632⟩ 8 ⟨195679349,129140163⟩ 0 (by decide +kernel) t
  | row2 t => exact connect ⟨301156498,254803968⟩ 20 6 ⟨47643899,40310784⟩ 11 ⟨1176391,995328⟩ 12 (by decide +kernel) t
  | row3 t => exact connect ⟨386091154,254803968⟩ 20 6 ⟨61080827,40310784⟩ 11 ⟨1508167,995328⟩ 12 (by decide +kernel) t
  | row4 t => exact connect ⟨5086988434,4831838208⟩ 29 378 ⟨10071077,9565938⟩ 1 ⟨13428103,12754584⟩ 3 (by decide +kernel) t
  | row6 t => exact connect ⟨23149533394,11609505792⟩ 16 1 ⟨7324657051,3673320192⟩ 8 ⟨20858105429,10460353203⟩ 0 (by decide +kernel) t
  | row7 t => exact connect ⟨41154726034,20639121408⟩ 20 6 ⟨6510806267,3265173504⟩ 11 ⟨160760647,80621568⟩ 12 (by decide +kernel) t
  | row8 t => exact connect ⟨94931992018,77309411328⟩ 33 252 ⟨15661975,12754584⟩ 3 ⟨375887399,306110016⟩ 6 (by decide +kernel) t
  | row9 t => exact connect ⟨136744552594,77309411328⟩ 33 336 ⟨406084555,229582512⟩ 4 ⟨8460095,4782969⟩ 0 (by decide +kernel) t
  | row10 t => exact connect ⟨154156157074,77309411328⟩ 33 958 ⟨160760647,80621568⟩ 12 ⟨9537314,4782969⟩ 0 (by decide +kernel) t
  | row11 t => exact connect ⟨161728380370,154618822656⟩ 34 99 ⟨13341055,12754584⟩ 3 ⟨1620938179,1549681956⟩ 2 (by decide +kernel) t
  | row12 t => exact connect ⟨173067324562,97844723712⟩ 27 79 ⟨406084555,229582512⟩ 4 ⟨2165784295,1224440064⟩ 8 (by decide +kernel) t
  | row13 t => exact connect ⟨200822465746,173946175488⟩ 31 16 ⟨12076574360,10460353203⟩ 0 ⟨1116940135,967458816⟩ 14 (by decide +kernel) t
  | row14 t => exact connect ⟨280554874066,173946175488⟩ 31 4 ⟨56174332543,34828517376⟩ 16 ⟨3510895783,2176782336⟩ 12 (by decide +kernel) t
  | row15 t => exact connect ⟨357017716882,309237645312⟩ 35 29 ⟨12076574360,10460353203⟩ 0 ⟨5521982,4782969⟩ 0 (by decide +kernel) t
  | row16 t => exact connect ⟨498764220562,309237645312⟩ 35 8 ⟨56174332543,34828517376⟩ 16 ⟨20571655,12754584⟩ 3 (by decide +kernel) t
  | row17 t => exact connect ⟨1112012375698,660451885056⟩ 25 1 ⟨120661063,71663616⟩ 15 ⟨951061377631,564859072962⟩ 1 (by decide +kernel) t
  | row18 t => exact connect ⟨1387729143442,1174136684544⟩ 29 6 ⟨120598619,102036672⟩ 6 ⟨222538371613,188286357654⟩ 1 (by decide +kernel) t
  | row19 t => exact connect ⟨1451960903314,1391569403904⟩ 34 1438 ⟨4990541,4782969⟩ 0 ⟨1009444711,967458816⟩ 14 (by decide +kernel) t
  | row20 t => exact connect ⟨1471344879250,1391569403904⟩ 34 639 ⟨13485775,12754584⟩ 3 ⟨2301572263,2176782336⟩ 12 (by decide +kernel) t
  | row21 t => exact connect ⟨1625963701906,1391569403904⟩ 34 639 ⟨14902951,12754584⟩ 3 ⟨2543436967,2176782336⟩ 12 (by decide +kernel) t
  | row22 t => exact connect ⟨1761198548626,1391569403904⟩ 34 1438 ⟨6053423,4782969⟩ 0 ⟨1224435559,967458816⟩ 14 (by decide +kernel) t
  | row23 t => exact connect ⟨1779108038290,1174136684544⟩ 29 6 ⟨154610843,102036672⟩ 6 ⟨285300490831,188286357654⟩ 1 (by decide +kernel) t
  | row24 t => exact connect ⟨1779342873490,1391569403904⟩ 34 67 ⟨463893755,362797056⟩ 11 ⟨26390400283,20639121408⟩ 20 (by decide +kernel) t
  | row25 t => exact connect ⟨2089820169874,1391569403904⟩ 34 639 ⟨19154479,12754584⟩ 3 ⟨3269031079,2176782336⟩ 12 (by decide +kernel) t
  | row26 t => exact connect ⟨2225055016594,1391569403904⟩ 34 1438 ⟨7647746,4782969⟩ 0 ⟨1546921831,967458816⟩ 14 (by decide +kernel) t
  | row27 t => exact connect ⟨2379673839250,1391569403904⟩ 34 1438 ⟨8179187,4782969⟩ 0 ⟨1654417255,967458816⟩ 14 (by decide +kernel) t
  | row28 t => exact connect ⟨2399057815186,1391569403904⟩ 34 639 ⟨21988831,12754584⟩ 3 ⟨3752760487,2176782336⟩ 12 (by decide +kernel) t
  | row29 t => exact connect ⟨5004055690642,2972033482752⟩ 24 136 ⟨36609460927,21743271936⟩ 28 ⟨687202471,408146688⟩ 8 (by decide +kernel) t
  | row30 t => exact connect ⟨6005282197906,4696546738176⟩ 31 74 ⟨26390400283,20639121408⟩ 20 ⟨80251354507,62762119218⟩ 1 (by decide +kernel) t
  | row31 t => exact connect ⟨6244781145490,5283615080448⟩ 28 40 ⟨154192127047,130459631616⟩ 29 ⟨101755085,86093442⟩ 1 (by decide +kernel) t
  | row32 t => exact connect ⟨6728384849554,4174708211712⟩ 34 639 ⟨61669759,38263752⟩ 3 ⟨10524972199,6530347008⟩ 12 (by decide +kernel) t
  | row33 t => exact connect ⟨7346860140178,4174708211712⟩ 34 639 ⟨67338463,38263752⟩ 3 ⟨11492431015,6530347008⟩ 12 (by decide +kernel) t
  | row34 t => exact connect ⟨7482094986898,4174708211712⟩ 34 1438 ⟨25716740,14348907⟩ 0 ⟨5201766247,2902376448⟩ 14 (by decide +kernel) t
  | row35 t => exact connect ⟨8005986172306,5283615080448⟩ 28 40 ⟨197678670919,130459631616⟩ 29 ⟨130452899,86093442⟩ 1 (by decide +kernel) t
  | row36 t => exact connect ⟨8100570277522,4174708211712⟩ 34 1438 ⟨27842504,14348907⟩ 0 ⟨5631747943,2902376448⟩ 14 (by decide +kernel) t
  | row37 t => exact connect ⟨8896099005586,5283615080448⟩ 28 10 ⟨36609460927,21743271936⟩ 28 ⟨845387891227,502096953744⟩ 4 (by decide +kernel) t
  | row38 t => exact connect ⟨11101833147538,9393093476352⟩ 32 49 ⟨154192127047,130459631616⟩ 29 ⟨222538371613,188286357654⟩ 1 (by decide +kernel) t
  | row39 t => exact connect ⟨14232864306322,9393093476352⟩ 32 49 ⟨197678670919,130459631616⟩ 29 ⟨285300490831,188286357654⟩ 1 (by decide +kernel) t
  | row40 t => exact connect ⟨27023769890578,21134460321792⟩ 30 336 ⟨17833634335,13947137604⟩ 2 ⟨80251354507,62762119218⟩ 1 (by decide +kernel) t
  | row41 t => exact connect ⟨189640977565330,95105071448064⟩ 29 6 ⟨16480478363,8264970432⟩ 6 ⟨30411117715471,15251194969974⟩ 1 (by decide +kernel) t
  | row42 t => exact connect ⟨853384399043986,427972821516288⟩ 28 40 ⟨21071219729479,10567230160896⟩ 29 ⟨13905403619,6973568802⟩ 1 (by decide +kernel) t
  | row43 t => exact connect ⟨1517127820522642,760840571584512⟩ 32 49 ⟨21071219729479,10567230160896⟩ 29 ⟨30411117715471,15251194969974⟩ 1 (by decide +kernel) t

theorem price29 (t : ℕ) : old (B t)=L*B t := by
  apply Row314CriticalOriginal.at_shield (by omega)
    (Row314CarrySixShield.direct (.ray29 t))
  rintro ⟨_,h,_,_,_,term,_⟩
  exact Row314Ray29Transfer.no_terminal h t term

theorem near29 (t : ℕ) : Near (B t) 136 := near (.row29 t)

open Row314Ray40Prior (A D R J)

theorem near40 (t : ℕ) : Near (buyer t) 1515 := by
  obtain ⟨_,_,_,_,sl,sr,ul,ur⟩ := Row314Ray40Prior.gaps t
  refine ⟨R t,J t,⟨by unfold R; omega,ul,sl⟩,⟨by unfold J; omega,ur,by omega⟩,?_⟩
  intro P inv low
  obtain ⟨a,b,c,d⟩ := Row314Ray40Prior.contacts inv t
  exact (Row314Ray40Prior.equivalent inv low).trans
    (iff_congr (a.trans c.symm) (b.trans d.symm))

#print axioms room
#print axioms connect
#print axioms near
#print axioms price29
#print axioms near29
#print axioms near40
end CollatzConjecture.Row314UnitContacts
