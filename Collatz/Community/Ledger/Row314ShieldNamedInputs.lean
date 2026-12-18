import Collatz.Community.Ledger.Row314ShieldTrees
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.Row314ShieldNamedInputs
open Row314ShieldTrees
open ThreeHeightSixGateCertificates (Form value)
private def directTable : Row314ShieldTrees.Tree Form := .pair (.pair (.pair (.pair (.pair (Tree.leaf ⟨169400530,143327232⟩) (Tree.leaf ⟨217176274,143327232⟩)) (.pair (Tree.leaf ⟨301156498,254803968⟩) (.pair (Tree.leaf ⟨386091154,254803968⟩) (Tree.leaf ⟨5086988434,4831838208⟩)))) (.pair (.pair (Tree.leaf ⟨5144340754,2579890176⟩) (.pair (Tree.leaf ⟨23149533394,11609505792⟩) (Tree.leaf ⟨41154726034,20639121408⟩))) (.pair (Tree.leaf ⟨94931992018,77309411328⟩) (.pair (Tree.leaf ⟨136744552594,77309411328⟩) (Tree.leaf ⟨154156157074,77309411328⟩))))) (.pair (.pair (.pair (Tree.leaf ⟨161728380370,154618822656⟩) (Tree.leaf ⟨173067324562,97844723712⟩)) (.pair (Tree.leaf ⟨200822465746,173946175488⟩) (.pair (Tree.leaf ⟨280554874066,173946175488⟩) (Tree.leaf ⟨357017716882,309237645312⟩)))) (.pair (.pair (Tree.leaf ⟨498764220562,309237645312⟩) (.pair (Tree.leaf ⟨1112012375698,660451885056⟩) (Tree.leaf ⟨1387729143442,1174136684544⟩))) (.pair (Tree.leaf ⟨1451960903314,1391569403904⟩) (.pair (Tree.leaf ⟨1471344879250,1391569403904⟩) (Tree.leaf ⟨1625963701906,1391569403904⟩)))))) (.pair (.pair (.pair (.pair (Tree.leaf ⟨1761198548626,1391569403904⟩) (Tree.leaf ⟨1779108038290,1174136684544⟩)) (.pair (Tree.leaf ⟨1779342873490,1391569403904⟩) (.pair (Tree.leaf ⟨2089820169874,1391569403904⟩) (Tree.leaf ⟨2225055016594,1391569403904⟩)))) (.pair (.pair (Tree.leaf ⟨2379673839250,1391569403904⟩) (.pair (Tree.leaf ⟨2399057815186,1391569403904⟩) (Tree.leaf ⟨5004055690642,2972033482752⟩))) (.pair (Tree.leaf ⟨6005282197906,4696546738176⟩) (.pair (Tree.leaf ⟨6244781145490,5283615080448⟩) (Tree.leaf ⟨6728384849554,4174708211712⟩))))) (.pair (.pair (.pair (Tree.leaf ⟨7346860140178,4174708211712⟩) (Tree.leaf ⟨7482094986898,4174708211712⟩)) (.pair (Tree.leaf ⟨8005986172306,5283615080448⟩) (.pair (Tree.leaf ⟨8100570277522,4174708211712⟩) (Tree.leaf ⟨8896099005586,5283615080448⟩)))) (.pair (.pair (Tree.leaf ⟨11101833147538,9393093476352⟩) (.pair (Tree.leaf ⟨14232864306322,9393093476352⟩) (Tree.leaf ⟨27023769890578,21134460321792⟩))) (.pair (Tree.leaf ⟨189640977565330,95105071448064⟩) (.pair (Tree.leaf ⟨853384399043986,427972821516288⟩) (Tree.leaf ⟨1517127820522642,760840571584512⟩))))))
private theorem directSound : all (fun f => ∀ t, Row314RepriceLower.DirectImages (value f t)) directTable := ⟨⟨⟨⟨⟨Row314RepriceLower.DirectImages.ray0,Row314RepriceLower.DirectImages.ray1⟩,⟨Row314RepriceLower.DirectImages.ray2,⟨Row314RepriceLower.DirectImages.ray3,Row314RepriceLower.DirectImages.ray4⟩⟩⟩,⟨⟨Row314RepriceLower.DirectImages.ray5,⟨Row314RepriceLower.DirectImages.ray6,Row314RepriceLower.DirectImages.ray7⟩⟩,⟨Row314RepriceLower.DirectImages.ray8,⟨Row314RepriceLower.DirectImages.ray9,Row314RepriceLower.DirectImages.ray10⟩⟩⟩⟩,⟨⟨⟨Row314RepriceLower.DirectImages.ray11,Row314RepriceLower.DirectImages.ray12⟩,⟨Row314RepriceLower.DirectImages.ray13,⟨Row314RepriceLower.DirectImages.ray14,Row314RepriceLower.DirectImages.ray15⟩⟩⟩,⟨⟨Row314RepriceLower.DirectImages.ray16,⟨Row314RepriceLower.DirectImages.ray17,Row314RepriceLower.DirectImages.ray18⟩⟩,⟨Row314RepriceLower.DirectImages.ray19,⟨Row314RepriceLower.DirectImages.ray20,Row314RepriceLower.DirectImages.ray21⟩⟩⟩⟩⟩,⟨⟨⟨⟨Row314RepriceLower.DirectImages.ray22,Row314RepriceLower.DirectImages.ray23⟩,⟨Row314RepriceLower.DirectImages.ray24,⟨Row314RepriceLower.DirectImages.ray25,Row314RepriceLower.DirectImages.ray26⟩⟩⟩,⟨⟨Row314RepriceLower.DirectImages.ray27,⟨Row314RepriceLower.DirectImages.ray28,Row314RepriceLower.DirectImages.ray29⟩⟩,⟨Row314RepriceLower.DirectImages.ray30,⟨Row314RepriceLower.DirectImages.ray31,Row314RepriceLower.DirectImages.ray32⟩⟩⟩⟩,⟨⟨⟨Row314RepriceLower.DirectImages.ray33,Row314RepriceLower.DirectImages.ray34⟩,⟨Row314RepriceLower.DirectImages.ray35,⟨Row314RepriceLower.DirectImages.ray36,Row314RepriceLower.DirectImages.ray37⟩⟩⟩,⟨⟨Row314RepriceLower.DirectImages.ray38,⟨Row314RepriceLower.DirectImages.ray39,Row314RepriceLower.DirectImages.ray40⟩⟩,⟨Row314RepriceLower.DirectImages.ray41,⟨Row314RepriceLower.DirectImages.ray42,Row314RepriceLower.DirectImages.ray43⟩⟩⟩⟩⟩⟩
def direct (n : ℕ) : Bool := any (onRay n) directTable
theorem direct_iff (n : ℕ) : direct n=true ↔ Row314RepriceLower.DirectImages n := by
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq,select,onRay_iff]
  constructor
  · rintro ⟨f,mem,t,rfl⟩
    exact (read directSound mem) t
  · intro witness
    cases witness with
    | ray0 t => exact ⟨⟨169400530,143327232⟩,Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray1 t => exact ⟨⟨217176274,143327232⟩,Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (rfl))))),t,rfl⟩
    | ray2 t => exact ⟨⟨301156498,254803968⟩,Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray3 t => exact ⟨⟨386091154,254803968⟩,Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray4 t => exact ⟨⟨5086988434,4831838208⟩,Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray5 t => exact ⟨⟨5144340754,2579890176⟩,Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray6 t => exact ⟨⟨23149533394,11609505792⟩,Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray7 t => exact ⟨⟨41154726034,20639121408⟩,Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray8 t => exact ⟨⟨94931992018,77309411328⟩,Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray9 t => exact ⟨⟨136744552594,77309411328⟩,Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray10 t => exact ⟨⟨154156157074,77309411328⟩,Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray11 t => exact ⟨⟨161728380370,154618822656⟩,Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray12 t => exact ⟨⟨173067324562,97844723712⟩,Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (rfl))))),t,rfl⟩
    | ray13 t => exact ⟨⟨200822465746,173946175488⟩,Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray14 t => exact ⟨⟨280554874066,173946175488⟩,Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray15 t => exact ⟨⟨357017716882,309237645312⟩,Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray16 t => exact ⟨⟨498764220562,309237645312⟩,Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray17 t => exact ⟨⟨1112012375698,660451885056⟩,Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray18 t => exact ⟨⟨1387729143442,1174136684544⟩,Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray19 t => exact ⟨⟨1451960903314,1391569403904⟩,Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray20 t => exact ⟨⟨1471344879250,1391569403904⟩,Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray21 t => exact ⟨⟨1625963701906,1391569403904⟩,Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray22 t => exact ⟨⟨1761198548626,1391569403904⟩,Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray23 t => exact ⟨⟨1779108038290,1174136684544⟩,Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (rfl))))),t,rfl⟩
    | ray24 t => exact ⟨⟨1779342873490,1391569403904⟩,Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray25 t => exact ⟨⟨2089820169874,1391569403904⟩,Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray26 t => exact ⟨⟨2225055016594,1391569403904⟩,Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray27 t => exact ⟨⟨2379673839250,1391569403904⟩,Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray28 t => exact ⟨⟨2399057815186,1391569403904⟩,Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray29 t => exact ⟨⟨5004055690642,2972033482752⟩,Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray30 t => exact ⟨⟨6005282197906,4696546738176⟩,Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray31 t => exact ⟨⟨6244781145490,5283615080448⟩,Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray32 t => exact ⟨⟨6728384849554,4174708211712⟩,Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray33 t => exact ⟨⟨7346860140178,4174708211712⟩,Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray34 t => exact ⟨⟨7482094986898,4174708211712⟩,Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (rfl))))),t,rfl⟩
    | ray35 t => exact ⟨⟨8005986172306,5283615080448⟩,Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray36 t => exact ⟨⟨8100570277522,4174708211712⟩,Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray37 t => exact ⟨⟨8896099005586,5283615080448⟩,Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray38 t => exact ⟨⟨11101833147538,9393093476352⟩,Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (rfl))))),t,rfl⟩
    | ray39 t => exact ⟨⟨14232864306322,9393093476352⟩,Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray40 t => exact ⟨⟨27023769890578,21134460321792⟩,Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (rfl)))))),t,rfl⟩
    | ray41 t => exact ⟨⟨189640977565330,95105071448064⟩,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl))))),t,rfl⟩
    | ray42 t => exact ⟨⟨853384399043986,427972821516288⟩,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (rfl)))))),t,rfl⟩
    | ray43 t => exact ⟨⟨1517127820522642,760840571584512⟩,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))),t,rfl⟩
private def sixTable : Row314ShieldTrees.Tree Form := .pair (.pair (.pair (Tree.leaf ⟨123919282,63700992⟩) (.pair (Tree.leaf ⟨146867122,75497472⟩) (Tree.leaf ⟨363106738,339738624⟩))) (.pair (.pair (Tree.leaf ⟨610846642,362797056⟩) (Tree.leaf ⟨1601921458,1207959552⟩)) (.pair (Tree.leaf ⟨2316852658,1811939328⟩) (Tree.leaf ⟨3604323250,2717908992⟩)))) (.pair (.pair (Tree.leaf ⟨3672876466,2717908992⟩) (.pair (Tree.leaf ⟨4593941938,3623878656⟩) (Tree.leaf ⟨6107508658,3057647616⟩))) (.pair (.pair (Tree.leaf ⟨6436764082,4831838208⟩) (Tree.leaf ⟨7422300082,5804752896⟩)) (.pair (Tree.leaf ⟨10042519474,6879707136⟩) (Tree.leaf ⟨14119604146,9663676416⟩))))
private theorem sixSound : all (fun f => ∀ t, (value f t)%4608=946 → Row314TwoFamilyLower.SixImages (value f t)) sixTable := ⟨⟨⟨Row314TwoFamilyLower.SixImages.ray0,⟨Row314TwoFamilyLower.SixImages.ray1,Row314TwoFamilyLower.SixImages.ray2⟩⟩,⟨⟨Row314TwoFamilyLower.SixImages.ray3,Row314TwoFamilyLower.SixImages.ray4⟩,⟨Row314TwoFamilyLower.SixImages.ray5,Row314TwoFamilyLower.SixImages.ray6⟩⟩⟩,⟨⟨Row314TwoFamilyLower.SixImages.ray7,⟨Row314TwoFamilyLower.SixImages.ray8,Row314TwoFamilyLower.SixImages.ray9⟩⟩,⟨⟨Row314TwoFamilyLower.SixImages.ray10,Row314TwoFamilyLower.SixImages.ray11⟩,⟨Row314TwoFamilyLower.SixImages.ray12,Row314TwoFamilyLower.SixImages.ray13⟩⟩⟩⟩
def six (n : ℕ) : Bool := decide (n%4608=946) && any (onRay n) sixTable
theorem six_iff (n : ℕ) : six n=true ↔ Row314TwoFamilyLower.SixImages n := by
  simp only [six,Bool.and_eq_true,decide_eq_true_eq,select,onRay_iff]
  constructor
  · rintro ⟨phase,f,mem,t,rfl⟩
    exact (read sixSound mem) t phase
  · intro witness
    cases witness with
    | ray0 t phase => exact ⟨phase,⟨123919282,63700992⟩,Or.inl (Or.inl (Or.inl (rfl))),t,rfl⟩
    | ray1 t phase => exact ⟨phase,⟨146867122,75497472⟩,Or.inl (Or.inl (Or.inr (Or.inl (rfl)))),t,rfl⟩
    | ray2 t phase => exact ⟨phase,⟨363106738,339738624⟩,Or.inl (Or.inl (Or.inr (Or.inr (rfl)))),t,rfl⟩
    | ray3 t phase => exact ⟨phase,⟨610846642,362797056⟩,Or.inl (Or.inr (Or.inl (Or.inl (rfl)))),t,rfl⟩
    | ray4 t phase => exact ⟨phase,⟨1601921458,1207959552⟩,Or.inl (Or.inr (Or.inl (Or.inr (rfl)))),t,rfl⟩
    | ray5 t phase => exact ⟨phase,⟨2316852658,1811939328⟩,Or.inl (Or.inr (Or.inr (Or.inl (rfl)))),t,rfl⟩
    | ray6 t phase => exact ⟨phase,⟨3604323250,2717908992⟩,Or.inl (Or.inr (Or.inr (Or.inr (rfl)))),t,rfl⟩
    | ray7 t phase => exact ⟨phase,⟨3672876466,2717908992⟩,Or.inr (Or.inl (Or.inl (rfl))),t,rfl⟩
    | ray8 t phase => exact ⟨phase,⟨4593941938,3623878656⟩,Or.inr (Or.inl (Or.inr (Or.inl (rfl)))),t,rfl⟩
    | ray9 t phase => exact ⟨phase,⟨6107508658,3057647616⟩,Or.inr (Or.inl (Or.inr (Or.inr (rfl)))),t,rfl⟩
    | ray10 t phase => exact ⟨phase,⟨6436764082,4831838208⟩,Or.inr (Or.inr (Or.inl (Or.inl (rfl)))),t,rfl⟩
    | ray11 t phase => exact ⟨phase,⟨7422300082,5804752896⟩,Or.inr (Or.inr (Or.inl (Or.inr (rfl)))),t,rfl⟩
    | ray12 t phase => exact ⟨phase,⟨10042519474,6879707136⟩,Or.inr (Or.inr (Or.inr (Or.inl (rfl)))),t,rfl⟩
    | ray13 t phase => exact ⟨phase,⟨14119604146,9663676416⟩,Or.inr (Or.inr (Or.inr (Or.inr (rfl)))),t,rfl⟩
#print axioms direct_iff
#print axioms six_iff
end CollatzConjecture.Row314ShieldNamedInputs
