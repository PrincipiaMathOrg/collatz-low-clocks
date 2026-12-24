import Collatz.Community.Ledger.Row314Exact30UnitDirect
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Exact30Direct4281Wallets
open Row314Exact30UnitDirect

def book : Nat → UnitWallet
  | 0 => ⟨269733682,301989888,CollatzConjecture.Row314Shared54Coupons.wallet24⟩
  | 1 => ⟨4147832438578,4947802324992,CollatzConjecture.Row314Shared54Coupons.wallet41⟩
  | 2 => ⟨6246272818,14495514624,CollatzConjecture.Row314Shared54Coupons.wallet37⟩
  | 3 => ⟨498520882,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet8⟩
  | 4 => ⟨372019762,1207959552,CollatzConjecture.Row314Shared54Coupons.wallet7⟩
  | 5 => ⟨290319321394,309237645312,CollatzConjecture.Row314Shared54Coupons.wallet27⟩
  | 6 => ⟨1627863346,2415919104,CollatzConjecture.Row314Shared54Coupons.wallet12⟩
  | 7 => ⟨2600556850,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet31⟩
  | 8 => ⟨454445362,603979776,CollatzConjecture.Row314Shared54Coupons.wallet0⟩
  | 9 => ⟨100590856498,309237645312,CollatzConjecture.Row314Shared54Coupons.wallet14⟩
  | 10 => ⟨161613874,301989888,CollatzConjecture.Row314Shared54Coupons.wallet28⟩
  | 11 => ⟨1843185970,9663676416,CollatzConjecture.Row314Shared54Coupons.wallet26⟩
  | 12 => ⟨1414434610,14495514624,CollatzConjecture.Row314Shared54Coupons.wallet22⟩
  | 13 => ⟨37674436402,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet3⟩
  | 14 => ⟨3999368242,4831838208,CollatzConjecture.Row314Shared54Coupons.wallet10⟩
  | 15 => ⟨16391605042,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet23⟩
  | 16 => ⟨63657547570,154618822656,CollatzConjecture.Row314Shared54Coupons.wallet29⟩
  | 17 => ⟨975999538,1207959552,CollatzConjecture.Row314Shared54Coupons.wallet35⟩
  | 18 => ⟨825412402,1207959552,CollatzConjecture.Row314Shared54Coupons.wallet33⟩
  | 19 => ⟨1460530,603979776,CollatzConjecture.Row314Shared54Coupons.wallet5⟩
  | 20 => ⟨11078111026,14495514624,CollatzConjecture.Row314Shared54Coupons.wallet20⟩
  | 21 => ⟨33142546738,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet18⟩
  | 22 => ⟨81030578482,154618822656,CollatzConjecture.Row314Shared54Coupons.wallet19⟩
  | 23 => ⟨11485200178,19327352832,CollatzConjecture.Row314Shared54Coupons.wallet2⟩
  | 24 => ⟨363824434,603979776,CollatzConjecture.Row314Shared54Coupons.wallet36⟩
  | 25 => ⟨674009650,1207959552,CollatzConjecture.Row314Shared54Coupons.wallet13⟩
  | 26 => ⟨578518066,1207959552,CollatzConjecture.Row314Shared54Coupons.wallet44⟩
  | 27 => ⟨1493970994,4831838208,CollatzConjecture.Row314Shared54Coupons.wallet9⟩
  | 28 => ⟨76687321906,77309411328,CollatzConjecture.Row314Shared54Coupons.wallet47⟩
  | 29 => ⟨18347083570,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet38⟩
  | 30 => ⟨127701418546,309237645312,CollatzConjecture.Row314Shared54Coupons.wallet30⟩
  | 31 => ⟨19517672242,77309411328,CollatzConjecture.Row314Shared54Coupons.wallet25⟩
  | 32 => ⟨96301573426,154618822656,CollatzConjecture.Row314Shared54Coupons.wallet43⟩
  | 33 => ⟨179519390002,463856467968,CollatzConjecture.Row314Shared54Coupons.wallet16⟩
  | 34 => ⟨145252638056242,237494511599616,CollatzConjecture.Row314Shared54Coupons.wallet34⟩
  | 35 => ⟨28965468466,77309411328,CollatzConjecture.Row314Shared54Coupons.wallet21⟩
  | 36 => ⟨589262690098,927712935936,CollatzConjecture.Row314Shared54Coupons.wallet11⟩
  | 37 => ⟨13894730290,38654705664,CollatzConjecture.Row314Shared54Coupons.wallet40⟩
  | 38 => ⟨9137372451634,11132555231232,CollatzConjecture.Row314Shared54Coupons.wallet4⟩
  | 39 => ⟨594635820850,927712935936,CollatzConjecture.Row314Shared54Coupons.wallet45⟩
  | 40 => ⟨222758829874,309237645312,CollatzConjecture.Row314Shared54Coupons.wallet1⟩
  | 41 => ⟨285398175538,927712935936,CollatzConjecture.Row314Shared54Coupons.wallet46⟩
  | _ => ⟨314384785714,927712935936,CollatzConjecture.Row314Shared54Coupons.wallet32⟩

theorem original (i j : Nat) :
    Row314RunOneSourceOriginal.stock ((book i).base+(book i).step*j) = (book i).base+(book i).step*j :=
  (book i).original j

#print axioms original
end CollatzConjecture.Row314Exact30Direct4281Wallets
