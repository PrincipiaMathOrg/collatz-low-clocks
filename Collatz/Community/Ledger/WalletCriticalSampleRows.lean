import Collatz.Community.Ledger.WalletCriticalSampleCheck
namespace CollatzConjecture.WalletCriticalSampleRows
open WalletCriticalSampleCheck
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def r29g0 : List Sheet := [
⟨11,95,9236,119,115,6,179,true⟩,
⟨37890,110,17981,134,121,5,189,false⟩,
⟨49617,111,24744,135,130,0,172,false⟩,
⟨15177,112,43229,136,124,6,221,true⟩,
⟨6944,114,41676,138,135,1,196,true⟩,
⟨15385,115,55444,139,121,10,213,false⟩,
⟨1810,116,43229,140,139,1,210,true⟩,
⟨3023,116,51673,140,129,7,187,false⟩]
theorem r29g0_ok : r29g0.all (certified .r29)=true:=by decide +kernel
def r29g1 : List Sheet := [
⟨9703,116,29111,140,136,1,206,false⟩,
⟨7099,117,11721,141,133,3,204,false⟩,
⟨7569,117,8515,141,134,2,201,true⟩,
⟨9181,117,11721,141,131,4,206,false⟩,
⟨48848,117,11721,141,127,5,210,false⟩,
⟨15515,118,15726,142,119,12,221,false⟩,
⟨535,119,43229,143,139,4,213,true⟩,
⟨11284,119,28565,143,134,4,249,true⟩]
theorem r29g1_ok : r29g1.all (certified .r29)=true:=by decide +kernel
def r29g2 : List Sheet := [
⟨19259,119,43328,143,137,2,242,true⟩,
⟨20770,119,5189,143,137,0,223,true⟩,
⟨32231,119,31029,143,112,17,230,false⟩,
⟨763,120,52259,144,135,7,261,true⟩,
⟨22310,120,704,144,116,12,250,true⟩,
⟨29817,120,28302,144,132,5,222,true⟩,
⟨10164,121,1903,145,137,1,241,true⟩,
⟨17935,121,40374,145,139,2,226,false⟩]
theorem r29g2_ok : r29g2.all (certified .r29)=true:=by decide +kernel
def r29g3 : List Sheet := [
⟨35606,121,18045,145,121,12,208,true⟩,
⟨53206,121,47940,145,125,10,245,false⟩,
⟨77,122,20152,146,150,0,169,false⟩,
⟨1004,122,8052,146,145,0,225,true⟩,
⟨1077,122,34469,146,147,0,187,false⟩,
⟨4617,122,55409,146,144,1,224,false⟩,
⟨28384,122,31936,146,139,2,252,true⟩,
⟨39744,122,9428,146,132,5,235,true⟩]
theorem r29g3_ok : r29g3.all (certified .r29)=true:=by decide +kernel
def r29g4 : List Sheet := [
⟨6,123,35430,147,152,2,180,false⟩,
⟨445,123,845,147,136,5,227,true⟩,
⟨2456,123,43229,147,144,2,212,true⟩,
⟨3800,123,43229,147,137,6,219,true⟩,
⟨4239,123,15281,147,129,10,181,true⟩,
⟨5275,123,45076,147,135,7,248,false⟩,
⟨34433,123,34905,147,124,12,238,true⟩]
theorem r29g4_ok : r29g4.all (certified .r29)=true:=by decide +kernel
def r29 : List Sheet := r29g0 ++ r29g1 ++ r29g2 ++ r29g3 ++ r29g4
theorem r29_ok : r29.all (certified .r29)=true:=by simp [r29,List.all_append,r29g0_ok,r29g1_ok,r29g2_ok,r29g3_ok,r29g4_ok]
theorem r29_size : r29.length=39:=by decide +kernel
def r40g0 : List Sheet := [
⟨7541,105,30166,135,127,0,191,true⟩,
⟨2924,108,8773,138,128,1,169,false⟩,
⟨3630,110,7260,140,131,0,198,true⟩,
⟨52312,111,19615,141,128,1,205,true⟩,
⟨41727,113,37595,143,117,10,276,true⟩,
⟨9563,114,32276,144,131,3,239,false⟩,
⟨14876,114,42364,144,126,6,265,false⟩,
⟨6217,115,981,145,126,4,259,true⟩]
theorem r40g0_ok : r40g0.all (certified .r40)=true:=by decide +kernel
def r40g1 : List Sheet := [
⟨4476,116,11485,146,112,16,230,true⟩,
⟨20414,117,41385,147,119,12,191,true⟩,
⟨57321,117,34429,147,122,9,240,false⟩,
⟨7243,118,36672,148,134,4,210,true⟩,
⟨42327,118,47617,148,135,2,257,false⟩,
⟨499,119,4503,149,139,2,176,true⟩,
⟨19657,119,39307,149,140,0,240,true⟩,
⟨26380,119,4944,149,135,1,223,false⟩]
theorem r40g1_ok : r40g1.all (certified .r40)=true:=by decide +kernel
def r40g2 : List Sheet := [
⟨2432,120,9863,150,123,12,283,false⟩,
⟨5660,120,34429,150,122,13,243,false⟩,
⟨7961,120,942,150,129,5,253,false⟩,
⟨20889,120,41777,150,141,0,229,false⟩,
⟨730,121,45803,151,147,0,164,true⟩,
⟨435,122,5885,152,141,3,171,true⟩,
⟨4416,122,28302,152,132,8,230,true⟩,
⟨16329,122,19615,152,128,9,216,true⟩]
theorem r40g2_ok : r40g2.all (certified .r40)=true:=by decide +kernel
def r40g3 : List Sheet := [
⟨126,123,36653,153,148,2,247,true⟩,
⟨1575,123,3988,153,138,4,238,false⟩,
⟨20130,123,40265,153,144,0,256,true⟩,
⟨23853,123,11925,153,142,0,253,true⟩,
⟨39708,123,56541,153,134,6,268,true⟩,
⟨47424,123,23629,153,142,0,181,false⟩,
⟨53975,123,43229,153,130,8,232,true⟩,
⟨3246,124,5849,154,129,10,212,false⟩]
theorem r40g3_ok : r40g3.all (certified .r40)=true:=by decide +kernel
def r40g4 : List Sheet := [
⟨3266,124,24744,154,139,5,182,false⟩,
⟨15222,124,21672,154,135,6,265,false⟩,
⟨19292,124,765,154,133,4,221,false⟩,
⟨1215,125,10939,155,145,2,236,true⟩,
⟨9339,125,10505,155,142,2,258,true⟩,
⟨10245,125,38901,155,139,5,247,true⟩,
⟨14907,125,9428,155,138,4,238,true⟩,
⟨14913,125,35832,155,132,9,238,true⟩]
theorem r40g4_ok : r40g4.all (certified .r40)=true:=by decide +kernel
def r40 : List Sheet := r40g0 ++ r40g1 ++ r40g2 ++ r40g3 ++ r40g4
theorem r40_ok : r40.all (certified .r40)=true:=by simp [r40,List.all_append,r40g0_ok,r40g1_ok,r40g2_ok,r40g3_ok,r40g4_ok]
theorem r40_size : r40.length=40:=by decide +kernel
def k24g0 : List Sheet := [
⟨146,132,25341,174,142,11,302,true⟩,
⟨5572,133,1485,175,140,7,236,true⟩,
⟨22106,135,47211,177,145,7,222,true⟩,
⟨776,136,47805,178,135,17,268,true⟩,
⟨18019,136,51312,178,148,6,225,true⟩,
⟨19221,139,9116,181,150,5,244,true⟩,
⟨40532,139,30397,181,157,1,261,true⟩,
⟨37184,140,10598,182,136,14,234,true⟩]
theorem k24g0_ok : k24g0.all (certified .k24)=true:=by decide +kernel
def k24g1 : List Sheet := [
⟨11,141,39742,183,168,3,254,true⟩,
⟨948,141,401,183,136,15,254,false⟩,
⟨47520,143,20046,185,157,3,350,true⟩,
⟨15513,145,2068,187,151,7,304,true⟩,
⟨21094,145,39660,187,158,5,211,true⟩,
⟨78,146,36213,188,159,10,244,true⟩,
⟨12149,146,19724,188,135,20,310,true⟩,
⟨20059,146,34777,188,124,27,225,false⟩]
theorem k24g1_ok : k24g1.all (certified .k24)=true:=by decide +kernel
def k24g2 : List Sheet := [
⟨436,147,16769,189,158,9,283,false⟩,
⟨7949,147,2385,189,151,9,246,false⟩,
⟨93,148,34550,190,148,18,303,true⟩,
⟨31265,148,30080,190,141,17,232,true⟩,
⟨32729,148,30833,190,160,5,221,false⟩,
⟨109,149,5610,191,162,8,346,false⟩,
⟨53381,149,43328,191,137,20,290,true⟩,
⟨1557,150,11985,192,146,17,307,true⟩]
theorem k24g2_ok : k24g2.all (certified .k24)=true:=by decide +kernel
def k24g3 : List Sheet := [
⟨13167,150,40047,192,151,13,280,true⟩,
⟨13966,150,35832,192,146,16,261,true⟩,
⟨22406,150,14181,192,163,4,276,true⟩,
⟨79,151,12854,193,172,4,252,true⟩,
⟨7072,151,2829,193,157,8,268,true⟩,
⟨11818,151,23634,193,172,0,264,false⟩,
⟨28047,151,56861,193,153,12,262,true⟩,
⟨1085,152,17365,194,176,0,270,true⟩]
theorem k24g3_ok : k24g3.all (certified .k24)=true:=by decide +kernel
def k24g4 : List Sheet := [
⟨7095,152,8515,194,158,9,230,true⟩,
⟨8880,152,35519,194,174,0,346,true⟩,
⟨13242,152,17856,194,155,11,234,false⟩,
⟨28808,152,32407,194,169,2,316,true⟩,
⟨28853,152,58491,194,154,12,316,true⟩,
⟨43575,152,6891,194,163,4,315,false⟩,
⟨458,153,26797,195,144,22,291,false⟩,
⟨2137,153,57710,195,173,3,260,false⟩]
theorem k24g4_ok : k24g4.all (certified .k24)=true:=by decide +kernel
def k24 : List Sheet := k24g0 ++ k24g1 ++ k24g2 ++ k24g3 ++ k24g4
theorem k24_ok : k24.all (certified .k24)=true:=by simp [k24,List.all_append,k24g0_ok,k24g1_ok,k24g2_ok,k24g3_ok,k24g4_ok]
theorem k24_size : k24.length=40:=by decide +kernel
end CollatzConjecture.WalletCriticalSampleRows
