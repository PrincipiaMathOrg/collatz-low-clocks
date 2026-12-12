import Collatz.Community.Ledger.MixedBundleTrajectory
namespace CollatzConjecture.OneBottomTransport
open Function
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000

def d (q : ℕ) := 298+3456*q
def G (q : ℕ) := 407764+4718592*q

theorem lower (q : ℕ) : shortcutStep^[2] (d q)=shortcutStep^[14] (G q) := by
  rw [show d q=298+2^2*(864*q) by unfold d;omega,
    show G q=407764+2^14*(288*q) by unfold G;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[2] 298=224 by decide,show shortcutStep^[14] 407764=224 by decide,
    show shortcutSlope 2 298=3 by decide,show shortcutSlope 14 407764=9 by decide]
  omega

def check (h r : ℕ) : Bool :=
  decide (shortcutStep^[7+h] (9*d r-1)=shortcutStep^[19+h] (9*G r-1) ∧
    3*shortcutSlope (7+h) (9*d r-1)=shortcutSlope (19+h) (9*G r-1))

theorem upper (h r k : ℕ) (ok : check h r=true) :
    let q:=r+2^h*k
    shortcutStep^[7+h] (9*d q-1)=shortcutStep^[19+h] (9*G q-1) := by
  obtain ⟨endpt,slope⟩:=of_decide_eq_true ok
  dsimp only
  have lo : 9*d (r+2^h*k)-1=(9*d r-1)+2^(7+h)*(243*k) := by
    unfold d;rw [pow_add]
    have f : (2:ℕ)^7*2^h*(243*k)=31104*(2^h*k) := by ring
    rw [f];omega
  have hi : 9*G (r+2^h*k)-1=(9*G r-1)+2^(19+h)*(81*k) := by
    unfold G;rw [pow_add]
    have f : (2:ℕ)^19*2^h*(81*k)=42467328*(2^h*k) := by ring
    rw [f];omega
  rw [lo,hi,shortcutIterate_add_pow,shortcutIterate_add_pow,endpt,←slope];ring

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem comparison {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {h r q : ℕ} (ok : check h r=true) (phase : q%2^h=r) :
    (P (d q) ↔ P (9*d q-1)) ↔ (P (G q) ↔ P (9*G q-1)) := by
  have form : q=r+2^h*(q/2^h) := by rw [←phase,Nat.mod_add_div]
  have e:=upper h r (q/2^h) ok
  dsimp only at e;rw [←form] at e
  have ld:=label inv 2 (d q);rw [lower] at ld
  have left:=ld.trans (label inv 14 (G q)).symm
  have ud:=label inv (7+h) (9*d q-1);rw [e] at ud
  have right:=ud.trans (label inv (19+h) (9*G q-1)).symm
  exact ⟨fun p=>left.symm.trans (p.trans right),fun p=>left.trans (p.trans right.symm)⟩

def residues : List ℕ := [96,159,187,220,416,423,442,456,470,580,596,608,
  699,709,786,827,928,956,1036,1083,1120,1211,1440,1447,
  1592,1595,1632,1684,1723,1851,1903,1980,2011,2043,2107,2144,
  2235,2508,2600,2656,2708,2747,2875,2925,2959,2976,3004,3008,
  3035,3084,3131,3168,3208,3259,3624,3640,3643,3680,3771,3899,
  3951,3983,4130,4192,4283,4316,4326,4512,4519,4552,4704,4795,
  4923,5007,5024,5215,5216,5307,5324,5570,5691,5696,5728,5807,
  5819,5837,5947,5996,5999,6012,6076,6107,6144,6203,6240,6331,
  6485,6696,6740,6752,6804,6816,6843,6968,6971,7072,7207,7264,
  7355,7372,7388,7591,7739,7776,7867,7995,8027,8047,8060,8079,
  8187,8192,8288,8351,8379,8412,8495,8608,8615,8648,8662,8800,
  8891,9019,9069,9120,9148,9179,9205,9228,9275,9312,9403,9436,
  9580,9632,9639,9768,9784,9787,9824,9876,9915,10043,10095,10172,
  10203,10256,10299,10336,10427,10700,10791,10792,10848,10900,10939,11067,
  11117,11168,11189,11200,11227,11360,11413,11451,11816,11835,11839,11872,
  11924,11963,12091,12143,12150,12175,12384,12475,12508,12704,12711,12744,
  12896,12987,13115,13199,13216,13248,13408,13499,13516,13883,13920,13999,
  14011,14139,14191,14204,14268,14299,14336,14395,14432,14523,14677,14682,
  14888,14900,14932,14944,14996,15035,15160,15163,15264,15304,15456,15547,
  15580,15776,15931,15932,15968,16047,16059,16187,16239,16271,16345,16379]

theorem count : residues.toFinset.card=240 ∧ ∀ r∈residues, r<16384 := by decide +kernel
private theorem checks0 : ([96,159,187,220,416,423,442,456,470,580,596,608] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks1 : ([699,709,786,827,928,956,1036,1083,1120,1211,1440,1447] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks2 : ([1592,1595,1632,1684,1723,1851,1903,1980,2011,2043,2107,2144] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks3 : ([2235,2508,2600,2656,2708,2747,2875,2925,2959,2976,3004,3008] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks4 : ([3035,3084,3131,3168,3208,3259,3624,3640,3643,3680,3771,3899] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks5 : ([3951,3983,4130,4192,4283,4316,4326,4512,4519,4552,4704,4795] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks6 : ([4923,5007,5024,5215,5216,5307,5324,5570,5691,5696,5728,5807] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks7 : ([5819,5837,5947,5996,5999,6012,6076,6107,6144,6203,6240,6331] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks8 : ([6485,6696,6740,6752,6804,6816,6843,6968,6971,7072,7207,7264] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks9 : ([7355,7372,7388,7591,7739,7776,7867,7995,8027,8047,8060,8079] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks10 : ([8187,8192,8288,8351,8379,8412,8495,8608,8615,8648,8662,8800] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks11 : ([8891,9019,9069,9120,9148,9179,9205,9228,9275,9312,9403,9436] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks12 : ([9580,9632,9639,9768,9784,9787,9824,9876,9915,10043,10095,10172] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks13 : ([10203,10256,10299,10336,10427,10700,10791,10792,10848,10900,10939,11067] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks14 : ([11117,11168,11189,11200,11227,11360,11413,11451,11816,11835,11839,11872] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks15 : ([11924,11963,12091,12143,12150,12175,12384,12475,12508,12704,12711,12744] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks16 : ([12896,12987,13115,13199,13216,13248,13408,13499,13516,13883,13920,13999] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks17 : ([14011,14139,14191,14204,14268,14299,14336,14395,14432,14523,14677,14682] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks18 : ([14888,14900,14932,14944,14996,15035,15160,15163,15264,15304,15456,15547] : List ℕ).all (check 14)=true := by decide +kernel
private theorem checks19 : ([15580,15776,15931,15932,15968,16047,16059,16187,16239,16271,16345,16379] : List ℕ).all (check 14)=true := by decide +kernel
private theorem verified (r : ℕ) (mem : r∈residues) : check 14 r=true := by
  have all : residues.all (check 14)=true := by
    change (([96,159,187,220,416,423,442,456,470,580,596,608] : List ℕ) ++ ([699,709,786,827,928,956,1036,1083,1120,1211,1440,1447] : List ℕ) ++ ([1592,1595,1632,1684,1723,1851,1903,1980,2011,2043,2107,2144] : List ℕ) ++ ([2235,2508,2600,2656,2708,2747,2875,2925,2959,2976,3004,3008] : List ℕ) ++ ([3035,3084,3131,3168,3208,3259,3624,3640,3643,3680,3771,3899] : List ℕ) ++ ([3951,3983,4130,4192,4283,4316,4326,4512,4519,4552,4704,4795] : List ℕ) ++ ([4923,5007,5024,5215,5216,5307,5324,5570,5691,5696,5728,5807] : List ℕ) ++ ([5819,5837,5947,5996,5999,6012,6076,6107,6144,6203,6240,6331] : List ℕ) ++ ([6485,6696,6740,6752,6804,6816,6843,6968,6971,7072,7207,7264] : List ℕ) ++ ([7355,7372,7388,7591,7739,7776,7867,7995,8027,8047,8060,8079] : List ℕ) ++ ([8187,8192,8288,8351,8379,8412,8495,8608,8615,8648,8662,8800] : List ℕ) ++ ([8891,9019,9069,9120,9148,9179,9205,9228,9275,9312,9403,9436] : List ℕ) ++ ([9580,9632,9639,9768,9784,9787,9824,9876,9915,10043,10095,10172] : List ℕ) ++ ([10203,10256,10299,10336,10427,10700,10791,10792,10848,10900,10939,11067] : List ℕ) ++ ([11117,11168,11189,11200,11227,11360,11413,11451,11816,11835,11839,11872] : List ℕ) ++ ([11924,11963,12091,12143,12150,12175,12384,12475,12508,12704,12711,12744] : List ℕ) ++ ([12896,12987,13115,13199,13216,13248,13408,13499,13516,13883,13920,13999] : List ℕ) ++ ([14011,14139,14191,14204,14268,14299,14336,14395,14432,14523,14677,14682] : List ℕ) ++ ([14888,14900,14932,14944,14996,15035,15160,15163,15264,15304,15456,15547] : List ℕ) ++ ([15580,15776,15931,15932,15968,16047,16059,16187,16239,16271,16345,16379] : List ℕ)).all (check 14)=true
    simp only [List.all_append,checks0,checks1,checks2,checks3,checks4,checks5,checks6,checks7,checks8,checks9,checks10,checks11,checks12,checks13,checks14,checks15,checks16,checks17,checks18,checks19,Bool.and_self]
  exact List.all_eq_true.mp all r mem

def hit (q : ℕ) : Prop := q%16384∈residues ∨ q%131072=87381

theorem transport {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {q : ℕ} (ok : hit q) :
    (P (d q) ↔ P (9*d q-1)) ↔ (P (G q) ↔ P (9*G q-1)) := by
  rcases ok with first|named
  · exact comparison (h:=14) inv (verified _ first) rfl
  · exact comparison (h:=17) inv (by decide +kernel : check 17 87381=true) named

#print axioms count
#print axioms upper
#print axioms transport
end CollatzConjecture.OneBottomTransport
