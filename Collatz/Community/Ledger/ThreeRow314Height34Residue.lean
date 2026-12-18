import Collatz.Community.Ledger.ThreeRow314Height38Residue

/-! # Row 314 at the residue rank: the odd cofactors of heights 32 and 34

Same setting and checker as `ThreeRow314Height38Residue`: row-314 parent `b = 82 + 288h` with
`46 + 162h = 2^a n`, same-caller `TriplingAgreementBelowWith residueRank P b`, helpers priced by
`tariff` against the caller floor `243 b`. At heights 32 and 34 the odd cofactors split into 30
classes each, of dyadic depth `t ≤ 16`. Coverage is checked as a binary tree (`covT`): a node
`(t, r)` is a table class or both its children `(t+1, r)` and `(t+1, r + 2^t·81)` are covered,
starting from the root class `n ≡ r1 (mod 162)` forced by the equation and oddness.

Exports `q314_h32_odd_residue` and `q314_h34_odd_residue`. An even cofactor at height 32 or 34
moves the source to height 33 or 35, which is not covered here, so these do not chain upward
by themselves.

Status at `residueRank` (computed, not in Lean): heights 33, 35 and 37 are open. At `a = 37` the
same search leaves exactly two classes open down to dyadic depth 22, each with an exhausted
search graph of under 100 nodes. At `a = 33` and `a = 35` the open part at depth 18 is 2.3% and
0.75% of the odd cofactors (2999 and 982 classes); it shrinks by a factor of about 0.7 to 0.8 per
level while the number of open classes grows. Heights 28..31 are open at depth 18 (open part
0.3% to 8.9%), and heights `a ≤ 27` were not searched past depth 6.

Connection to Collatz: `TriplingNineStackedThree.residue_agreement` derives every tripling
comparison, and through the accepted Three reduction `noDivergentOrbit` and
`noNontrivialCycle`, from the three bottom callbacks at `residueRank`. This file adds the exact
odd heights 32 and 34 of the row-314 callback at that rank to `q314_from38_residue` and
`q314_h36_odd_residue`. Row 314 at heights 33, 35, 37 and `a ≤ 31`, and the row-224 and row-303
callbacks at this rank, remain open, so neither `noDivergentOrbit` nor `noNontrivialCycle` is
proved here. -/

namespace CollatzConjecture.ThreeRow314Height34Residue
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeRow314Height38Residue

/-- Tree coverage: `(t, r)` is a table class, or both children are covered (fuel `f`). -/
def covT (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : ℕ → ℕ → ℕ → Bool
  | 0, t, r => tab.any (fun e => e.1 == t && e.2.1 == r)
  | f+1, t, r => tab.any (fun e => e.1 == t && e.2.1 == r) ||
      (covT tab f (t+1) r && covT tab f (t+1) (r + 2^t*81))

theorem covT_sound (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) :
    ∀ f t r n, covT tab f t r = true → n % (2^t*81) = r →
      ∃ e ∈ tab, n % (2^e.1*81) = e.2.1 := by
  intro f
  induction f with
  | zero =>
    intro t r n hc hr
    simp only [covT, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, he, h1, h2⟩ := hc
    exact ⟨e, he, by rw [h1, h2]; exact hr⟩
  | succ f ih =>
    intro t r n hc hr
    simp only [covT, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨e, he, h1, h2⟩ | ⟨hl, hu⟩
    · exact ⟨e, he, by rw [h1, h2]; exact hr⟩
    · have hM : 0 < 2^t*81 := by positivity
      have key : n % (2^(t+1)*81) = r ∨ n % (2^(t+1)*81) = r + 2^t*81 := by
        rw [show 2^(t+1)*81 = 2^t*81*2 by ring]
        have h1 : n % (2^t*81*2) % (2^t*81) = n % (2^t*81) :=
          Nat.mod_mod_of_dvd n (dvd_mul_right _ _)
        have h2 := Nat.mod_lt n (show 0 < 2^t*81*2 by positivity)
        have h3 := Nat.div_add_mod (n % (2^t*81*2)) (2^t*81)
        have h4 : n % (2^t*81*2) / (2^t*81) < 2 := Nat.div_lt_of_lt_mul h2
        rw [h1, hr] at h3
        generalize n % (2^t*81*2) / (2^t*81) = q at h3 h4
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
        · left; omega
        · right; omega
      rcases key with k | k
      · exact ih _ _ n hl k
      · exact ih _ _ n hu k

def tab32 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (3,115,[(493921239220,35,4),(878082203179,39,2),(493921239058,35,4),(2500476272731,31,8)]),
  (3,439,[(942745294612,34,4),(1636710580,28,2)]),
  (4,601,[(6883400920123,39,3),(7743826035019,36,5),(322659418123,33,4),(2581275344914,36,4),(13067706433627,32,8)]),
  (4,1249,[(19073472543307,41,2),(502913823796,31,5),(223517254996,33,3)]),
  (5,925,[(11918534247019,37,5),(10056263270923,32,8),(7062835097044,41,2)]),
  (5,2221,[(21463025320468,35,6),(9539122364434,37,4),(48291806969947,33,8)]),
  (6,1573,[(422248968532,34,4),(7422345163,25,6),(6755983556626,38,4),(34202166755419,34,8)]),
  (6,4165,[(71554155147316,40,4)]),
  (7,2869,[(12322261172404,39,4),(684570063700,38,2)]),
  (7,8053,[(8646842908747,37,4),(30744330313492,42,2),(34587371634706,39,4),(175098568900699,35,8)]),
  (8,5461,[(83394902768203,45,2),(23454816403474,40,4),(118740008042587,36,8)]),
  (8,15829,[(67985037328564,40,4),(3776946516820,39,2)]),
  (9,10645,[(45719926866100,41,4),(2539995935572,40,2)]),
  (9,31381,[(479219088767563,46,2),(134780368715794,41,4),(682325616623707,37,8)]),
  (10,21013,[(320889414367819,47,2),(90250147790866,42,4),(456891373191259,38,8)]),
  (10,62485,[(268371031490740,42,4),(14909501748052,41,2)]),
  (11,41749,[(637548763167307,48,2),(179310589640722,43,4),(907759860056155,39,8)]),
  (11,124693,[(535552357040308,43,4),(29752908723028,42,2)]),
  (12,277,[(4230065568331,49,2),(1189705941010,44,4),(6022886326363,40,8)]),
  (12,166165,[(713673240740020,44,4),(39648513373012,43,2)]),
  (13,83221,[(1270867460766283,50,2),(357431473340434,45,4),(1809496833785947,41,8)]),
  (13,414997,[(1782398542938292,45,4),(99022141272916,44,2)]),
  (14,580885,[(2494882077737140,46,4),(138604559872852,45,2)]),
  (14,1244437,[(19003790993537611,51,2),(5344816216932370,46,4),(27058132098220123,42,8)]),
  (15,249109,[(3804142251162187,52,2),(1069915008139282,47,4),(5416444728705115,43,8)]),
  (15,1576213,[(6769783286530228,47,4),(376099071472468,46,2)]),
  (16,912661,[(3919849147334836,48,4),(217769397072724,47,2),(17879979092004955,28,18),(18836521183346779,36,13),(15893314748448859,31,16),(16972011403739092,20,23)]),
  (16,2239765,[(9619717425725620,48,4),(534428745872212,47,2)]),
  (16,3566869,[(54469638059080267,53,2),(5106528568038034,48,3),(11055025057431538,19,22),(66330150344589268,20,23)]),
  (16,4893973,[(74735836382247499,53,2),(21019453982507026,48,4),(106410985786441819,44,8)])]
theorem tab32_ok : tab32.all (fun e => check 32 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab32_cov : covT tab32 16 1 115 = true := by
  decide +kernel

def tab34 : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (3,49,[(841813590196,37,4),(1496557493803,41,2),(841813590034,37,4),(4261681299547,33,8)]),
  (3,373,[(712010121940,37,2),(89001264916,34,2)]),
  (4,211,[(14499809592148,40,4),(6444359818795,42,2),(3624952397842,38,4),(18351321514075,34,8)]),
  (4,859,[(44272522887499,38,5),(922344222772,34,4),(230586056020,32,4)]),
  (5,1183,[(60971355734347,39,5),(36131173768891,43,2),(133970264020,27,7)]),
  (5,2479,[(127766687121739,39,5),(42588895707154,39,4),(215606284517467,35,8)]),
  (6,535,[(4595614979860,39,4),(7978498228,33,2)]),
  (6,3127,[(34974902836,31,3),(16599416788,22,8),(53721450938386,40,4),(271964845375579,36,8)]),
  (7,1831,[(125825361904468,43,4),(31456340446996,41,4),(31456340475922,41,4),(159247723659355,37,8)]),
  (7,7015,[(120516782325940,41,4),(6695376794452,40,2)]),
  (8,4423,[(75986561401012,42,4),(4221475631956,41,2)]),
  (8,14791,[(762322335301963,42,5),(254107445100562,42,4),(1286418940821595,38,8)]),
  (9,9607,[(495141009752395,43,5),(165047003250706,43,4),(835550453956699,39,8)]),
  (9,30343,[(521288770650292,43,4),(28960487256916,42,2)]),
  (10,19975,[(1029503660851531,44,5),(343167886950418,44,4),(1737287427686491,40,8)]),
  (10,61447,[(4222605686997844,46,4),(2319546580948,32,6)]),
  (11,82183,[(4235679567446347,45,5),(1411893189148690,45,4),(7147709270065243,41,8)]),
  (11,165127,[(2836860258746548,45,4),(157603347706708,44,2)]),
  (12,123655,[(2124376723947700,46,4),(118020929106772,45,2)]),
  (12,289543,[(14922932589429067,46,5),(4974310863142930,46,4),(25182448744661083,42,8)]),
  (13,206599,[(14197375174181716,49,4),(7798851108820,35,6)]),
  (13,538375,[(27747636215808331,47,5),(9249212071936018,47,4),(46824136114176091,43,8)]),
  (14,40711,[(2797638617400148,50,4),(1536788791252,36,6)]),
  (14,704263,[(36297438633394507,48,5),(12099146211131410,48,4),(61251927693852763,44,8)]),
  (15,372487,[(25597111730963284,51,4),(14060913426388,37,6)]),
  (15,1699591,[(87596253138911563,49,5),(29198751046303762,49,4),(147818677171912795,45,8)]),
  (16,1036039,[(71196057958089556,52,4),(1112438405594836,46,4),(9633185664073714,19,23),(57799113984442324,20,24)]),
  (16,2363143,[(162393950412342100,52,4),(89205661237204,38,6)]),
  (16,3690247,[(190193882149945387,50,5),(115803861078933451,16,26),(260558687427600331,14,28),(205873530806992852,20,24)]),
  (16,5017351,[(258592301490635083,50,5),(86197433830211602,50,4),(436374508765446235,46,8)])]
theorem tab34_ok : tab34.all (fun e => check 34 e.1 e.2.1 e.2.2) = true := by
  decide +kernel
theorem tab34_cov : covT tab34 16 1 49 = true := by
  decide +kernel

section Heights
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- One table at one height with tree coverage below the root class `n ≡ r1 (mod 162)`. -/
theorem tree_sound (a tmax r1 : ℕ) (tab : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (hok : tab.all (fun e => check a e.1 e.2.1 e.2.2) = true)
    (hcov : covT tab tmax 1 r1 = true) (hroot : covers a 1 [(1, r1, [])] = true) (ha : 1 ≤ a)
    (h n : ℕ) (hn : n % 2 = 1) (hh : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  obtain ⟨e0, he0, hr0⟩ := covers_sound a 1 [(1, r1, [])] hroot le_rfl ha h n hn hh
  simp only [List.mem_singleton] at he0
  subst he0
  obtain ⟨e, he, hr⟩ := covT_sound tab tmax 1 r1 n hcov hr0
  have hc : check a e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp hok e he
  have hm : n = e.2.1 + 2^e.1*81*(n / (2^e.1*81)) := by
    have := Nat.mod_add_div n (2^e.1*81); rw [hr] at this; omega
  exact class_sound hp a e.1 e.2.1 e.2.2 hc h n _ hh hm below

/-- **Row 314 at the residue rank, height 32, odd cofactor.** -/
theorem q314_h32_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^32*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  tree_sound hp 32 16 115 tab32 tab32_ok tab32_cov (by decide +kernel) (by norm_num)
    h n hn equation below

/-- **Row 314 at the residue rank, height 34, odd cofactor.** -/
theorem q314_h34_odd_residue (h n : ℕ) (hn : n % 2 = 1) (equation : 46 + 162*h = 2^34*n)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  tree_sound hp 34 16 49 tab34 tab34_ok tab34_cov (by decide +kernel) (by norm_num)
    h n hn equation below

end Heights

#print axioms q314_h32_odd_residue
#print axioms q314_h34_odd_residue

end CollatzConjecture.ThreeRow314Height34Residue
