import Collatz.Community.Ledger.ThreeRow314Height41Classes

/-! # Row 224 at the original Three wallet, height 19, shell `V = 2`

Parent `B = 244 + 288k`, `56 + 72k = 2^19 n`, shell `v2(3^10 n + 1) = 2`. For a cofactor class
`n = r + 2^t·9·m`, `B = b0 + 2^(19+2+t)·9·m` with `b0 = 20 + 2^21 r`. Certificates are chains of
bought bottom helpers (checker `walk`/`okH`/`walk_sound` of `ThreeRow314Height41`), found by a
bidirectional search over the forced-affine graph; the class table covers the shell
(`cov`, a dyadic split tree from `n ≡ 19 (mod 72)`), both checked by `decide +kernel`.

Connection to Collatz: this is a partial step result, not a proof of the conjecture. Under the sparse Below it settles the callback `P B <-> P (9B-1)` for one case (row 224, height 19, shell `V = 2`) of the `noDivergentOrbit` / `noNontrivialCycle` chain; the other shells and heights remain separate files. -/

namespace CollatzConjecture.ThreeRow224J19V2
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height41

abbrev Tab := List (ℕ × ℕ × List (ℕ × ℕ × ℕ))

/-- Class check for row 224 at height `j`, cofactor `n ≡ r (mod 2^t·9)`. -/
def check (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  let b0 := 20 + 2^(j+2)*r
  cert.all (okH b0 (2^(j+2+t)*9)) &&
    decide (walk (arm b0 (j+2+t) 2) cert = some (arm (9*b0-1) (j+2+t) 4))

def inTab (tab : Tab) (t r : ℕ) : Bool := tab.any (fun e => e.1 == t && e.2.1 == r)

/-- Dyadic split tree: the class `r mod 2^t·9` is a table class or both halves are covered. -/
def cov (tab : Tab) : ℕ → ℕ → ℕ → Bool
  | 0, t, r => inTab tab t r
  | f+1, t, r => inTab tab t r || (cov tab f (t+1) r && cov tab f (t+1) (r + 2^t*9))

theorem mod_split (n M r : ℕ) (h : n % M = r) : n % (M*2) = r ∨ n % (M*2) = r + M := by
  rw [Nat.mod_mul, h]
  rcases Nat.mod_two_eq_zero_or_one (n / M) with h0 | h1
  · left; rw [h0]; ring
  · right; rw [h1]; ring

theorem cov_sound (tab : Tab) : ∀ f t r n, cov tab f t r = true → n % (2^t*9) = r →
    ∃ e ∈ tab, n % (2^e.1*9) = e.2.1 := by
  intro f
  induction f with
  | zero =>
    intro t r n hc hn
    simp only [cov, inTab, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, he, h1, h2⟩ := hc
    exact ⟨e, he, by rw [h1, h2]; exact hn⟩
  | succ f ih =>
    intro t r n hc hn
    simp only [cov, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨ha, hb⟩
    · simp only [inTab, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, he, h1, h2⟩ := hc
      exact ⟨e, he, by rw [h1, h2]; exact hn⟩
    · have e2 : 2^(t+1)*9 = (2^t*9)*2 := by ring
      rcases mod_split n (2^t*9) r hn with h0 | h1
      · exact ih (t+1) r n ha (by rw [e2]; exact h0)
      · exact ih (t+1) (r + 2^t*9) n hb (by rw [e2]; exact h1)

theorem res19 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 8 = 4) :
    n % (2^3*9) = 19 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 8 = 3 := by clear hh; omega
  rw [show (2:ℕ)^3*9 = 72 by norm_num]; clear hh hV; omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Soundness of one checked row-224 class.** -/
theorem class_sound (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check j t r cert = true)
    (k n m : ℕ) (hh : 56 + 72*k = 2^j*n) (hm : n = r + 2^t*9*m)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hall, hw⟩ := hc
  set b0 := 20 + 2^(j+2)*r with hb0
  have hb : 244 + 288*k = b0 + 2^(j+2+t)*9*m := by
    have h1 : 2^(j+2)*n = 4*(2^j*n) := by ring
    have h2 : 2^(j+2)*n = 2^(j+2)*r + 2^(j+2+t)*9*m := by rw [hm]; ring
    omega
  have hB : Bottom (b0 + 2^(j+2+t)*9*m) := by rw [← hb]; unfold Bottom; omega
  rw [hb] at below ⊢
  have lo : P (b0 + 2^(j+2+t)*9*m) ↔ P ((arm b0 (j+2+t) 2).1 + 3^(arm b0 (j+2+t) 2).2*m) := by
    rw [show b0 + 2^(j+2+t)*9*m = b0 + 2^(j+2+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(j+2+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (j+2+t) 4).1 + 3^(arm (9*b0-1) (j+2+t) 4).2*m) := by
    have : 9*(b0 + 2^(j+2+t)*9*m) - 1 = (9*b0 - 1) + 2^(j+2+t)*3^4*m := by
      have : 9*(2^(j+2+t)*9*m) = 2^(j+2+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_sound hp b0 _ m hB below cert _ _ hall hw

def tab0 : Tab := [
(6,19,[(124660,6,10),(11207179,22,4),(933931,20,3),(7471531,23,3),(332443,9,9),(16810930,21,5),(4202731,19,5),(933940,20,3),(9962452,25,2),(14184820,16,8),(9962443,25,2),(1400779,19,4),(311284,20,2),(39845899,27,2)]),
(6,307,[(2014228,6,10),(80478226,24,2),(407421019,20,6),(643825675,27,2)]),
(6,379,[(596115595,25,3),(794820619,27,2)]),
(7,91,[(190840843,28,2)]),
(7,523,[(274202740,26,2),(411304267,25,3),(925434667,23,5),(92647963,7,13),(925434676,23,5),(925434802,23,5),(137101330,25,2),(694075483,21,6),(1096810507,28,2)]),
(7,1099,[(1728577675,26,3),(2304770059,28,2)]),
(8,163,[(170918002,28,2),(288424180,24,5),(42729490,26,2),(216318043,22,6),(341835787,29,2)]),
(8,235,[(46202923,24,3),(123207796,27,2),(7309396,15,7),(123206932,27,2),(17326036,21,4),(61603858,26,2),(311869531,22,6),(492830731,29,2)]),
(8,451,[(472907890,28,2),(757507060,16,10),(798032116,24,5),(118226962,26,2),(598523995,22,6),(945815563,29,2)]),
(8,739,[(581173012,26,3),(1549795339,29,2)]),
(8,1387,[(102260692,21,4),(363593746,26,2),(1840693339,22,6),(2908749835,29,2)]),
(8,1963,[(3087532171,27,3),(4116709387,29,2)]),
(9,667,[(786825451,26,4),(786825460,26,4),(1327768498,22,7),(262275211,26,3),(140038066,14,10),(1398800395,30,2)]),
(9,811,[(159449131,25,3),(425197684,28,2),(59793355,22,4),(13287412,23,2),(1700790283,30,2)]),
(9,1315,[(327214027,19,7),(1551236914,26,4),(43089931,24,2),(517079611,26,3),(344719378,27,2),(1745141851,23,6),(2757754891,30,2)]),
(9,1603,[(2521301131,28,3),(1418231899,24,5),(1514488843,13,12),(2521301140,28,3),(354557899,22,5),(472743892,24,4),(3361734667,30,2)]),
(9,1891,[(557678674,24,4),(251238772,7,14),(529359067,16,9),(371785771,25,3),(991428724,28,2),(61964299,24,2),(743571595,26,3),(1487142676,27,3),(3965714443,30,2)]),
(9,2179,[(2284847218,29,2),(3855679732,25,5),(571211794,27,2),(2891759707,23,6),(4569694219,30,2)]),
(9,3115,[(1224867700,26,3),(2449735444,27,3),(6532628491,30,2)]),
(9,3907,[(4096786546,29,2),(3072589588,27,3),(8193572875,30,2)]),
(9,4195,[(6598164619,28,3),(8797552651,30,2)]),
(9,4483,[(4700766322,29,2),(7932543220,25,5),(2974703563,22,6),(2974703572,22,6),(9401532427,30,2)]),
(10,2971,[(58478194,10,11),(2336489524,28,3),(584122132,26,3),(6230638603,31,2)]),
(10,3331,[(1180153387,11,13),(3929407732,27,4),(2619605044,28,3),(6985613323,31,2)]),
(10,3619,[(3602092267,22,7),(427396690,11,12),(1282190068,11,13),(5769855307,10,15),(2846097586,28,3),(3794796820,30,2),(474349771,27,2),(948699154,28,2),(4802789467,24,6),(7589593099,31,2)]),
(10,4123,[(6484918411,29,3),(405307252,25,3),(8646557707,31,2)]),
(10,6427,[(7581597931,27,4),(2698723090,16,10),(10108797211,29,3),(2881888372,5,17),(8529297652,24,6),(1263599380,26,3),(13478395915,31,2)]),
(10,7939,[(2812740139,11,13),(9365225716,27,4),(2081161234,28,2),(10535878747,24,6),(16649289739,31,2)]),
(10,8227,[(8626634866,30,2),(7278723163,25,5),(17253269515,31,2)]),
(10,8731,[(10299506923,27,4),(10299506932,27,4),(17380418482,23,7),(3433169035,27,3),(1833090994,15,10),(1716584212,26,3),(18310234123,31,2)]),
(11,1819,[(2861039755,30,3),(402333643,24,5),(3814719499,32,2)]),
(11,5635,[(5908725874,31,2),(9970974964,27,5),(1477181458,29,2),(7478231131,25,6),(11817451531,32,2)]),
(11,7579,[(14321036116,16,12),(1193419675,14,11),(10058121307,25,6),(1986789394,29,2),(1490091796,27,3),(15894315019,32,2)]),
(11,11035,[(5491722322,22,7),(1099584658,7,15),(19526123764,27,5),(21966889906,24,7),(4339138699,28,3),(2316820402,16,10),(23142072331,32,2)]),
(11,14851,[(15572402290,31,2),(26278428916,27,5),(11679301684,29,3),(31144804363,32,2)]),
(12,10243,[(4531175515,26,5),(12083134708,29,4),(2685141010,30,2),(13593526363,26,6),(21481127947,33,2)]),
(12,16795,[(19812188395,29,4),(17610834034,32,2),(22288711771,26,6),(4402708498,30,2),(3302031124,28,3),(35221667851,33,2)]),
(12,28675,[(30067916914,32,2),(50739609844,28,5),(22550937652,30,3),(60135833611,33,2)]),
(12,35227,[(13851820171,29,3),(1154318347,27,2),(73876373515,33,2)]),
(13,1027,[(1076887666,33,2),(1817247988,29,5),(807665716,31,3),(2153775115,34,2)]),
(13,37891,[(16761765979,27,5),(44698042612,30,4),(9932898322,31,2),(50285297755,27,6),(79463186443,34,2)]),
(14,19459,[(20404240498,34,2),(34432155892,30,5),(15303180340,32,3),(30606360562,33,3),(3447103474,14,13)]),
(14,56323,[(24915492955,28,5),(66441314548,31,4),(14764736530,32,2),(74746478683,28,6),(118117892107,35,2)]),
(14,130051,[(136368357490,34,2),(230121603316,30,5),(102276268084,32,3),(272736714763,35,2)]),
(15,93187,[(109927858546,32,4),(13740982354,29,4),(3053551636,30,2),(25474996,12,9),(78259188043,22,10),(123668840404,29,6),(62678043595,9,18),(16507797490,15,13)]),
(16,240643,[(239518716274,28,7),(296036011,12,11),(189249355828,34,3),(504664948747,37,2)]),
(16,535555,[(533052887410,28,7),(17549066260,31,2),(146407348,13,9),(710737182811,30,6),(1123140239371,37,2)])]

omit hp in
theorem tab0_ok : tab0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

def table : Tab := tab0

omit hp in
theorem table_ok : table.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by
  simp only [table, tab0_ok]

omit hp in
theorem cov_ok : cov table 13 3 19 = true := by decide +kernel

/-- **Row 224 at the original Three wallet, height 19, shell `v2(3^10 n + 1) = 2`.** -/
theorem q224_j19_V2 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 8 = 4)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound table 13 3 19 n cov_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp table_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V2

end CollatzConjecture.ThreeRow224J19V2
