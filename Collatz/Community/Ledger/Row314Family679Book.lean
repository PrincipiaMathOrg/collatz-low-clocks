import Collatz.Community.Ledger.UniversalAffineMerger
import Collatz.Ledger.OddMergerObstruction

/-! # A book of explicit upper-arm mergers on the family h = 679 + 1024 s (helper 143 + 216 s)

`classes` lists every minimal dyadic class `s ≡ r (mod 2^m)`, `m ≤ 14`, on which the upper
arms `9 * parent (679+1024 s) - 1` and `9 * parent (143+216 s) - 1` meet at clocks
`15+m` and `8+m` as affine forms (287 classes, 2-adic measure 5474/16384 of the family; an
exhaustive enumeration to depth 14).  With the lower-arm meeting (clocks 11 and 4, every `s`)
each class is `Row314CommonRank.Paid` at any `ThreeRow314Price.weight L price mult` whose
price does not rise from the caller to the helper. -/

namespace CollatzConjecture.Row314Family679Book
open Function
open Row314CommonRank (parent Paid)
open Row314SmallerTransfers (Meets)
open Row314CompFiveTwinAutomaton (comp5_paid_same_fee)

/-- The check for one class `(m, r)`: equal endpoints and equal slopes of the two upper arms. -/
def ok (c : ℕ × ℕ) : Bool :=
  decide (shortcutStep^[15+c.1] (1760705+2654208*c.2) = shortcutStep^[8+c.1] (371393+559872*c.2)) &&
  decide (shortcutSlope (15+c.1) (1760705+2654208*c.2)*81 =
    shortcutSlope (8+c.1) (371393+559872*c.2)*2187)

private theorem upper_form (x : ℕ) : 9*parent x-1 = 737+2592*x := by
  unfold Row314CommonRank.parent; omega

/-- The lower arms meet on the whole family, clocks 11 and 4. -/
theorem lower (s : ℕ) :
    shortcutStep^[11] (parent (679+1024*s)) = shortcutStep^[4] (parent (143+216*s)) := by
  have a : parent (679+1024*s) = 195634+2^11*(144*s) := by
    unfold Row314CommonRank.parent; omega
  have b : parent (143+216*s) = 41266+2^4*(3888*s) := by
    unfold Row314CommonRank.parent; omega
  rw [a, b, shortcutIterate_add_pow, shortcutIterate_add_pow,
    show shortcutStep^[11] 195634 = 23213 by decide +kernel,
    show shortcutStep^[4] 41266 = 23213 by decide +kernel,
    show shortcutSlope 11 195634 = 243 by decide +kernel,
    show shortcutSlope 4 41266 = 9 by decide +kernel]
  omega

/-- A checked class gives the upper-arm meeting for every member, with clocks `15+m`, `8+m`. -/
theorem upper_of_ok {m r : ℕ} (h : ok (m, r) = true) (t : ℕ) :
    shortcutStep^[15+m] (9*parent (679+1024*(r+2^m*t))-1) =
      shortcutStep^[8+m] (9*parent (143+216*(r+2^m*t))-1) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨base, slope⟩ := h
  have a : 737+2592*(679+1024*(r+2^m*t)) = (1760705+2654208*r)+2^(15+m)*(81*t) := by
    rw [pow_add]; ring
  have b : 737+2592*(143+216*(r+2^m*t)) = (371393+559872*r)+2^(8+m)*(2187*t) := by
    rw [pow_add]; ring
  rw [upper_form, upper_form, a, b, shortcutIterate_add_pow, shortcutIterate_add_pow, base,
    ← Nat.mul_assoc, ← Nat.mul_assoc, slope]

def page0 : List (ℕ × ℕ) := [(3, 4), (4, 14), (5, 10), (6, 1), (6, 50), (7, 34), (7, 81), (8, 49), (8, 194), (8, 217), (9, 184), (9, 333), (9, 369), (9, 386), (9, 409), (10, 38), (10, 101), (10, 311), (10, 312), (10, 461), (10, 514), (10, 537), (10, 753), (10, 761), (10, 799), (10, 880), (11, 31), (11, 55), (11, 205), (11, 258), (11, 281), (11, 297), (11, 376), (11, 502), (11, 555), (11, 597), (11, 624), (11, 806), (11, 1017), (11, 1037), (11, 1080)]
private theorem good0 : page0.all ok = true := by decide +kernel

def page1 : List (ℕ × ℕ) := [(11, 1295), (11, 1306), (11, 1381), (11, 1563), (11, 1799), (11, 2033), (12, 35), (12, 85), (12, 121), (12, 485), (12, 685), (12, 707), (12, 717), (12, 770), (12, 809), (12, 1014), (12, 1051), (12, 1067), (12, 1318), (12, 1521), (12, 1567), (12, 2214), (12, 2298), (12, 2311), (12, 2320), (12, 2553), (12, 2573), (12, 2615), (12, 2629), (12, 2831), (12, 2834), (12, 2841), (12, 2917), (12, 3184), (12, 3231), (12, 3259), (12, 3511), (12, 3595), (12, 3617), (12, 3640), (12, 3736)]
private theorem good1 : page1.all ok = true := by decide +kernel

def page2 : List (ℕ × ℕ) := [(12, 3866), (12, 3960), (12, 4080), (13, 43), (13, 187), (13, 189), (13, 711), (13, 888), (13, 1008), (13, 1109), (13, 1122), (13, 1287), (13, 1344), (13, 1389), (13, 1505), (13, 1591), (13, 1605), (13, 1655), (13, 1709), (13, 1731), (13, 1810), (13, 1817), (13, 2075), (13, 2233), (13, 2571), (13, 2577), (13, 2591), (13, 2616), (13, 2680), (13, 2842), (13, 3193), (13, 3203), (13, 3305), (13, 3371), (13, 3427), (13, 3510), (13, 3597), (13, 3599), (13, 3789), (13, 3881), (13, 3941)]
private theorem good2 : page2.all ok = true := by decide +kernel

def page3 : List (ℕ × ℕ) := [(13, 4086), (13, 4304), (13, 4390), (13, 4454), (13, 4535), (13, 4615), (13, 4641), (13, 4949), (13, 5343), (13, 5370), (13, 5915), (13, 6021), (13, 6170), (13, 6226), (13, 6256), (13, 6303), (13, 6320), (13, 6515), (13, 6641), (13, 6693), (13, 6808), (13, 6963), (13, 7037), (13, 7203), (13, 7209), (13, 7334), (13, 7414), (13, 7437), (13, 7440), (13, 7653), (13, 7673), (13, 7759), (13, 7938), (13, 7951), (14, 82), (14, 112), (14, 159), (14, 185), (14, 211), (14, 371), (14, 405)]
private theorem good3 : page3.all ok = true := by decide +kernel

def page4 : List (ℕ × ℕ) := [(14, 529), (14, 543), (14, 653), (14, 664), (14, 951), (14, 997), (14, 1059), (14, 1155), (14, 1293), (14, 1462), (14, 1615), (14, 1749), (14, 1794), (14, 1897), (14, 2091), (14, 2237), (14, 2593), (14, 3141), (14, 3170), (14, 3241), (14, 3295), (14, 3315), (14, 3335), (14, 3392), (14, 3437), (14, 3703), (14, 3750), (14, 3858), (14, 3929), (14, 4107), (14, 4240), (14, 4248), (14, 4341), (14, 4559), (14, 4664), (14, 4729), (14, 4890), (14, 5007), (14, 5161), (14, 5181), (14, 5385)]
private theorem good4 : page4.all ok = true := by decide +kernel

def page5 : List (ℕ × ℕ) := [(14, 5392), (14, 5616), (14, 5629), (14, 5647), (14, 5837), (14, 6114), (14, 6134), (14, 6203), (14, 6331), (14, 6381), (14, 6502), (14, 6906), (14, 7032), (14, 7160), (14, 7253), (14, 7495), (14, 7595), (14, 7649), (14, 7839), (14, 7853), (14, 7875), (14, 8069), (14, 8219), (14, 8368), (14, 8627), (14, 8739), (14, 8839), (14, 8891), (14, 9249), (14, 9361), (14, 9449), (14, 9515), (14, 9701), (14, 9741), (14, 10085), (14, 10294), (14, 10394), (14, 10413), (14, 10435), (14, 10448), (14, 10679)]
private theorem good5 : page5.all ok = true := by decide +kernel

def page6 : List (ℕ × ℕ) := [(14, 10759), (14, 10835), (14, 10983), (14, 11183), (14, 11461), (14, 11538), (14, 11638), (14, 11805), (14, 11831), (14, 11845), (14, 12048), (14, 12057), (14, 12314), (14, 12427), (14, 12701), (14, 12785), (14, 12811), (14, 12837), (14, 12920), (14, 13107), (14, 13181), (14, 13433), (14, 13478), (14, 13504), (14, 13558), (14, 13592), (14, 13634), (14, 13667), (14, 13782), (14, 13817), (14, 14095), (14, 14121), (14, 14630), (14, 15047), (14, 15189), (14, 15226), (14, 15344), (14, 15515), (14, 15537), (14, 15610), (14, 16155)]
private theorem good6 : page6.all ok = true := by decide +kernel

def classes : List (ℕ × ℕ) := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6

theorem class_count : classes.length = 287 := by decide +kernel

theorem classes_ok {c : ℕ × ℕ} (mem : c ∈ classes) : ok c = true := by
  simp only [classes, List.mem_append] at mem
  rcases mem with (((((mem | mem) | mem) | mem) | mem) | mem) | mem
  all_goals first
    | exact List.all_eq_true.mp good0 _ mem
    | exact List.all_eq_true.mp good1 _ mem
    | exact List.all_eq_true.mp good2 _ mem
    | exact List.all_eq_true.mp good3 _ mem
    | exact List.all_eq_true.mp good4 _ mem
    | exact List.all_eq_true.mp good5 _ mem
    | exact List.all_eq_true.mp good6 _ mem

/-- `s` lies in one of the listed classes. -/
def Covered (s : ℕ) : Prop := ∃ c ∈ classes, s % 2^c.1 = c.2

theorem upper_meets {s : ℕ} (hit : Covered s) :
    Meets (9*parent (679+1024*s)-1) (9*parent (143+216*s)-1) := by
  obtain ⟨⟨m, r⟩, mem, cls⟩ := hit
  have cls' : s % 2^m = r := cls
  have hs : r+2^m*(s/2^m) = s := by
    have := Nat.mod_add_div s (2^m)
    rw [cls'] at this
    exact this
  have up := upper_of_ok (classes_ok mem) (s/2^m)
  rw [hs] at up
  exact ⟨15+m, 8+m, up⟩

/-- Every listed class is paid at any row-314 price weight whose price does not rise from the
caller `parent (679+1024 s)` to the helper `parent (143+216 s)`. -/
theorem paid {L mult : ℕ} {price : ℕ → ℕ} {s : ℕ} (hit : Covered s)
    (le : price (parent (143+216*s)) ≤ price (parent (679+1024*s)))
    (pos : 0 < price (parent (679+1024*s))) :
    Paid (ThreeRow314Price.weight L price mult) (679+1024*s) :=
  comp5_paid_same_fee (by omega) (by omega) (by omega) le pos ⟨11, 4, lower s⟩ (upper_meets hit)

#print axioms lower
#print axioms upper_of_ok
#print axioms classes_ok
#print axioms class_count
#print axioms upper_meets
#print axioms paid

end CollatzConjecture.Row314Family679Book
