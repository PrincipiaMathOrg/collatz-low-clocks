-- Collatz/Community/Ledger/Row314ExternalPartners.lean (sha 3db443a59932, 0 sorry)
-- Core port of figodumbo's proof (n-a34dd29bd8), replacing the umbrella import.
import Collatz.Ledger.Row314OriginalWallet
import Collatz.Ledger.PowerThreadLine

/- Every height-one buyer has an external partner, without a price
   hypothesis. The price argument extends RayFortySourcePredecessors to
   swapped arms. Core is the predicate of n-261425c9b2, stated locally
   to avoid depending on an unpublished module. See n-a34dd29bd8. -/
namespace CollatzConjecture.Row314ExternalPartners
open Function
open ThreeHeightSixGateCertificates (Form value endpoint upper Avoids)
open Row314CommonRank (parent Below)
open Row314SmallerTransfers (Meets)
open Row314ExternalBudget (External previous)
open Row314ResidualBuyerRank (Source Live Purchased rank)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open Row314Ray40ThreeGates (Remaining Funded)
open Row314Ray40Expanded (caller)
open Row314FundedBasin (Path)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxHeartbeats 85000000
set_option maxRecDepth 55000
set_option exponentiation.threshold 4096

def Partner (b : ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧ c%9 = 1 ∧ External c ∧
    ((Meets b c ∧ Meets (9*b-1) (9*c-1)) ∨
     (Meets b (9*c-1) ∧ Meets (9*b-1) c))

theorem no_previous {h : ℕ} (src : Source h) (twin : Partner (parent h)) :
    ¬ Supports old (parent h) (previous (parent h)) := by
  intro cert
  obtain ⟨c,cp,cu,extC,arms⟩ := twin
  have one : parent h % 576 = 82 :=
    (Row314ResidualBuyerRank.live_facts (show Live (parent h) from ⟨h,rfl,src⟩)).1
  have extB : ¬ External (parent h) := fun bad => bad one
  have labels : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (Q P (parent h) ↔ Q P c) := by
    intro P inv
    unfold Q
    rcases arms with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact ⟨fun q => (meet_labels inv lo).symm.trans (q.trans (meet_labels inv hi)),
        fun q => (meet_labels inv lo).trans (q.trans (meet_labels inv hi).symm)⟩
    · exact ⟨fun q => (meet_labels inv hi).symm.trans (q.symm.trans (meet_labels inv lo)),
        fun q => (meet_labels inv lo).trans (q.symm.trans (meet_labels inv hi).symm)⟩
  have move : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P c → Q P (parent h) := fun P inv => (labels P inv).mpr
  by_cases cheaper : old c < old (parent h)
  · apply src.crossed
    rcases arms with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · apply Or.inl
      right; right; left
      exact ⟨c,cp,cu,cheaper,lo,hi⟩
    · exact Or.inr ⟨c,cp,cu,cheaper,lo,hi⟩
  by_cases prior : previous c < previous (parent h)
  · exact src.prepaid ⟨c,cp,cu,cheaper,prior,move⟩
  have certC : Supports old c (previous (parent h)) :=
    fun P inv below => (labels P inv).mp (cert P inv below)
  have prevC : Supports previous c (previous (parent h)) :=
    Row314OriginalWallet.supports_iff.mpr certC
  have edge : Row314ExternalBudget.rank c < Row314ExternalBudget.rank (parent h) :=
    (Row314CertifiedBudgetRank.purchase_iff extB extC prior).mpr prevC
  exact src.external ⟨c,cp,cu,extC,prior,edge,move⟩

theorem no_original {h : ℕ} (src : Source h) (twin : Partner (parent h)) :
    ¬ Supports old (parent h) (old (parent h)) := by
  classical
  intro yes
  apply no_previous src twin
  by_cases hit : parent h ≤ old (parent h) ∧ Row314PrepaidRank.Certificate old (parent h)
  · have paid : previous (parent h) = parent h := Row314PrepaidRank.at_prepaid hit.1 hit.2
    rw [paid]
    exact hit.2
  · have paid : previous (parent h) = old (parent h) := by
      change Row314PrepaidRank.weight old (parent h) = old (parent h)
      simp [Row314PrepaidRank.weight,hit]
    rw [paid]
    exact yes

private def Valid (f g : Form) (j : ℕ) : Prop :=
  0 < f.constant ∧ 64 ∣ f.slope ∧ 0 < g.constant ∧ 2^j ∣ g.slope ∧
  g.constant%9=1 ∧ g.slope%9=0 ∧ Avoids g.constant g.slope 576 82 ∧
  ((endpoint f 6 = endpoint g j ∧ endpoint (upper f) 6 = endpoint (upper g) j) ∨
   (endpoint f 6 = endpoint (upper g) j ∧ endpoint (upper f) 6 = endpoint g j))

private instance validDec (f g : Form) (j : ℕ) : Decidable (Valid f g j) := by
  unfold Valid
  infer_instance

private theorem build {f : Form} (g : Form) (j : ℕ) (data : Valid f g j)
    (t : ℕ) : Partner (value f t) := by
  obtain ⟨pf,df,pg,dg,phase,flat,ext,arms⟩ := data
  have uf : 2^6 ∣ (upper f).slope :=
    dvd_mul_of_dvd_right (show 2^6 ∣ f.slope from df) 9
  have ug : 2^j ∣ (upper g).slope := dvd_mul_of_dvd_right dg 9
  refine ⟨value g t,Nat.add_pos_left pg _,mod_val g t _ _ phase flat,?_,?_⟩
  · exact avoids_at ext t
  rw [← upper_value f t pf,← upper_value g t pg]
  rcases arms with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · left
    constructor
    · refine ⟨6,j,?_⟩
      rw [endpoint_value f 6 t df,endpoint_value g j t dg,lo]
    · refine ⟨6,j,?_⟩
      rw [endpoint_value (upper f) 6 t uf,endpoint_value (upper g) j t ug,hi]
  · right
    constructor
    · refine ⟨6,j,?_⟩
      rw [endpoint_value f 6 t df,endpoint_value (upper g) j t ug,lo]
    · refine ⟨6,j,?_⟩
      rw [endpoint_value (upper f) 6 t uf,endpoint_value g j t dg,hi]

private def Slice (r m : ℕ) : Prop := ∀ t, Partner (82+576*(r+m*t))

private theorem fork (r m : ℕ)
    (left : Slice r (3*m)) (mid : Slice (r+m) (3*m))
    (right : Slice (r+2*m) (3*m)) : Slice r m := by
  intro t
  have tr : t=3*(t/3) ∨ t=1+3*(t/3) ∨ t=2+3*(t/3) := by omega
  rcases tr with h | h | h
  · rw [h, show r+m*(3*(t/3)) = r+3*m*(t/3) by ring]
    exact left _
  · rw [h, show r+m*(1+3*(t/3)) = r+m+3*m*(t/3) by ring]
    exact mid _
  · rw [h, show r+m*(2+3*(t/3)) = r+2*m+3*m*(t/3) by ring]
    exact right _

private theorem leaf (r m c w j : ℕ)
    (ok : Valid ⟨82+576*r,576*m⟩ ⟨c,w⟩ j) : Slice r m := by
  intro t
  rw [show 82+576*(r+m*t) = value ⟨82+576*r,576*m⟩ t by
    change 82+576*(r+m*t) = 82+576*r+576*m*t
    ring]
  exact build _ _ ok _

private theorem cover0 : Slice 9 27 :=
  fork 9 27
    (fork 9 81
      (leaf 9 243 177517 4718592 19 (by decide +kernel))
      (fork 90 243
        (leaf 90 729 1166923 9437184 20 (by decide +kernel))
        (leaf 333 729 34501222 75497472 23 (by decide +kernel))
        (fork 576 729
          (leaf 576 2187 1243063 4718592 19 (by decide +kernel))
          (leaf 1305 2187 45054838 75497472 23 (by decide +kernel))
          (leaf 2034 2187 140441320 150994944 24 (by decide +kernel))))
      (leaf 171 243 207703 294912 15 (by decide +kernel)))
    (leaf 36 81 263179 589824 16 (by decide +kernel))
    (leaf 63 81 1839142 2359296 18 (by decide +kernel))

private theorem cover1 : Slice 45 81 :=
  fork 45 81
    (leaf 45 243 876574 4718592 19 (by decide +kernel))
    (fork 126 243
      (leaf 126 729 13063699 75497472 23 (by decide +kernel))
      (leaf 369 729 4778686 9437184 20 (by decide +kernel))
      (leaf 612 729 3962206 4718592 19 (by decide +kernel)))
    (fork 207 243
      (leaf 207 729 1340767 4718592 19 (by decide +kernel))
      (leaf 450 729 23309065 37748736 22 (by decide +kernel))
      (fork 693 729
        (leaf 693 2187 765695188 2415919104 28 (by decide +kernel))
        (leaf 1422 2187 392750389 603979776 26 (by decide +kernel))
        (leaf 2151 2187 148519243 150994944 24 (by decide +kernel))))

private theorem cover2 : Slice 240 243 :=
  fork 240 243
    (leaf 240 729 99479458 301989888 25 (by decide +kernel))
    (fork 483 729
      (leaf 483 2187 16678558 75497472 23 (by decide +kernel))
      (leaf 1212 2187 2678040757 4831838208 29 (by decide +kernel))
      (leaf 1941 2187 4288653496 4831838208 29 (by decide +kernel)))
    (fork 726 729
      (fork 726 2187
        (leaf 726 6561 2139066064 19327352832 31 (by decide +kernel))
        (leaf 2913 6561 1072689508 2415919104 28 (by decide +kernel))
        (leaf 5100 6561 60095868364 77309411328 33 (by decide +kernel)))
      (leaf 1455 2187 12859646698 19327352832 31 (by decide +kernel))
      (leaf 2184 2187 38604195298 38654705664 32 (by decide +kernel)))

private theorem cover3 : Slice 24 27 :=
  fork 24 27
    (leaf 24 81 1406386 4718592 19 (by decide +kernel))
    (fork 51 81
      (fork 51 243
        (leaf 51 729 5296474 75497472 23 (by decide +kernel))
        (fork 294 729
          (leaf 294 2187 162465589 1207959552 27 (by decide +kernel))
          (leaf 1023 2187 565118614 1207959552 27 (by decide +kernel))
          (leaf 1752 2187 483885973 603979776 26 (by decide +kernel)))
        (leaf 537 729 27814060 37748736 22 (by decide +kernel)))
      (leaf 132 243 41055157 75497472 23 (by decide +kernel))
      (leaf 213 243 33110488 37748736 22 (by decide +kernel)))
    (fork 78 81
      (leaf 78 243 6069484 18874368 21 (by decide +kernel))
      (leaf 159 243 197775082 301989888 25 (by decide +kernel))
      cover2)

private theorem cover4 : Slice 0 3 :=
  fork 0 3
    (fork 0 9
      (leaf 0 27 388 73728 13 (by decide +kernel))
      cover0
      (fork 18 27
        (leaf 18 81 264214 1179648 17 (by decide +kernel))
        cover1
        (leaf 72 81 1050643 1179648 17 (by decide +kernel))))
    (leaf 3 9 25741 73728 13 (by decide +kernel))
    (fork 6 9
      (fork 6 27
        (leaf 6 81 715618 9437184 20 (by decide +kernel))
        (fork 33 81
          (leaf 33 243 164750905 1207959552 27 (by decide +kernel))
          (leaf 114 243 4432852 9437184 20 (by decide +kernel))
          (leaf 195 243 30314260 37748736 22 (by decide +kernel)))
        (leaf 60 81 437941 589824 16 (by decide +kernel)))
      (leaf 15 27 20674 36864 12 (by decide +kernel))
      cover3)

private theorem cover5 : Slice 28 81 :=
  fork 28 81
    (leaf 28 243 34973749 301989888 25 (by decide +kernel))
    (fork 109 243
      (leaf 109 729 5651542 37748736 22 (by decide +kernel))
      (leaf 352 729 2279305 4718592 19 (by decide +kernel))
      (fork 595 729
        (leaf 595 2187 82179622 301989888 25 (by decide +kernel))
        (fork 1324 2187
          (leaf 1324 6561 975162349 4831838208 29 (by decide +kernel))
          (leaf 3511 6561 1292887540 2415919104 28 (by decide +kernel))
          (leaf 5698 6561 524548450 603979776 26 (by decide +kernel)))
        (leaf 2053 2187 36288798562 38654705664 32 (by decide +kernel))))
    (fork 190 243
      (leaf 190 729 1260268426 4831838208 29 (by decide +kernel))
      (leaf 433 729 11214379 18874368 21 (by decide +kernel))
      (leaf 676 729 8752915 9437184 20 (by decide +kernel)))

private theorem cover6 : Slice 577 729 :=
  fork 577 729
    (fork 577 2187
      (fork 577 6561
        (leaf 577 19683 141678451 4831838208 29 (by decide +kernel))
        (leaf 7138 19683 3504582316 9663676416 30 (by decide +kernel))
        (leaf 13699 19683 26903231398 38654705664 32 (by decide +kernel)))
      (leaf 2764 6561 254456011 603979776 26 (by decide +kernel))
      (fork 4951 6561
        (leaf 4951 19683 38893447918 154618822656 34 (by decide +kernel))
        (leaf 11512 19683 5652066025 9663676416 30 (by decide +kernel))
        (leaf 18073 19683 8873291494 9663676416 30 (by decide +kernel))))
    (leaf 1306 2187 2885718547 4831838208 29 (by decide +kernel))
    (leaf 2035 2187 562041442 603979776 26 (by decide +kernel))

private theorem cover7 : Slice 172 243 :=
  fork 172 243
    (leaf 172 729 71310178 301989888 25 (by decide +kernel))
    (leaf 415 729 5374171 9437184 20 (by decide +kernel))
    (fork 658 729
      (leaf 658 2187 90878923 301989888 25 (by decide +kernel))
      (fork 1387 2187
        (leaf 1387 6561 31923703 150994944 24 (by decide +kernel))
        (leaf 3574 6561 658042840 1207959552 27 (by decide +kernel))
        (fork 5761 6561
          (leaf 5761 19683 11314090594 38654705664 32 (by decide +kernel))
          (leaf 12322 19683 193591939978 309237645312 35 (by decide +kernel))
          (leaf 18883 19683 2317743397 2415919104 28 (by decide +kernel))))
      (leaf 2116 2187 584411032 603979776 26 (by decide +kernel)))

private theorem cover8 : Slice 19 81 :=
  fork 19 81
    (fork 19 243
      (leaf 19 729 1982413 75497472 23 (by decide +kernel))
      (leaf 262 729 13899896596 38654705664 32 (by decide +kernel))
      (leaf 505 729 209256238 301989888 25 (by decide +kernel)))
    (leaf 100 243 3889126 9437184 20 (by decide +kernel))
    (fork 181 243
      (leaf 181 729 4689901 18874368 21 (by decide +kernel))
      (fork 424 729
        (fork 424 2187
          (leaf 424 6561 19522423 301989888 25 (by decide +kernel))
          (leaf 2611 6561 961485751 2415919104 28 (by decide +kernel))
          (leaf 4798 6561 110424502 150994944 24 (by decide +kernel)))
        (leaf 1153 2187 159230566 301989888 25 (by decide +kernel))
        (leaf 1882 2187 4158301771 4831838208 29 (by decide +kernel)))
      (leaf 667 729 17272819 18874368 21 (by decide +kernel)))

private theorem cover9 : Slice 1 9 :=
  fork 1 9
    (fork 1 27
      (leaf 1 81 16633 1179648 17 (by decide +kernel))
      cover5
      (leaf 55 81 6424516 9437184 20 (by decide +kernel)))
    (fork 10 27
      (fork 10 81
        (leaf 10 243 196939 4718592 19 (by decide +kernel))
        (fork 91 243
          (leaf 91 729 9438949 75497472 23 (by decide +kernel))
          (leaf 334 729 276838084 603979776 26 (by decide +kernel))
          cover6)
        cover7)
      (leaf 37 81 1081837 2359296 18 (by decide +kernel))
      (fork 64 81
        (leaf 64 243 2491030 9437184 20 (by decide +kernel))
        (leaf 145 243 45094069 75497472 23 (by decide +kernel))
        (leaf 226 243 70259896 75497472 23 (by decide +kernel))))
    (fork 19 27
      cover8
      (leaf 46 81 21503764 37748736 22 (by decide +kernel))
      (fork 73 81
        (leaf 73 243 710137 2359296 18 (by decide +kernel))
        (leaf 154 243 11972557 18874368 21 (by decide +kernel))
        (leaf 235 243 9132013 9437184 20 (by decide +kernel))))

private theorem cover10 : Slice 7 81 :=
  fork 7 81
    (fork 7 243
      (leaf 7 729 47338948 4831838208 29 (by decide +kernel))
      (fork 250 729
        (leaf 250 2187 276325282 2415919104 28 (by decide +kernel))
        (leaf 979 2187 16900489 37748736 22 (by decide +kernel))
        (fork 1708 2187
          (leaf 1708 6561 1257958675 4831838208 29 (by decide +kernel))
          (leaf 3895 6561 5737142827 9663676416 30 (by decide +kernel))
          (leaf 6082 6561 35833473208 38654705664 32 (by decide +kernel))))
      (leaf 493 729 6537128842 9663676416 30 (by decide +kernel)))
    (fork 88 243
      (leaf 88 729 2336839444 19327352832 31 (by decide +kernel))
      (leaf 331 729 274352824 603979776 26 (by decide +kernel))
      (leaf 574 729 118919854 150994944 24 (by decide +kernel)))
    (fork 169 243
      (leaf 169 729 70067548 301989888 25 (by decide +kernel))
      (fork 412 729
        (fork 412 2187
          (leaf 412 6561 303521500 4831838208 29 (by decide +kernel))
          (leaf 2599 6561 15313073896 38654705664 32 (by decide +kernel))
          (leaf 4786 6561 881186743 1207959552 27 (by decide +kernel)))
        (leaf 1141 2187 1260588619 2415919104 28 (by decide +kernel))
        (leaf 1870 2187 33054319828 38654705664 32 (by decide +kernel)))
      (leaf 655 729 67848535 75497472 23 (by decide +kernel)))

private theorem cover11 : Slice 358 729 :=
  fork 358 729
    (fork 358 2187
      (leaf 358 6561 515143 9437184 20 (by decide +kernel))
      (leaf 2545 6561 14994928162 38654705664 32 (by decide +kernel))
      (leaf 4732 6561 27226396 37748736 22 (by decide +kernel)))
    (leaf 1087 2187 2401872589 4831838208 29 (by decide +kernel))
    (fork 1816 2187
      (fork 1816 6561
        (leaf 1816 19683 445831624 4831838208 29 (by decide +kernel))
        (leaf 8377 19683 257055562 603979776 26 (by decide +kernel))
        (leaf 14938 19683 114595534 150994944 24 (by decide +kernel)))
      (leaf 4003 6561 188678902114 309237645312 35 (by decide +kernel))
      (fork 6190 6561
        (leaf 6190 19683 1519573492 4831838208 29 (by decide +kernel))
        (leaf 12751 19683 3130186330 4831838208 29 (by decide +kernel))
        (leaf 19312 19683 4740798925 4831838208 29 (by decide +kernel))))

private theorem cover12 : Slice 115 243 :=
  fork 115 243
    (fork 115 729
      (leaf 115 2187 16280892244 309237645312 35 (by decide +kernel))
      (leaf 844 2187 466250419 1207959552 27 (by decide +kernel))
      (fork 1573 2187
        (leaf 1573 6561 36204310 150994944 24 (by decide +kernel))
        (fork 3760 6561
          (leaf 3760 19683 461525176 2415919104 28 (by decide +kernel))
          (leaf 10321 19683 1266831541 2415919104 28 (by decide +kernel))
          (leaf 16882 19683 1036068922 1207959552 27 (by decide +kernel)))
        (leaf 5947 6561 136867618 150994944 24 (by decide +kernel))))
    cover11
    (leaf 601 729 15564025 18874368 21 (by decide +kernel))

private theorem cover13 : Slice 16 81 :=
  fork 16 81
    (leaf 16 243 78364 1179648 17 (by decide +kernel))
    (leaf 97 243 3772621 9437184 20 (by decide +kernel))
    (fork 178 243
      (leaf 178 729 9224470 37748736 22 (by decide +kernel))
      (fork 421 729
        (leaf 421 2187 29076499 150994944 24 (by decide +kernel))
        (leaf 1150 2187 9926020 18874368 21 (by decide +kernel))
        (leaf 1879 2187 129739798 150994944 24 (by decide +kernel)))
      (fork 664 729
        (leaf 664 2187 1467319528 4831838208 29 (by decide +kernel))
        (leaf 1393 2187 192370726 301989888 25 (by decide +kernel))
        (leaf 2122 2187 73258507 75497472 23 (by decide +kernel))))

private theorem cover14 : Slice 43 243 :=
  fork 43 243
    (fork 43 729
      (leaf 43 2187 5957218 301989888 25 (by decide +kernel))
      (leaf 772 2187 53310259 150994944 24 (by decide +kernel))
      (leaf 1501 2187 414567694 603979776 26 (by decide +kernel)))
    (fork 286 729
      (fork 286 2187
        (leaf 286 6561 26341102 603979776 26 (by decide +kernel))
        (leaf 2473 6561 113833846 301989888 25 (by decide +kernel))
        (leaf 4660 6561 857988568 1207959552 27 (by decide +kernel)))
      (leaf 1015 2187 140174983 301989888 25 (by decide +kernel))
      (leaf 1744 2187 240838246 301989888 25 (by decide +kernel)))
    (leaf 529 729 13699891 18874368 21 (by decide +kernel))

private theorem cover15 : Slice 448 729 :=
  fork 448 729
    (leaf 448 2187 7735159 37748736 22 (by decide +kernel))
    (fork 1177 2187
      (leaf 1177 6561 216726139 1207959552 27 (by decide +kernel))
      (leaf 3364 6561 2477517292 4831838208 29 (by decide +kernel))
      (fork 5551 6561
        (leaf 5551 19683 21803360149 77309411328 33 (by decide +kernel))
        (leaf 12112 19683 5946645556 9663676416 30 (by decide +kernel))
        (fork 18673 19683
          (leaf 18673 59049 24447655900 77309411328 33 (by decide +kernel))
          (leaf 38356 59049 392323906 603979776 26 (by decide +kernel))
          (leaf 58039 59049 18996815863 19327352832 31 (by decide +kernel)))))
    (leaf 1906 2187 1052831602 1207959552 27 (by decide +kernel))

private theorem cover16 : Slice 691 2187 :=
  fork 691 2187
    (fork 691 6561
      (fork 691 19683
        (leaf 691 59049 56554489 4831838208 29 (by decide +kernel))
        (leaf 20374 59049 6668668909 19327352832 31 (by decide +kernel))
        (leaf 40057 59049 26222239693 38654705664 32 (by decide +kernel)))
      (leaf 7252 19683 28484419348 77309411328 33 (by decide +kernel))
      (leaf 13813 19683 6781777894 9663676416 30 (by decide +kernel)))
    (leaf 2878 6561 16956825364 38654705664 32 (by decide +kernel))
    (fork 5065 6561
      (leaf 5065 19683 621702649 2415919104 28 (by decide +kernel))
      (leaf 11626 19683 11416072249 19327352832 31 (by decide +kernel))
      (leaf 18187 19683 8929261549 9663676416 30 (by decide +kernel)))

private theorem cover17 : Slice 43 81 :=
  fork 43 81
    cover14
    (leaf 124 243 1205299 2359296 18 (by decide +kernel))
    (fork 205 243
      (leaf 205 729 10622566 37748736 22 (by decide +kernel))
      cover15
      (fork 691 729
        cover16
        (fork 1420 2187
          (leaf 1420 6561 261465337 1207959552 27 (by decide +kernel))
          (fork 3607 6561
            (leaf 3607 19683 442745677 2415919104 28 (by decide +kernel))
            (leaf 10168 19683 319501332172 618475290624 36 (by decide +kernel))
            (leaf 16729 19683 262829877301 309237645312 35 (by decide +kernel)))
          (leaf 5794 6561 8534173636 9663676416 30 (by decide +kernel)))
        (leaf 2149 2187 74190574 75497472 23 (by decide +kernel))))

private theorem cover18 : Slice 70 81 :=
  fork 70 81
    (fork 70 243
      (fork 70 729
        (leaf 70 2187 2421388 75497472 23 (by decide +kernel))
        (leaf 799 2187 55174393 150994944 24 (by decide +kernel))
        (leaf 1528 2187 844048324 1207959552 27 (by decide +kernel)))
      (fork 313 729
        (leaf 313 2187 86479876 603979776 26 (by decide +kernel))
        (leaf 1042 2187 1151226028 2415919104 28 (by decide +kernel))
        (leaf 1771 2187 61141645 75497472 23 (by decide +kernel)))
      (leaf 556 729 28797904 37748736 22 (by decide +kernel)))
    (fork 151 243
      (leaf 151 729 3913192 18874368 21 (by decide +kernel))
      (leaf 394 729 2612388880 4831838208 29 (by decide +kernel))
      (fork 637 729
        (leaf 637 2187 21994795 75497472 23 (by decide +kernel))
        (leaf 1366 2187 11790154 18874368 21 (by decide +kernel))
        (fork 2095 2187
          (leaf 2095 6561 96435253 301989888 25 (by decide +kernel))
          (leaf 4282 6561 394197094 603979776 26 (by decide +kernel))
          (leaf 6469 6561 4764189880 4831838208 29 (by decide +kernel)))))
    (leaf 232 243 2253880 2359296 18 (by decide +kernel))

private theorem cover19 : Slice 403 729 :=
  fork 403 729
    (fork 403 2187
      (fork 403 6561
        (leaf 403 19683 197928856 9663676416 30 (by decide +kernel))
        (leaf 6964 19683 1709577163 4831838208 29 (by decide +kernel))
        (leaf 13525 19683 13280759704 19327352832 31 (by decide +kernel)))
      (leaf 2590 6561 119219131 301989888 25 (by decide +kernel))
      (leaf 4777 6561 109941211 150994944 24 (by decide +kernel)))
    (fork 1132 2187
      (leaf 1132 6561 52110262 301989888 25 (by decide +kernel))
      (leaf 3319 6561 4888754020 9663676416 30 (by decide +kernel))
      (leaf 5506 6561 519038700688 618475290624 36 (by decide +kernel)))
    (fork 1861 2187
      (leaf 1861 6561 685317592 2415919104 28 (by decide +kernel))
      (leaf 4048 6561 372655990 603979776 26 (by decide +kernel))
      (leaf 6235 6561 4591860580 4831838208 29 (by decide +kernel)))

private theorem cover20 : Slice 727 729 :=
  fork 727 729
    (fork 727 2187
      (fork 727 6561
        (fork 727 19683
          (leaf 727 59049 476002441 38654705664 32 (by decide +kernel))
          (leaf 20410 59049 13360904173 38654705664 32 (by decide +kernel))
          (leaf 40093 59049 6561451513 9663676416 30 (by decide +kernel)))
        (leaf 7288 19683 1789113619 4831838208 29 (by decide +kernel))
        (leaf 13849 19683 108791242516 154618822656 34 (by decide +kernel)))
      (leaf 2914 6561 2146115332 4831838208 29 (by decide +kernel))
      (leaf 5101 6561 234795502 301989888 25 (by decide +kernel)))
    (leaf 1456 2187 100535014 150994944 24 (by decide +kernel))
    (fork 2185 2187
      (leaf 2185 6561 50288887 150994944 24 (by decide +kernel))
      (leaf 4372 6561 1609928578 2415919104 28 (by decide +kernel))
      (leaf 6559 6561 9660940111 9663676416 30 (by decide +kernel)))

private theorem cover21 : Slice 7 9 :=
  fork 7 9
    (fork 7 27
      cover10
      (fork 34 81
        (leaf 34 243 21215242 150994944 24 (by decide +kernel))
        cover12
        (fork 196 243
          (fork 196 729
            (leaf 196 2187 13867069204 154618822656 34 (by decide +kernel))
            (leaf 925 2187 15968422 37748736 22 (by decide +kernel))
            (leaf 1654 2187 14618285578 19327352832 31 (by decide +kernel)))
          (leaf 439 729 1455325237 2415919104 28 (by decide +kernel))
          (leaf 682 729 2207647 2359296 18 (by decide +kernel))))
      (leaf 61 81 14247172 18874368 21 (by decide +kernel)))
    (fork 16 27
      cover13
      cover17
      cover18)
    (fork 25 27
      (leaf 25 81 366157 1179648 17 (by decide +kernel))
      (leaf 52 81 6075010 9437184 20 (by decide +kernel))
      (fork 79 81
        (leaf 79 243 1536787 4718592 19 (by decide +kernel))
        (fork 160 243
          (leaf 160 729 16584805 75497472 23 (by decide +kernel))
          cover19
          (leaf 646 729 33458221 37748736 22 (by decide +kernel)))
        (fork 241 243
          (leaf 241 729 24973426 75497472 23 (by decide +kernel))
          (leaf 484 729 6267403 9437184 20 (by decide +kernel))
          cover20)))

private theorem cover22 : Slice 56 81 :=
  fork 56 81
    (fork 56 243
      (leaf 56 729 5814253 75497472 23 (by decide +kernel))
      (leaf 299 729 61960132 150994944 24 (by decide +kernel))
      (leaf 542 729 14036473 18874368 21 (by decide +kernel)))
    (leaf 137 243 42608692 75497472 23 (by decide +kernel))
    (fork 218 243
      (fork 218 729
        (leaf 218 2187 3765241 37748736 22 (by decide +kernel))
        (leaf 947 2187 130785229 301989888 25 (by decide +kernel))
        (leaf 1676 2187 115724269 150994944 24 (by decide +kernel)))
      (leaf 461 729 47757286 75497472 23 (by decide +kernel))
      (leaf 704 729 583384852 603979776 26 (by decide +kernel)))

private theorem cover23 : Slice 11 81 :=
  fork 11 81
    (fork 11 243
      (leaf 11 729 9231256 603979776 26 (by decide +kernel))
      (fork 254 729
        (fork 254 2187
          (leaf 254 6561 23395348 603979776 26 (by decide +kernel))
          (leaf 2441 6561 224721901 603979776 26 (by decide +kernel))
          (leaf 4628 6561 1704194092 2415919104 28 (by decide +kernel)))
        (leaf 983 2187 543025126 1207959552 27 (by decide +kernel))
        (leaf 1712 2187 29552446 37748736 22 (by decide +kernel)))
      (leaf 497 729 6435694 9437184 20 (by decide +kernel)))
    (fork 92 243
      (leaf 92 729 19085113 150994944 24 (by decide +kernel))
      (leaf 335 729 1084636 2359296 18 (by decide +kernel))
      (leaf 578 729 239496652 301989888 25 (by decide +kernel)))
    (fork 173 243
      (fork 173 729
        (leaf 173 2187 382531168 4831838208 29 (by decide +kernel))
        (leaf 902 2187 62285734 150994944 24 (by decide +kernel))
        (leaf 1631 2187 7038586 9437184 20 (by decide +kernel)))
      (leaf 416 729 86193892 150994944 24 (by decide +kernel))
      (leaf 659 729 4266424 4718592 19 (by decide +kernel)))

private theorem cover24 : Slice 2 9 :=
  fork 2 9
    (fork 2 27
      (leaf 2 81 15598 589824 16 (by decide +kernel))
      (fork 29 81
        (leaf 29 243 1131769 9437184 20 (by decide +kernel))
        (leaf 110 243 34219972 75497472 23 (by decide +kernel))
        (leaf 191 243 29692954 37748736 22 (by decide +kernel)))
      cover22)
    (fork 11 27
      cover23
      (leaf 38 81 138871 294912 15 (by decide +kernel))
      (fork 65 81
        (leaf 65 243 316234 1179648 17 (by decide +kernel))
        (leaf 146 243 22702393 37748736 22 (by decide +kernel))
        (fork 227 243
          (fork 227 729
            (leaf 227 2187 7841188 75497472 23 (by decide +kernel))
            (leaf 956 2187 16503499 37748736 22 (by decide +kernel))
            (leaf 1685 2187 232691302 301989888 25 (by decide +kernel)))
          (leaf 470 729 12172339 18874368 21 (by decide +kernel))
          (leaf 713 729 36927604 37748736 22 (by decide +kernel)))))
    (leaf 20 27 220006 294912 15 (by decide +kernel))

private theorem cover25 : Slice 8 9 :=
  fork 8 9
    (fork 8 27
      (fork 8 81
        (leaf 8 243 632422 18874368 21 (by decide +kernel))
        (fork 89 243
          (leaf 89 729 9231832 75497472 23 (by decide +kernel))
          (leaf 332 729 8599411 18874368 21 (by decide +kernel))
          (leaf 575 729 14890870 18874368 21 (by decide +kernel)))
        (leaf 170 243 1651915 2359296 18 (by decide +kernel)))
      (leaf 35 81 511795 1179648 17 (by decide +kernel))
      (leaf 62 81 1810018 2359296 18 (by decide +kernel)))
    (leaf 17 27 93619 147456 14 (by decide +kernel))
    (fork 26 27
      (leaf 26 81 761446 2359296 18 (by decide +kernel))
      (fork 53 81
        (leaf 53 243 8255332 37748736 22 (by decide +kernel))
        (leaf 134 243 1302391 2359296 18 (by decide +kernel))
        (leaf 215 243 66842308 75497472 23 (by decide +kernel)))
      (fork 80 81
        (leaf 80 243 3112408 9437184 20 (by decide +kernel))
        (leaf 161 243 1564534 2359296 18 (by decide +kernel))
        (leaf 242 243 4701934 4718592 19 (by decide +kernel))))

private theorem universal : Slice 0 1 :=
  fork 0 1
    cover4
    (fork 1 3
      cover9
      (leaf 4 9 16966 36864 12 (by decide +kernel))
      cover21)
    (fork 2 3
      cover24
      (leaf 5 9 10531 18432 11 (by decide +kernel))
      cover25)

/-- A straight or swapped external comparison for every height-one buyer. -/
theorem all_partners {b : ℕ} (one : b%576=82) : Partner b := by
  have eq := Nat.mod_add_div b 576
  rw [one] at eq
  rw [← eq]
  simpa only [one_mul,zero_add] using universal (b/576)

theorem source_partner {h : ℕ} (src : Source h) : Partner (parent h) :=
  all_partners (Row314ResidualBuyerRank.live_facts
    (show Live (parent h) from ⟨h,rfl,src⟩)).1

theorem retained {h : ℕ} (src : Source h) : previous (parent h) = old (parent h) := by
  classical
  by_cases hit : parent h ≤ old (parent h) ∧ Row314PrepaidRank.Certificate old (parent h)
  · have paid : previous (parent h) = parent h := Row314PrepaidRank.at_prepaid hit.1 hit.2
    exfalso
    apply no_previous src (source_partner src)
    rw [paid]
    exact hit.2
  · change Row314PrepaidRank.weight old (parent h) = old (parent h)
    simp [Row314PrepaidRank.weight,hit]

theorem rank_eq {h : ℕ} (src : Source h) : rank (parent h) = 2*old (parent h)+1 := by
  have live : Live (parent h) := ⟨h,rfl,src⟩
  exact (Row314CertifiedBudgetRank.at_protected (W := previous) (M := fun c => ¬ Live c)
    (b := parent h) (not_not_intro live)).trans
    (congrArg (fun w => 2*w+1) (retained src))

theorem original_wall {h : ℕ} (src : Source h) :
    ¬ Supports old (parent h) (old (parent h)) :=
  no_original src (source_partner src)

theorem rank_wall {h : ℕ} (src : Source h) :
    ¬ Supports rank (parent h) (rank (parent h)) := by
  intro cert
  have live : Live (parent h) := ⟨h,rfl,src⟩
  have preceding : Supports previous (parent h) (previous (parent h)) :=
    (Row314BudgetRankFusion.budget_iff (W:=previous) (M:=fun c => ¬Live c)
      (b:=parent h) (x:=parent h) (not_not_intro live)).mp cert
  exact no_previous src (source_partner src) (Row314OriginalWallet.supports_iff.mp preceding)

theorem not_purchased {h : ℕ} (src : Source h) : ¬ Purchased (parent h) :=
  fun hit => rank_wall src (fun _ inv => Row314ResidualBuyerRank.pay inv hit)

theorem unfunded {h : ℕ} (src : Source h) (t : ℕ) (eq : parent h = value caller t) :
    ¬ Funded t := by
  intro funds
  apply rank_wall src
  rw [eq]
  exact fun _ inv => Row314Ray40ThreeGates.pay inv funds

private theorem threshold {W : ℕ → ℕ} {h : ℕ}
    (blocker : ¬ Supports W (parent h) (W (parent h))) (k : ℕ) :
    Path W k (parent h) (9*parent h-1) ↔ W (parent h) < k := by
  rw [← Row314FundedBasin.supports_iff_path]
  constructor
  · intro cert
    by_contra! le
    exact blocker (Row314CertifiedBudgetRank.mono cert le)
  · intro small P _ below
    exact below (parent h) (by unfold parent; omega) (by unfold parent; omega) small

theorem original_threshold {h : ℕ} (src : Source h) (k : ℕ) :
    Path old k (parent h) (9*parent h-1) ↔ old (parent h) < k :=
  threshold (original_wall src) k

theorem rank_threshold {h : ℕ} (src : Source h) (k : ℕ) :
    Path rank k (parent h) (9*parent h-1) ↔ rank (parent h) < k :=
  threshold (rank_wall src) k

/-- The irreducible part of the original Source tree, as in n-261425c9b2. -/
def Core (h : ℕ) : Prop :=
  Source h ∧ ¬Purchased (parent h) ∧
    (∀ t,parent h = value caller t → ¬ Funded t) ∧
    ¬Path rank (rank (parent h)) (parent h) (9*parent h-1)

theorem source_iff_core (h : ℕ) : Source h ↔ Core h := by
  refine ⟨fun src => ⟨src,not_purchased src,unfunded src,?_⟩,fun core => core.1⟩
  intro path
  exact Nat.lt_irrefl _ ((rank_threshold src _).mp path)

/-- The remaining obligation retains Below at the actual rank.
    The two outer exclusions are consequences of the full Source predicate. -/
theorem remaining_iff (P : ℕ → Prop) : Remaining P ↔
    ∀ h, Source h → Below rank P (parent h) → Q P (parent h) := by
  exact ⟨fun rest h src => rest h src (not_purchased src) (unfunded src),
    fun rest h src _ _ => rest h src⟩

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ h, Source h → Below rank ReachesOne (parent h) → Q ReachesOne (parent h) :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff ReachesOne)

#print axioms all_partners
#print axioms original_wall
#print axioms rank_eq
#print axioms source_iff_core
#print axioms original_threshold
#print axioms rank_threshold
#print axioms open_steps_iff
end CollatzConjecture.Row314ExternalPartners
