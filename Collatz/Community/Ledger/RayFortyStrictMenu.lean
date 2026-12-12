import Collatz.Community.Ledger.RayFortyBeyondFirstMenu
import Collatz.Community.Ledger.RayFortyRectangle
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
namespace CollatzConjecture.RayFortyAnchorPlacement
set_option maxHeartbeats 1000000
abbrev C : ℕ := 40125677255
abbrev D : ℕ := 31381059609
abbrev X (t : ℕ) := C+D*t

/-- Set X to 31 modulo an arbitrary binary precision, with the original
parameter and quotient simultaneously larger than any requested bounds. -/
theorem choose (h W N : ℕ) : ∃ t w, N ≤ t ∧ W ≤ w ∧ X t=31+2^h*w := by
  let w0:=(C-31)*15690529805^h
  let w:=w0+D*(W+N+C)
  have inverse : Nat.ModEq D ((2*15690529805)^h) 1 := by
    simpa only [one_pow] using (show Nat.ModEq D (2*15690529805) 1 by decide +kernel).pow h
  have residue : Nat.ModEq D (2^h*w0) (C-31) := by
    dsimp only [w0]
    rw [show 2^h*((C-31)*15690529805^h)=(C-31)*(2*15690529805)^h by rw [mul_pow];ac_rfl]
    simpa only [mul_one] using inverse.mul_left (C-31)
  have lifted : Nat.ModEq D w w0 := by
    show (w0+D*(W+N+C))%D=w0%D
    exact Nat.add_mul_mod_self_left _ _ _
  have qr := ((lifted.mul_left (2^h)).trans residue).add_left 31
  change (31+2^h*w)%31381059609=(31+(40125677255-31))%31381059609 at qr
  have big : C+D*N+W ≤ w := by dsimp only [w,C,D];omega
  have p : 0 < 2^h := Nat.pow_pos (by decide)
  have above : w ≤ 2^h*w := Nat.le_mul_of_pos_left w p
  let t:=(31+2^h*w-C)/D
  refine ⟨t,w,?_,by dsimp only [C,D] at big;omega,?_⟩
  · dsimp only [D,C,t] at big ⊢;omega
  · dsimp only [X,D,C,t] at big ⊢;omega
#print axioms choose
end CollatzConjecture.RayFortyAnchorPlacement

namespace CollatzConjecture.RayFortyCofinalSeparation
open RayFortyMenuControl (Node lower upper)
open RayFortyRectangle (physical bound)
abbrev x := RayFortyAnchorPlacement.X
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def expand (a : Node) : Node := (a.1+3^a.2*(40125677255-31),3^a.2*31381059609)
def value (f : Node) (t : ℕ) := f.1+f.2*t
def lowerForms : List Node := [(40125677255,31381059609),(419728756562345887343,328256967394537077627),(9750539572211,7625597484987),(21324430044548657,16677181699666569),(1727278833608445604,1350851717672992089),(5181836500958608412,4052555153018976267),(46636528509309431882,36472996377170786403),(5181836501103532553,4052555153018976267),(15545509503313160731,12157665459056928801),(7108143348566576,5559060566555523),(1727278833710170607,1350851717672992089),(2369381116224622,1853020188851841),(46636528510649219654,36472996377170786403),(1259186269789209596869,984770902183611232881),(9750539572964,7625597484987),(7108143348688832,5559060566555523),(5181836501194417802,4052555153018976267),(575759611243964803,450283905890997363)]
theorem lower_eq : lower.map expand=lowerForms := by decide +kernel
def upperForms : List Node := [(120377031761,94143178827),(361131095294,282429536481),(15545509502833282112,12157665459056928801),(2369381116117205,1853020188851841),(3777558809207966638058,2954312706550833698643),(263264568459083,205891132094649),(419728756579390374065,328256967394537077627),(5181836501000747606,4052555153018976267),(419728756580660329406,328256967394537077627),(263264568459941,205891132094649),(263264568459943,205891132094649),(46636528509162168380,36472996377170786403),(15545509503055158296,12157665459056928801),(419728756582898116345,328256967394537077627),(15545509503070389695,12157665459056928801)]
theorem upper_eq : upper.map expand=upperForms := by decide +kernel
theorem geometric {t h w : ℕ} (eq : x t=31+2^h*w) (a : Node) :
    value (expand a) t=physical a h w := by
  have q : 40125677255-31+31381059609*t=2^h*w := by
    change 40125677255+31381059609*t=31+2^h*w at eq
    omega
  change a.1+3^a.2*(40125677255-31)+(3^a.2*31381059609)*t=a.1+2^h*3^a.2*w
  rw [show a.1+3^a.2*(40125677255-31)+(3^a.2*31381059609)*t=a.1+3^a.2*(40125677255-31+31381059609*t) by ring,q];ring

private theorem recover_address (c d z m r t w : ℕ) (cop : Nat.Coprime m d)
    (sample : Nat.ModEq m (c + d * r) z) (small : r < m) (h : c + d * t = z + m * w) :
    t=r+m*(t/m) := by
  have phase : Nat.ModEq m (c+d*t) z := by
    rw [h]; exact Nat.add_mul_mod_self_left _ _ _
  have mul := Nat.ModEq.add_left_cancel' c (phase.trans sample.symm)
  have same := Nat.ModEq.cancel_left_of_coprime cop mul
  change t%m=r%m at same
  rw [Nat.mod_eq_of_lt small] at same
  calc t = t%m+m*(t/m) := (Nat.mod_add_div t m).symm
       _ = r+m*(t/m) := by rw [same]
theorem address61 {t w : ℕ} (eq : x t=31+2^61*w) : t=2066241023243409176+2^61*(t/2^61) := by
  exact recover_address 40125677255 31381059609 31 (2^61) 2066241023243409176 t w
    (by decide +kernel) (by decide +kernel) (by decide +kernel) eq

theorem cofinal (K N : ℕ) : ∃ t u, N ≤ t ∧ t=2066241023243409176+2^61*u ∧
    ∀ l∈lowerForms, ∀ r∈upperForms, ∀ j ≤ K, ∀ k ≤ K,
      shortcutStep^[j] (value l t)≠shortcutStep^[k] (value r t) := by
  let h:=max K 61
  obtain ⟨t,w,large,wide,eq⟩:=RayFortyAnchorPlacement.choose h (bound h) N
  change x t=31+2^h*w at eq
  have h61 : 61 ≤ h := Nat.le_max_right _ _
  have split : 2^h=2^61*2^(h-61) := by rw [←pow_add,show 61+(h-61)=h by omega]
  have phase : x t=31+2^61*(2^(h-61)*w) := by rw [eq,split,Nat.mul_assoc]
  refine ⟨t,t/2^61,large,address61 phase,?_⟩
  intro l hl r hr j hj k hk
  rw [←lower_eq] at hl
  rw [←upper_eq] at hr
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hr
  rw [geometric eq a,geometric eq b]
  exact RayFortyRectangle.missed ha hb (hj.trans (Nat.le_max_left ..)) (hk.trans (Nat.le_max_left ..)) wide
#print axioms cofinal
end CollatzConjecture.RayFortyCofinalSeparation

namespace CollatzConjecture.RayFortyMenuPopulation
open RayFortyCofinalSeparation (x lowerForms upperForms value expand)
open RayFortyMenuControl (lower upper Node)
open RayFortyRectangle (physical bound)
open Function
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Least representative on the original parameter axis of an arbitrarily
precise cylinder through the cofactor 31. -/
theorem representative (h : ℕ) : ∃ r w, r < 2^h ∧ x r=31+2^h*w := by
  obtain ⟨t,v,_,_,eq⟩:=RayFortyAnchorPlacement.choose h 0 0
  change x t=31+2^h*v at eq
  let m:=2^h
  let r:=t%m
  have hp : 0 < m := Nat.pow_pos (by decide)
  have eqt : Nat.ModEq m r t := by
    change (t%m)%m=t%m
    exact Nat.mod_mod _ _
  have base : Nat.ModEq m (x r) (x t) := (eqt.mul_left 31381059609).add_left 40125677255
  have res : Nat.ModEq m (x t) 31 := by
    rw [eq];exact Nat.add_mul_mod_self_left _ _ _
  have lowerBound : 31 ≤ x r := by change 31 ≤ 40125677255+31381059609*r;omega
  have shifted : Nat.ModEq m (31+(x r-31)) (31+0) := by
    rw [Nat.add_sub_of_le lowerBound, Nat.add_zero]
    exact base.trans res
  have cong := Nat.ModEq.add_left_cancel' 31 shifted
  change (x r-31)%m=0%m at cong
  have div : m∣x r-31 := Nat.dvd_of_mod_eq_zero (by simpa using cong)
  obtain ⟨w,hw⟩:=div
  exact ⟨r,w,Nat.mod_lt _ hp,by dsimp only [m] at hw;omega⟩

def index (r h i : ℕ) := r+2^h*(128*3^h+i)

theorem index_strict (r h : ℕ) : StrictMono (index r h) := by
  intro i j lt
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left lt _) (Nat.pow_pos (by decide))) _

theorem band {r h i : ℕ} (rlt : r < 2^h) (ilt : i < 3^h) :
    128*6^h ≤ index r h i ∧ index r h i < 129*6^h := by
  have six : 6^h=2^h*3^h := by rw [←mul_pow]; rfl
  rw [six]
  constructor
  · calc
      128*(2^h*3^h) = 2^h*(128*3^h) := by ring
      _ ≤ 2^h*(128*3^h+i) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
      _ ≤ index r h i := Nat.le_add_left .. 
  · calc
      index r h i < 2^h+2^h*(128*3^h+i) := Nat.add_lt_add_right rlt _
      _ = 2^h*((128*3^h+i)+1) := by ring
      _ ≤ 2^h*(129*3^h) := Nat.mul_le_mul_left _ (by omega)
      _ = 129*(2^h*3^h) := by ring

theorem lifted {h r w : ℕ} (hr : x r=31+2^h*w) (i : ℕ) :
    ∃ v, x (index r h i)=31+2^h*v ∧ bound h ≤ v := by
  refine ⟨w+31381059609*(128*3^h+i),?_,?_⟩
  · change 40125677255+31381059609*r=31+2^h*w at hr
    change 40125677255+31381059609*(r+2^h*(128*3^h+i))=_
    rw [Nat.mul_add,←Nat.add_assoc,hr];ring
  · unfold bound;omega

theorem population (h : ℕ) (large : 61 ≤ h) : ∃ r, r < 2^h ∧ StrictMono (index r h) ∧
    ∀ i < 3^h, let t:=index r h i
      128*6^h ≤ t ∧ t < 129*6^h ∧ t=2066241023243409176+2^61*(t/2^61) ∧
      ∀ l∈lowerForms, ∀ u∈upperForms, ∀ j ≤ h, ∀ k ≤ h,
        shortcutStep^[j] (value l t)≠shortcutStep^[k] (value u t) := by
  obtain ⟨r,w,hr,eq⟩:=representative h
  refine ⟨r,hr,index_strict r h,?_⟩
  intro i ilt
  obtain ⟨lo,hi⟩:=band hr ilt
  obtain ⟨v,phase,wide⟩:=lifted eq i
  let t:=index r h i
  change x t=31+2^h*v at phase
  have split : 2^h=2^61*2^(h-61) := by rw [←pow_add,show 61+(h-61)=h by omega]
  have phase61 : x t=31+2^61*(2^(h-61)*v) := by rw [phase,split,Nat.mul_assoc]
  refine ⟨lo,hi,RayFortyCofinalSeparation.address61 phase61,?_⟩
  intro l hl u hu j hj k hk
  rw [←RayFortyCofinalSeparation.lower_eq] at hl
  rw [←RayFortyCofinalSeparation.upper_eq] at hu
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hu
  rw [RayFortyCofinalSeparation.geometric phase a,RayFortyCofinalSeparation.geometric phase b]
  exact RayFortyRectangle.missed ha hb hj hk wide
#print axioms population
end CollatzConjecture.RayFortyMenuPopulation

namespace CollatzConjecture.RayFortyResidueDecoder
open RayFortyMenuControl (Node turn run lower upper Cyclic)
open Function
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000
abbrev m : ℕ := 31381059609
abbrev offset : ℕ := 40125677224
abbrev half : ℕ := 15690529805
private def block0 (r : ℕ) : ℕ := (if r < 868659784 then (if r < 506996855 then (if r < 434329892 then (if r < 237053128 then (if r=118526564 then 15221 else r) else (if r < 253498376 then (if r=237053128 then 30442 else r) else (if r=253498376 then 1019 else r))) else (if r < 474106256 then (if r=434329892 then 46909403 else r) else (if r < 506996752 then (if r=474106256 then 60884 else r) else (if r=506996752 then 2038 else r)))) else (if r < 760495283 then (if r < 529799150 then (if r=506996855 then 2141 else r) else (if r < 597268385 then (if r=529799150 then 31910858759 else r) else (if r=597268385 then 220264685648 else r))) else (if r < 760495468 then (if r=760495283 then 3212 else r) else (if r < 802325999 then (if r=760495468 then 3397 else r) else (if r=802325999 then 251850802871 else r))))) else (if r < 1034566274 then (if r < 990617201 then (if r < 935949919 then (if r=868659784 then 93818806 else r) else (if r < 971384885 then (if r=935949919 then 1162035155452 else r) else (if r=971384885 then 32352444494 else r))) else (if r < 1013993504 then (if r=990617201 then 157895915246 else r) else (if r < 1013993957 then (if r=1013993504 then 4076 else r) else (if r=1013993957 then 4529 else r)))) else (if r < 1162262033 then (if r < 1108354787 then (if r=1034566274 then 32415625883 else r) else (if r < 1162262006 then (if r=1108354787 then 32489414396 else r) else (if r=1162262006 then 539 else r))) else (if r < 1203488999 then (if r=1162262033 then 566 else r) else (if r < 1210430537 then (if r=1203488999 then 377776204307 else r) else (if r=1210430537 then 32591490146 else r))))))
private def block1 (r : ℕ) : ℕ := (if r < 1805233499 then (if r < 1506635402 then (if r < 1362097853 then (if r < 1295673263 then (if r=1229241899 then 220896659162 else r) else (if r < 1350039716 then (if r=1295673263 then 628916865443 else r) else (if r=1350039716 then 158255337761 else r))) else (if r < 1395234935 then (if r=1362097853 then 346553753552 else r) else (if r < 1412777861 then (if r=1395234935 then 315205831025 else r) else (if r=1412777861 then 32793837470 else r)))) else (if r < 1711712344 then (if r < 1520990936 then (if r=1506635402 then 167 else r) else (if r < 1551616478 then (if r=1520990936 then 6794 else r) else (if r=1551616478 then 32932676087 else r))) else (if r < 1737319568 then (if r=1711712344 then 221379129607 else r) else (if r < 1790853101 then (if r=1737319568 then 187637612 else r) else (if r=1790853101 then 33171912710 else r))))) else (if r < 1943509895 then (if r < 1896426107 then (if r < 1843767103 then (if r=1805233499 then 566664306461 else r) else (if r < 1871899838 then (if r=1843767103 then 409797542020 else r) else (if r=1871899838 then 2324070310904 else r))) else (if r < 1896438079 then (if r=1896426107 then 244619 else r) else (if r < 1940129171 then (if r=1896438079 then 256591 else r) else (if r=1940129171 then 158845427216 else r)))) else (if r < 2133479371 then (if r < 2069132548 then (if r=1943509895 then 943375298165 else r) else (if r < 2092852403 then (if r=2069132548 then 64831251766 else r) else (if r=2092852403 then 472808746538 else r))) else (if r < 2235580523 then (if r=2133479371 then 275197 else r) else (if r < 2379514913 then (if r=2235580523 then 10169 else r) else (if r=2379514913 then 33760574522 else r))))))
private def block2 (r : ℕ) : ℕ := (if r < 3353370785 then (if r < 2844658171 then (if r < 2709649640 then (if r < 2703795754 then (if r=2624965453 then 1207 else r) else (if r < 2707850249 then (if r=2703795754 then 2481807504865 else r) else (if r=2707850249 then 849996459692 else r))) else (if r < 2844639161 then (if r=2709649640 then 34090709249 else r) else (if r < 2844657119 then (if r=2844639161 then 366929 else r) else (if r=2844657119 then 384887 else r)))) else (if r < 3013270804 then (if r < 2915264843 then (if r=2844658171 then 385939 else r) else (if r < 2931662447 then (if r=2915264843 then 1415062947248 else r) else (if r=2931662447 then 3141037623347 else r))) else (if r < 3200219057 then (if r=3013270804 then 334 else r) else (if r < 3200240443 then (if r=3200219057 then 412796 else r) else (if r=3200240443 then 434182 else r))))) else (if r < 3486877937 then (if r < 3474639136 then (if r < 3423424688 then (if r=3353370785 then 15254 else r) else (if r < 3427582706 then (if r=3423424688 then 442758259214 else r) else (if r=3427582706 then 306777825593 else r))) else (if r < 3486784403 then (if r=3474639136 then 375275224 else r) else (if r < 3486785854 then (if r=3486784403 then 2 else r) else (if r=3486785854 then 1453 else r)))) else (if r < 3560371886 then (if r < 3492770705 then (if r=3486877937 then 93536 else r) else (if r < 3493053746 then (if r=3492770705 then 5986304 else r) else (if r=3493053746 then 6269345 else r))) else (if r < 3687534206 then (if r=3560371886 then 662562623675 else r) else (if r < 3697498292 then (if r=3687534206 then 819595084040 else r) else (if r=3697498292 then 27059 else r))))))
private def block3 (r : ℕ) : ℕ := (if r < 4266958742 then (if r < 3899250011 then (if r < 3850220027 then (if r < 3792876158 then (if r=3792845947 then 482971 else r) else (if r < 3792877561 then (if r=3792876158 then 513182 else r) else (if r=3792877561 then 514585 else r))) else (if r < 3879608159 then (if r=3850220027 then 66612339245 else r) else (if r < 3890269721 then (if r=3879608159 then 349071263858 else r) else (if r=3890269721 then 403485320 else r)))) else (if r < 4138265096 then (if r < 3937448180 then (if r=3899250011 then 412465610 else r) else (if r < 4017694405 then (if r=3937448180 then 1811 else r) else (if r=4017694405 then 445 else r))) else (if r < 4199963066 then (if r=4138265096 then 129662503532 else r) else (if r < 4266951691 then (if r=4199963066 then 223867380329 else r) else (if r=4266951691 then 543343 else r))))) else (if r < 4519906183 then (if r < 4397493671 then (if r < 4266985679 then (if r=4266958742 then 550394 else r) else (if r < 4266987257 then (if r=4266985679 then 577331 else r) else (if r=4266987257 then 578909 else r))) else (if r < 4430463727 then (if r=4397493671 then 4711556435021 else r) else (if r < 4519906157 then (if r=4430463727 then 98573642554 else r) else (if r=4519906157 then 452 else r)))) else (if r < 4938076295 then (if r < 4649047805 then (if r=4519906183 then 478 else r) else (if r < 4697538047 then (if r=4649047805 then 1937 else r) else (if r=4697538047 then 308047780934 else r))) else (if r < 5015440448 then (if r=4938076295 then 318748672385 else r) else (if r < 5037170813 then (if r=5015440448 then 36396500057 else r) else (if r=5037170813 then 977850018692 else r))))))
private def block4 (r : ℕ) : ℕ := (if r < 5689268921 then (if r < 5377485511 then (if r < 5249931175 then (if r < 5122714598 then (if r=5086519510 then 36467579119 else r) else (if r < 5249930906 then (if r=5122714598 then 154799 else r) else (if r=5249930906 then 2414 else r))) else (if r < 5292406714 then (if r=5249931175 then 2683 else r) else (if r < 5353434652 then (if r=5292406714 then 350484062413 else r) else (if r=5353434652 then 99496613479 else r)))) else (if r < 5512007546 then (if r < 5404348187 then (if r=5377485511 then 130901723947 else r) else (if r < 5407591508 then (if r=5404348187 then 68166467405 else r) else (if r=5407591508 then 4963615009730 else r))) else (if r < 5584056349 then (if r=5512007546 then 36893067155 else r) else (if r < 5663393923 then (if r=5584056349 then 36965115958 else r) else (if r=5663393923 then 131187632359 else r))))) else (if r < 5811324461 then (if r < 5775330041 then (if r < 5689316342 then (if r=5689268921 then 724457 else r) else (if r < 5761867931 then (if r=5689316342 then 771878 else r) else (if r=5761867931 then 696145179329 else r))) else (if r < 5806347218 then (if r=5775330041 then 99918508868 else r) else (if r < 5811307336 then (if r=5806347218 then 37187406827 else r) else (if r=5811307336 then 1 else r)))) else (if r < 5907284969 then (if r < 5846426576 then (if r=5811324461 then 17126 else r) else (if r < 5846485105 then (if r=5846426576 then 4769 else r) else (if r=5846485105 then 194132842759 else r))) else (if r < 5937342191 then (if r=5907284969 then 131431523405 else r) else (if r < 6002777101 then (if r=5937342191 then 37318401800 else r) else (if r=6002777101 then 100145955928 else r))))))
private def block5 (r : ℕ) : ℕ := (if r < 6764592583 then (if r < 6439217437 then (if r < 6400427537 then (if r < 6026541608 then (if r=6026541577 then 637 else r) else (if r < 6088381217 then (if r=6026541608 then 668 else r) else (if r=6088381217 then 37469440826 else r))) else (if r < 6400478519 then (if r=6400427537 then 815015 else r) else (if r < 6400480886 then (if r=6400478519 then 865997 else r) else (if r=6400480886 then 868364 else r)))) else (if r < 6626893763 then (if r < 6592407536 then (if r=6439217437 then 37820277046 else r) else (if r < 6596240507 then (if r=6592407536 then 29 else r) else (if r=6596240507 then 7067334652532 else r))) else (if r < 6663927347 then (if r=6626893763 then 69389012981 else r) else (if r < 6743986291 then (if r=6663927347 then 414617702264 else r) else (if r=6743986291 then 1 else r))))) else (if r < 6962578307 then (if r < 6916035059 then (if r < 6879838319 then (if r=6764592583 then 728528963590 else r) else (if r < 6904826743 then (if r=6879838319 then 681110495 else r) else (if r=6904826743 then 706098919 else r))) else (if r < 6935324986 then (if r=6916035059 then 717307235 else r) else (if r < 6949278272 then (if r=6935324986 then 310285567873 else r) else (if r=6949278272 then 750550448 else r)))) else (if r < 6973571708 then (if r < 6970988297 then (if r=6962578307 then 38343637916 else r) else (if r < 6973568803 then (if r=6970988297 then 38352047906 else r) else (if r=6973568803 then 1 else r))) else (if r < 6973571725 then (if r=6973571708 then 2906 else r) else (if r < 6973755874 then (if r=6973571725 then 2923 else r) else (if r=6973755874 then 187072 else r))))))
private def block6 (r : ℕ) : ℕ := (if r < 7585732199 then (if r < 7413843113 then (if r < 7137912869 then (if r < 7120743772 then (if r=7021569077 then 4953554 else r) else (if r < 7130964347 then (if r=7120743772 then 1325125247350 else r) else (if r=7130964347 then 69893083565 else r))) else (if r < 7394996584 then (if r=7137912869 then 132662151305 else r) else (if r < 7407114443 then (if r=7394996584 then 54118 else r) else (if r=7407114443 then 478123008578 else r)))) else (if r < 7573586453 then (if r < 7490617222 then (if r=7413843113 then 70175962331 else r) else (if r < 7523610239 then (if r=7490617222 then 67 else r) else (if r=7523610239 then 2 else r))) else (if r < 7585691894 then (if r=7573586453 then 70335705671 else r) else (if r < 7585704431 then (if r=7585691894 then 965942 else r) else (if r=7585704431 then 978479 else r))))) else (if r < 7754609926 then (if r < 7654314536 then (if r < 7585752316 then (if r=7585732199 then 1006247 else r) else (if r < 7585755122 then (if r=7585752316 then 1026364 else r) else (if r=7585755122 then 1029170 else r))) else (if r < 7700440054 then (if r=7654314536 then 980467162415 else r) else (if r < 7748409781 then (if r=7700440054 then 133224678490 else r) else (if r=7748409781 then 1 else r)))) else (if r < 7798500022 then (if r < 7780539442 then (if r=7754609926 then 1 else r) else (if r < 7795313473 then (if r=7780539442 then 806970640 else r) else (if r=7795313473 then 258843790345 else r))) else (if r < 7835848433 then (if r=7798500022 then 824931220 else r) else (if r < 7874896763 then (if r=7835848433 then 70597967651 else r) else (if r=7874896763 then 4025 else r))))))
private def block7 (r : ℕ) : ℕ := (if r < 8533903382 then (if r < 8106522281 then (if r < 8035388810 then (if r < 8003702801 then (if r=7933799897 then 39314859506 else r) else (if r < 8035388723 then (if r=8003702801 then 133527941237 else r) else (if r=8035388723 then 803 else r))) else (if r < 8066228267 then (if r=8035388810 then 890 else r) else (if r < 8079252382 then (if r=8066228267 then 196352585921 else r) else (if r=8079252382 then 290508788863 else r)))) else (if r < 8306206678 then (if r < 8135830397 then (if r=8106522281 then 102249701108 else r) else (if r < 8173385608 then (if r=8135830397 then 128 else r) else (if r=8173385608 then 175 else r))) else (if r < 8330297195 then (if r=8306206678 then 102449385505 else r) else (if r < 8495090885 then (if r=8330297195 then 39711356804 else r) else (if r=8495090885 then 196781448539 else r))))) else (if r < 8744617646 then (if r < 8642801897 then (if r < 8574081113 then (if r=8533903382 then 1086686 else r) else (if r < 8631473156 then (if r=8574081113 then 353765736812 else r) else (if r=8631473156 then 40012532765 else r))) else (if r < 8683608023 then (if r=8642801897 then 1044217768994 else r) else (if r < 8744039275 then (if r=8683608023 then 4238 else r) else (if r=8744039275 then 1210863100 else r)))) else (if r < 8845764278 then (if r < 8767196327 then (if r=8744617646 then 31 else r) else (if r < 8769727658 then (if r=8767196327 then 165672494372 else r) else (if r=8769727658 then 291199264139 else r))) else (if r < 8859399182 then (if r=8845764278 then 1312588103 else r) else (if r < 8859400040 then (if r=8859399182 then 192419 else r) else (if r=8859400040 then 193277 else r))))))
private def block8 (r : ℕ) : ℕ := (if r < 9414904205 then (if r < 9039812366 then (if r < 9006121009 then (if r < 8860927454 then (if r=8859400042 then 193279 else r) else (if r < 8947857727 then (if r=8860927454 then 197147285108 else r) else (if r=8947857727 then 134472096163 else r))) else (if r < 9037312991 then (if r=9006121009 then 40387180618 else r) else (if r < 9039812314 then (if r=9037312991 then 71799432209 else r) else (if r=9039812314 then 904 else r)))) else (if r < 9102390470 then (if r < 9077890117 then (if r=9039812366 then 956 else r) else (if r < 9082858133 then (if r=9077890117 then 17213720386 else r) else (if r=9082858133 then 2 else r))) else (if r < 9151521868 then (if r=9102390470 then 17238220739 else r) else (if r < 9376942805 then (if r=9151521868 then 17287352137 else r) else (if r=9376942805 then 2206051115435 else r))))) else (if r < 9565002956 then (if r < 9494325029 then (if r < 9466547024 then (if r=9414904205 then 354606559904 else r) else (if r < 9493366787 then (if r=9466547024 then 17602377293 else r) else (if r=9493366787 then 8 else r))) else (if r < 9511246739 then (if r=9494325029 then 1766833663133 else r) else (if r < 9557134028 then (if r=9511246739 then 103654425566 else r) else (if r=9557134028 then 40938193637 else r)))) else (if r < 9685694897 then (if r < 9600641306 then (if r=9565002956 then 40946062565 else r) else (if r < 9600717779 then (if r=9600641306 then 1222523 else r) else (if r=9600717779 then 1298996 else r))) else (if r < 9717919208 then (if r=9685694897 then 182672 else r) else (if r < 9738355490 then (if r=9717919208 then 17 else r) else (if r=9738355490 then 41119415099 else r))))))
private def block9 (r : ℕ) : ℕ := (if r < 10115979437 then (if r < 9899922302 then (if r < 9821415754 then (if r < 9768265993 then (if r=9768158513 then 2575844 else r) else (if r < 9768327121 then (if r=9768265993 then 2683324 else r) else (if r=9768327121 then 2744452 else r))) else (if r < 9873111718 then (if r=9821415754 then 17957246023 else r) else (if r < 9899922296 then (if r=9873111718 then 1861355628649 else r) else (if r=9899922296 then 101 else r)))) else (if r < 10037063984 then (if r < 9940340645 then (if r=9899922302 then 107 else r) else (if r < 10031274721 then (if r=9940340645 then 104083519472 else r) else (if r=10031274721 then 302715775 else r))) else (if r < 10037385080 then (if r=10037063984 then 41418123593 else r) else (if r < 10095307442 then (if r=10037385080 then 41418444689 else r) else (if r=10095307442 then 4284000107 else r))))) else (if r < 10241292185 then (if r < 10204695845 then (if r < 10123640941 then (if r=10115979437 then 2 else r) else (if r < 10173039020 then (if r=10123640941 then 41504700550 else r) else (if r=10173039020 then 72935158238 else r))) else (if r < 10210940507 then (if r=10204695845 then 41585755454 else r) else (if r < 10218606599 then (if r=10210940507 then 4399633172 else r) else (if r=10218606599 then 2 else r)))) else (if r < 10299358565 then (if r < 10245444347 then (if r=10241292185 then 4429984850 else r) else (if r < 10245445235 then (if r=10245444347 then 324749 else r) else (if r=10245445235 then 325637 else r))) else (if r < 10319757479 then (if r=10299358565 then 41680418174 else r) else (if r < 10357240115 then (if r=10319757479 then 1021665743 else r) else (if r=10357240115 then 1059148379 else r))))))
private def block10 (r : ℕ) : ℕ := (if r < 10461513646 then (if r < 10460354293 then (if r < 10454773072 then (if r < 10398000029 then (if r=10374052589 then 1075960853 else r) else (if r < 10415951932 then (if r=10398000029 then 1099908293 else r) else (if r=10415951932 then 230083369195 else r))) else (if r < 10460353205 then (if r=10454773072 then 41835832681 else r) else (if r < 10460353522 then (if r=10460353205 then 2 else r) else (if r=10460353522 then 319 else r)))) else (if r < 10460358020 then (if r < 10460354417 then (if r=10460354293 then 1090 else r) else (if r < 10460357588 then (if r=10460354417 then 1214 else r) else (if r=10460357588 then 4385 else r))) else (if r < 10460372471 then (if r=10460358020 then 4817 else r) else (if r < 10460647081 then (if r=10460372471 then 19268 else r) else (if r=10460647081 then 293878 else r))))) else (if r < 10539512822 then (if r < 10499862350 then (if r < 10465055212 then (if r=10461513646 then 1160443 else r) else (if r < 10465188650 then (if r=10465055212 then 4702009 else r) else (if r=10465188650 then 4835447 else r))) else (if r < 10536006701 then (if r=10499862350 then 5366 else r) else (if r < 10537690505 then (if r=10536006701 then 75653498 else r) else (if r=10537690505 then 77337302 else r)))) else (if r < 10696446521 then (if r < 10544852717 then (if r=10539512822 then 79159619 else r) else (if r < 10584813428 then (if r=10544852717 then 395 else r) else (if r=10584813428 then 700968124826 else r))) else (if r < 10706869304 then (if r=10696446521 then 104839625348 else r) else (if r < 10747013033 then (if r=10706869304 then 198993226958 else r) else (if r=10747013033 then 28379504 else r))))))
private def block11 (r : ℕ) : ℕ := (if r < 11256711049 then (if r < 11120764670 then (if r < 10798351106 then (if r < 10757116942 then (if r=10754971022 then 261803447894 else r) else (if r < 10769702411 then (if r=10757116942 then 296763739 else r) else (if r=10769702411 then 309349208 else r))) else (if r < 10995237202 then (if r=10798351106 then 1427 else r) else (if r < 11017646183 then (if r=10995237202 then 167900535247 else r) else (if r=11017646183 then 16817483 else r)))) else (if r < 11205547087 then (if r < 11166752069 then (if r=11120764670 then 105263943497 else r) else (if r < 11168112698 then (if r=11166752069 then 42547811678 else r) else (if r=11168112698 then 73930231916 else r))) else (if r < 11235194540 then (if r=11205547087 then 3766 else r) else (if r < 11235194558 then (if r=11235194540 then 359 else r) else (if r=11235194558 then 377 else r))))) else (if r < 11378556647 then (if r < 11336401979 then (if r < 11324135378 then (if r=11256711049 then 293686247530 else r) else (if r < 11326787846 then (if r=11324135378 then 419277910295 else r) else (if r=11326787846 then 262375264718 else r))) else (if r < 11360379680 then (if r=11336401979 then 74098521197 else r) else (if r < 11368418438 then (if r=11360379680 then 105503558507 else r) else (if r=11368418438 then 231035835701 else r)))) else (if r < 11622649015 then (if r < 11378598299 then (if r=11378556647 then 1467719 else r) else (if r < 11622614672 then (if r=11378598299 then 1509371 else r) else (if r=11622614672 then 2 else r))) else (if r < 11647408159 then (if r=11622649015 then 34345 else r) else (if r < 11651895130 then (if r=11647408159 then 1187054956 else r) else (if r=11651895130 then 1191541927 else r))))))
private def block12 (r : ℕ) : ℕ := (if r < 12053083085 then (if r < 11812345145 then (if r < 11726506694 then (if r < 11692970210 then (if r=11692852195 then 8581 else r) else (if r < 11708286428 then (if r=11692970210 then 388265685518 else r) else (if r=11708286428 then 1549380207269 else r))) else (if r < 11753772650 then (if r=11726506694 then 1266153491 else r) else (if r < 11812344815 then (if r=11753772650 then 105896951477 else r) else (if r=11812344815 then 5708 else r)))) else (if r < 11985920443 then (if r < 11814569938 then (if r=11812345145 then 6038 else r) else (if r < 11938159585 then (if r=11814569938 then 262863046810 else r) else (if r=11938159585 then 43319219194 else r))) else (if r < 12005554202 then (if r=11985920443 then 137510158879 else r) else (if r < 12053083027 then (if r=12005554202 then 200291911856 else r) else (if r=12053083027 then 1147 else r))))) else (if r < 12788867006 then (if r < 12377550491 then (if r < 12053083154 then (if r=12053083085 then 1205 else r) else (if r < 12099342401 then (if r=12053083154 then 1274 else r) else (if r=12099342401 then 294528878882 else r))) else (if r < 12742636328 then (if r=12377550491 then 43758610100 else r) else (if r < 12784876153 then (if r=12742636328 then 295172172809 else r) else (if r=12784876153 then 16 else r)))) else (if r < 12800923087 then (if r < 12789055700 then (if r=12788867006 then 3990869 else r) else (if r < 12789174311 then (if r=12789055700 then 4179563 else r) else (if r=12789174311 then 4298174 else r))) else (if r < 12878434874 then (if r=12800923087 then 1698043 else r) else (if r < 12918709340 then (if r=12878434874 then 75640554092 else r) else (if r=12918709340 then 546396722693 else r))))))
private def block13 (r : ℕ) : ℕ := (if r < 13760601817 then (if r < 13487972582 then (if r < 13400600735 then (if r < 12944760379 then (if r=12938601035 then 138462839471 else r) else (if r < 13046758642 then (if r=12944760379 then 44325819988 else r) else (if r=13046758642 then 232714175905 else r))) else (if r < 13416182563 then (if r=13400600735 then 358592256434 else r) else (if r < 13421786591 then (if r=13416182563 then 444770635 else r) else (if r=13421786591 then 201708144245 else r)))) else (if r < 13559718406 then (if r < 13529185166 then (if r=13487972582 then 2 else r) else (if r < 13555969487 then (if r=13529185166 then 1457057927180 else r) else (if r=13555969487 then 107699148314 else r))) else (if r < 13661222347 then (if r=13559718406 then 1291 else r) else (if r < 13688918335 then (if r=13661222347 then 1 else r) else (if r=13688918335 then 61057 else r))))) else (if r < 13915481903 then (if r < 13809653486 then (if r < 13788576067 then (if r=13760601817 then 4 else r) else (if r < 13804335595 then (if r=13788576067 then 327599172157 else r) else (if r=13804335595 then 1406879947 else r))) else (if r < 13832070118 then (if r=13809653486 then 1412197838 else r) else (if r < 13898082007 then (if r=13832070118 then 1434614470 else r) else (if r=13898082007 then 1500626359 else r)))) else (if r < 13947511748 then (if r < 13947137606 then (if r=13915481903 then 1677111641180 else r) else (if r < 13947143450 then (if r=13947137606 then 2 else r) else (if r=13947143450 then 5846 else r))) else (if r < 13947529441 then (if r=13947511748 then 374144 else r) else (if r < 13960307140 then (if r=13947529441 then 391837 else r) else (if r=13960307140 then 1609 else r))))))
private def block14 (r : ℕ) : ℕ := (if r < 14855291560 then (if r < 14334569510 then (if r < 14073219389 then (if r < 14063251994 then (if r=14058740227 then 13 else r) else (if r < 14065414208 then (if r=14063251994 then 45444311603 else r) else (if r=14065414208 then 3309076673153 else r))) else (if r < 14074919911 then (if r=14073219389 then 45454278998 else r) else (if r < 14241487544 then (if r=14074919911 then 76837039129 else r) else (if r=14241487544 then 2650250494700 else r)))) else (if r < 14723353921 then (if r < 14357970920 then (if r=14334569510 then 11417 else r) else (if r < 14567242019 then (if r=14357970920 then 3179 else r) else (if r=14567242019 then 140091480455 else r))) else (if r < 14789993168 then (if r=14723353921 then 1375339 else r) else (if r < 14789993651 then (if r=14789993168 then 108236 else r) else (if r=14789993651 then 108719 else r))))) else (if r < 15008948065 then (if r < 14978699957 then (if r < 14855291561 then (if r=14855291560 then 19 else r) else (if r < 14878282378 then (if r=14855291561 then 20 else r) else (if r=14878282378 then 46259341987 else r))) else (if r < 14981234444 then (if r=14978699957 then 77740819175 else r) else (if r < 14981234447 then (if r=14981234444 then 134 else r) else (if r=14981234447 then 137 else r)))) else (if r < 15109399073 then (if r < 15046912082 then (if r=15008948065 then 391581663373 else r) else (if r < 15093205384 then (if r=15046912082 then 454073663 else r) else (if r=15093205384 then 500366965 else r))) else (if r < 15171504632 then (if r=15109399073 then 2 else r) else (if r < 15214329434 then (if r=15171504632 then 2052728 else r) else (if r=15214329434 then 46595389043 else r))))))
private def block15 (r : ℕ) : ℕ := (if r < 15479636219 then (if r < 15368166521 then (if r < 15301712062 then (if r < 15250098691 then (if r=15214690667 then 46595750276 else r) else (if r < 15279853324 then (if r=15250098691 then 1396016721487 else r) else (if r=15279853324 then 4819500121 else r))) else (if r < 15308602786 then (if r=15301712062 then 4841358859 else r) else (if r < 15311728511 then (if r=15308602786 then 4848249583 else r) else (if r=15311728511 then 46692788120 else r)))) else (if r < 15402915278 then (if r < 15368167853 then (if r=15368166521 then 487124 else r) else (if r < 15400880108 then (if r=15368167853 then 488456 else r) else (if r=15400880108 then 266449356980 else r))) else (if r < 15411021817 then (if r=15402915278 then 46783974887 else r) else (if r < 15454098017 then (if r=15411021817 then 4950668614 else r) else (if r=15454098017 then 44 else r))))) else (if r < 15535860173 then (if r < 15509410838 then (if r < 15496819562 then (if r=15479636219 then 1532498615 else r) else (if r < 15509219852 then (if r=15496819562 then 2 else r) else (if r=15509219852 then 2 else r))) else (if r < 15524967167 then (if r=15509410838 then 46890470447 else r) else (if r < 15529877545 then (if r=15524967167 then 5064613964 else r) else (if r=15529877545 then 1582739941 else r)))) else (if r < 15597000044 then (if r < 15561078884 then (if r=15535860173 then 1588722569 else r) else (if r < 15590626946 then (if r=15561078884 then 1613941280 else r) else (if r=15590626946 then 517687580690 else r))) else (if r < 15608381923 then (if r=15597000044 then 1649862440 else r) else (if r < 15684252158 then (if r=15608381923 then 1661244319 else r) else (if r=15684252158 then 47065311767 else r))))))
private def block16 (r : ℕ) : ℕ := (if r < 16305150754 then (if r < 16070777446 then (if r < 15939439595 then (if r < 15856101647 then (if r=15817279076 then 593 else r) else (if r < 15868319651 then (if r=15856101647 then 1490765903270 else r) else (if r=15868319651 then 22832 else r))) else (if r < 15989163997 then (if r=15939439595 then 278 else r) else (if r < 16070777369 then (if r=15989163997 then 110132342824 else r) else (if r=16070777369 then 1529 else r)))) else (if r < 16249425218 then (if r < 16158504764 then (if r=16070777446 then 1606 else r) else (if r < 16185838405 then (if r=16158504764 then 581017577726 else r) else (if r=16185838405 then 78947957623 else r))) else (if r < 16271660821 then (if r=16249425218 then 2825 else r) else (if r < 16291505933 then (if r=16271660821 then 283 else r) else (if r=16291505933 then 11255039576 else r))))) else (if r < 16526469275 then (if r < 16371578731 then (if r < 16342024643 then (if r=16305150754 then 110448329581 else r) else (if r < 16346771216 then (if r=16342024643 then 70364105 else r) else (if r=16346771216 then 350 else r))) else (if r < 16485228530 then (if r=16371578731 then 173276876776 else r) else (if r < 16513382117 then (if r=16485228530 then 47866288139 else r) else (if r=16513382117 then 11476915760 else r)))) else (if r < 16660594390 then (if r < 16528613516 then (if r=16526469275 then 25226225 else r) else (if r < 16612413356 then (if r=16528613516 then 11492147159 else r) else (if r=16612413356 then 204898771010 else r))) else (if r < 16736956006 then (if r=16660594390 then 79422713608 else r) else (if r < 16771384552 then (if r=16736956006 then 236404373269 else r) else (if r=16771384552 then 11734918195 else r))))))
private def block17 (r : ℕ) : ℕ := (if r < 17433922006 then (if r < 17067897449 then (if r < 17004602969 then (if r < 16972458878 then (if r=16831273007 then 5096 else r) else (if r < 16972566295 then (if r=16972458878 then 1717229 else r) else (if r=16972566295 then 1824646 else r))) else (if r < 17044454929 then (if r=17004602969 then 111147781796 else r) else (if r < 17067834971 then (if r=17044454929 then 424998229846 else r) else (if r=17067834971 then 2201579 else r)))) else (if r < 17290639333 then (if r < 17148162226 then (if r=17067897449 then 2264057 else r) else (if r < 17242379216 then (if r=17148162226 then 707531473624 else r) else (if r=17242379216 then 48623438825 else r))) else (if r < 17290650026 then (if r=17290639333 then 206398 else r) else (if r < 17367215197 then (if r=17290650026 then 217091 else r) else (if r=17367215197 then 7627 else r))))) else (if r < 17437145636 then (if r < 17433973523 then (if r < 17433922814 then (if r=17433922006 then 1 else r) else (if r < 17433968773 then (if r=17433922814 then 809 else r) else (if r=17433968773 then 46768 else r))) else (if r < 17436915157 then (if r=17433973523 then 51518 else r) else (if r < 17437016519 then (if r=17436915157 then 2993152 else r) else (if r=17437016519 then 3094514 else r)))) else (if r < 17635664665 then (if r < 17539278293 then (if r=17437145636 then 3223631 else r) else (if r < 17630333884 then (if r=17539278293 then 12872 else r) else (if r=17630333884 then 174535631929 else r))) else (if r < 17640154810 then (if r=17635664665 then 201742660 else r) else (if r < 17715589379 then (if r=17640154810 then 206232805 else r) else (if r=17715589379 then 237383006642 else r))))))
private def block18 (r : ℕ) : ℕ := (if r < 18079624628 then (if r < 17978880665 then (if r < 17950482883 then (if r < 17895715454 then (if r=17764155593 then 289733338871 else r) else (if r < 17905761668 then (if r=17895715454 then 268944192326 else r) else (if r=17905761668 then 49286821277 else r))) else (if r < 17950482896 then (if r=17950482883 then 226 else r) else (if r < 17950482908 then (if r=17950482896 then 239 else r) else (if r=17950482908 then 251 else r)))) else (if r < 18017954522 then (if r < 18011545100 then (if r=17978880665 then 206265238319 else r) else (if r < 18012242018 then (if r=18011545100 then 174916843145 else r) else (if r=18012242018 then 80774361236 else r))) else (if r < 18039298828 then (if r=18017954522 then 49399014131 else r) else (if r < 18079624541 then (if r=18039298828 then 154023890467 else r) else (if r=18079624541 then 1721 else r))))) else (if r < 18596192035 then (if r < 18258098321 then (if r < 18155780234 then (if r=18079624628 then 1808 else r) else (if r < 18209115211 then (if r=18155780234 then 34427440772 else r) else (if r=18209115211 then 488925009346 else r))) else (if r < 18303043736 then (if r=18258098321 then 332068694411 else r) else (if r < 18578194825 then (if r=18303043736 then 34574704274 else r) else (if r=18578194825 then 49959254434 else r)))) else (if r < 19022493478 then (if r < 18691918355 then (if r=18596192035 then 8563 else r) else (if r < 18988650058 then (if r=18691918355 then 50072977964 else r) else (if r=18988650058 then 3533667326266 else r))) else (if r < 19072826096 then (if r=19022493478 then 207308851132 else r) else (if r < 19201314343 then (if r=19072826096 then 364264481795 else r) else (if r=19201314343 then 2476777 else r))))))
private def block19 (r : ℕ) : ℕ := (if r < 19755004265 then (if r < 19536531986 then (if r < 19394087026 then (if r < 19289933801 then (if r=19201384631 then 2547065 else r) else (if r < 19371372749 then (if r=19289933801 then 82052053019 else r) else (if r=19371372749 then 348299 else r))) else (if r < 19407901553 then (if r=19394087026 then 239061504289 else r) else (if r < 19452334924 then (if r=19407901553 then 207694259207 else r) else (if r=19452334924 then 1 else r)))) else (if r < 19737341138 then (if r < 19536654242 then (if r=19536531986 then 5366648 else r) else (if r < 19642831508 then (if r=19536654242 then 5488904 else r) else (if r=19642831508 then 35914492046 else r))) else (if r < 19743790945 then (if r=19737341138 then 1118074427453 else r) else (if r < 19746223436 then (if r=19743790945 then 51124850554 else r) else (if r=19746223436 then 3722711257298 else r))))) else (if r < 20062549442 then (if r < 19977570361 then (if r < 19758445003 then (if r=19755004265 then 51136063874 else r) else (if r < 19799844599 then (if r=19758445003 then 64 else r) else (if r=19799844599 then 209 else r))) else (if r < 20011930753 then (if r=19977570361 then 176882868406 else r) else (if r < 20032333816 then (if r=20011930753 then 522108884497 else r) else (if r=20032333816 then 2119 else r)))) else (if r < 20132679887 then (if r < 20074127968 then (if r=20062549442 then 605431550 else r) else (if r < 20124273845 then (if r=20074127968 then 82836247186 else r) else (if r=20124273845 then 667155953 else r))) else (if r < 20229474863 then (if r=20132679887 then 302562216368 else r) else (if r < 20231958871 then (if r=20229474863 then 8606860193 else r) else (if r=20231958871 then 1 else r))))))
private def block20 (r : ℕ) : ℕ := (if r < 20660700127 then (if r < 20533377253 then (if r < 20446153174 then (if r < 20397981907 then (if r=20247281882 then 83009401100 else r) else (if r < 20437213198 then (if r=20397981907 then 177303279952 else r) else (if r=20437213198 then 4 else r))) else (if r < 20490888694 then (if r=20446153174 then 51827212783 else r) else (if r < 20491833521 then (if r=20490888694 then 649498 else r) else (if r=20491833521 then 2 else r)))) else (if r < 20574662801 then (if r < 20533377503 then (if r=20533377253 then 91336 else r) else (if r < 20574609061 then (if r=20533377503 then 91586 else r) else (if r=20574609061 then 1287922 else r))) else (if r < 20574689624 then (if r=20574662801 then 1341662 else r) else (if r < 20574693365 then (if r=20574689624 then 1368485 else r) else (if r=20574693365 then 1372226 else r))))) else (if r < 20799833104 then (if r < 20727606608 then (if r < 20682864101 then (if r=20660700127 then 52041759736 else r) else (if r < 20706503393 then (if r=20682864101 then 491398758236 else r) else (if r=20706503393 then 2110319921 else r))) else (if r < 20748519523 then (if r=20727606608 then 177632904653 else r) else (if r < 20796000058 then (if r=20748519523 then 1 else r) else (if r=20796000058 then 2199816586 else r)))) else (if r < 20847123011 then (if r < 20811175897 then (if r=20799833104 then 1 else r) else (if r < 20831903864 then (if r=20811175897 then 2214992425 else r) else (if r=20831903864 then 460166738390 else r))) else (if r < 20909546144 then (if r=20847123011 then 2250939539 else r) else (if r < 20920706407 then (if r=20909546144 then 83671665362 else r) else (if r=20920706407 then 1 else r))))))
private def block21 (r : ℕ) : ℕ := (if r < 21031087634 then (if r < 20920853345 then (if r < 20920708586 then (if r < 20920707013 then (if r=20920706951 then 545 else r) else (if r < 20920707044 then (if r=20920707013 then 607 else r) else (if r=20920707044 then 638 else r))) else (if r < 20920716040 then (if r=20920708586 then 2180 else r) else (if r < 20920745045 then (if r=20920716040 then 9634 else r) else (if r=20920745045 then 38639 else r)))) else (if r < 20930110424 then (if r < 20921294162 then (if r=20920853345 then 146939 else r) else (if r < 20923027292 then (if r=20921294162 then 587756 else r) else (if r=20923027292 then 2320886 else r))) else (if r < 20958533155 then (if r=20930110424 then 9404018 else r) else (if r < 20959375057 then (if r=20958533155 then 37826749 else r) else (if r=20959375057 then 38668651 else r))))) else (if r < 21131956937 then (if r < 21075381010 then (if r < 21038753065 then (if r=21031087634 then 993843935513 else r) else (if r < 21064036321 then (if r=21038753065 then 52419812674 else r) else (if r=21064036321 then 14189752 else r))) else (if r < 21088110341 then (if r=21075381010 then 154674604 else r) else (if r < 21112379867 then (if r=21088110341 then 20 else r) else (if r=21112379867 then 115255558694 else r)))) else (if r < 21308127065 then (if r < 21236777243 then (if r=21131956937 then 178037254982 else r) else (if r < 21293303348 then (if r=21236777243 then 40589 else r) else (if r=21293303348 then 1883 else r))) else (if r < 21318885329 then (if r=21308127065 then 170 else r) else (if r < 21358200680 then (if r=21318885329 then 146843123765 else r) else (if r=21358200680 then 233 else r))))))
private def block22 (r : ℕ) : ℕ := (if r < 22390830172 then (if r < 21850863029 then (if r < 21596702212 then (if r < 21514233884 then (if r=21502101311 then 366693757010 else r) else (if r < 21596702075 then (if r=21514233884 then 593527478 else r) else (if r=21596702075 then 2717 else r))) else (if r < 21596702377 then (if r=21596702212 then 2854 else r) else (if r < 21740201005 then (if r=21596702377 then 3019 else r) else (if r=21740201005 then 147264439441 else r)))) else (if r < 22085030882 then (if r < 21990474404 then (if r=21850863029 then 210137220683 else r) else (if r < 22082967881 then (if r=21990474404 then 335801070494 else r) else (if r=22082967881 then 8 else r))) else (if r < 22085116960 then (if r=22085030882 then 2063009 else r) else (if r < 22184990477 then (if r=22085116960 then 2149087 else r) else (if r=22184990477 then 163079 else r))))) else (if r < 22513422098 then (if r < 22468049936 then (if r < 22411093421 then (if r=22390830172 then 179296128217 else r) else (if r < 22411094174 then (if r=22411093421 then 6779 else r) else (if r=22411094174 then 7532 else r))) else (if r < 22468514548 then (if r=22468049936 then 116611228763 else r) else (if r < 22471851671 then (if r=22468514548 then 53849574157 else r) else (if r=22471851671 then 206 else r)))) else (if r < 22875148037 then (if r < 22570830713 then (if r=22513422098 then 587372495060 else r) else (if r < 22648270756 then (if r=22570830713 then 2 else r) else (if r=22648270756 then 838555820590 else r))) else (if r < 23118175585 then (if r=22875148037 then 2094025082231 else r) else (if r < 23213690477 then (if r=23118175585 then 10 else r) else (if r=23213690477 then 54594750086 else r))))))
private def block23 (r : ℕ) : ℕ := (if r < 23417578813 then (if r < 23374601702 then (if r < 23294816318 then (if r < 23245229341 then (if r=23219454329 then 2298747923 else r) else (if r < 23245298030 then (if r=23245229341 then 1 else r) else (if r=23245298030 then 68690 else r))) else (if r < 23303790260 then (if r=23294816318 then 2374109912 else r) else (if r < 23320309070 then (if r=23303790260 then 2383083854 else r) else (if r=23320309070 then 54701368679 else r)))) else (if r < 23385704390 then (if r < 23374613065 then (if r=23374601702 then 232199 else r) else (if r < 23374613731 then (if r=23374613065 then 243562 else r) else (if r=23374613731 then 244228 else r))) else (if r < 23396040713 then (if r=23385704390 then 17162 else r) else (if r < 23412572885 then (if r=23396040713 then 2475334307 else r) else (if r=23412572885 then 2491866479 else r))))) else (if r < 23660249602 then (if r < 23624689630 then (if r < 23453013388 then (if r=23417578813 then 22 else r) else (if r < 23618580628 then (if r=23453013388 then 2532306982 else r) else (if r=23618580628 then 745382951635 else r))) else (if r < 23629139876 then (if r=23624689630 then 11416 else r) else (if r < 23660249597 then (if r=23629139876 then 525726093620 else r) else (if r=23660249597 then 134 else r)))) else (if r < 23720681783 then (if r < 23679549803 then (if r=23660249602 then 139 else r) else (if r < 23685111803 then (if r=23679549803 then 86441669021 else r) else (if r=23685111803 then 55066171412 else r))) else (if r < 23836282771 then (if r=23720681783 then 149244920219 else r) else (if r < 23876319170 then (if r=23836282771 then 5627519788 else r) else (if r=23876319170 then 86638438388 else r))))))
private def block24 (r : ℕ) : ℕ := (if r < 24335849471 then (if r < 24176812952 then (if r < 24074940545 then (if r < 23958541124 then (if r=23947220863 then 5738457880 else r) else (if r < 23971840886 then (if r=23958541124 then 55339600733 else r) else (if r=23971840886 then 275020317758 else r))) else (if r < 24106166054 then (if r=24074940545 then 5866177562 else r) else (if r < 24106166308 then (if r=24106166054 then 2294 else r) else (if r=24106166308 then 2548 else r)))) else (if r < 24278757608 then (if r < 24192831289 then (if r=24176812952 then 912323 else r) else (if r < 24212757269 then (if r=24192831289 then 55573890898 else r) else (if r=24212757269 then 212499114923 else r))) else (if r < 24278820281 then (if r=24278757608 then 118421936435 else r) else (if r < 24301515827 then (if r=24278820281 then 651900012461 else r) else (if r=24301515827 then 2754453701810 else r))))) else (if r < 24408987383 then (if r < 24407491232 then (if r < 24400050632 then (if r=24335849471 then 103199 else r) else (if r < 24407490809 then (if r=24400050632 then 55781110241 else r) else (if r=24407490809 then 2 else r))) else (if r < 24407514191 then (if r=24407491232 then 425 else r) else (if r < 24407516566 then (if r=24407514191 then 23384 else r) else (if r=24407516566 then 25759 else r)))) else (if r < 24460169669 then (if r < 24409038064 then (if r=24408987383 then 1496576 else r) else (if r < 24460168951 then (if r=24409038064 then 1547257 else r) else (if r=24460168951 then 6436 else r))) else (if r < 24508362137 then (if r=24460169669 then 7154 else r) else (if r < 24513036965 then (if r=24508362137 then 100871330 else r) else (if r=24513036965 then 105546158 else r))))))
private def block25 (r : ℕ) : ℕ := (if r < 25601752457 then (if r < 24795087410 then (if r < 24699153656 then (if r < 24665771246 then (if r=24548324494 then 118691503321 else r) else (if r < 24699153653 then (if r=24665771246 then 113 else r) else (if r=24699153653 then 152 else r))) else (if r < 24761951693 then (if r=24699153656 then 155 else r) else (if r < 24789703913 then (if r=24761951693 then 464096786219 else r) else (if r=24789703913 then 37839338 else r)))) else (if r < 25390191419 then (if r < 25150548113 then (if r=24795087410 then 244462504673 else r) else (if r < 25363324637 then (if r=25150548113 then 22423310 else r) else (if r=25363324637 then 276411801509 else r))) else (if r < 25569752306 then (if r=25390191419 then 747154562426 else r) else (if r < 25579141109 then (if r=25569752306 then 32 else r) else (if r=25579141109 then 44 else r))))) else (if r < 25957218431 then (if r < 25756869748 then (if r < 25601846174 then (if r=25601752457 then 3302369 else r) else (if r < 25679314985 then (if r=25601846174 then 3396086 else r) else (if r=25679314985 then 88441434203 else r))) else (if r < 25889520758 then (if r=25756869748 then 151281108184 else r) else (if r < 25936446565 then (if r=25889520758 then 88651639976 else r) else (if r=25936446565 then 1 else r)))) else (if r < 25977842693 then (if r < 25957218556 then (if r=25957218431 then 45668 else r) else (if r < 25977834335 then (if r=25957218556 then 45793 else r) else (if r=25977834335 then 643961 else r))) else (if r < 25977861205 then (if r=25977842693 then 652319 else r) else (if r < 25977876487 then (if r=25977861205 then 670831 else r) else (if r=25977876487 then 686113 else r))))))
private def block26 (r : ℕ) : ℕ := (if r < 26407528619 then (if r < 26233852934 then (if r < 26071401773 then (if r < 26031961855 then (if r=26023582763 then 653644774943 else r) else (if r < 26050822796 then (if r=26031961855 then 245699379118 else r) else (if r=26050822796 then 11441 else r))) else (if r < 26093517284 then (if r=26071401773 then 2065840276358 else r) else (if r < 26222547965 then (if r=26093517284 then 465428351810 else r) else (if r=26222547965 then 7094876 else r)))) else (if r < 26256508273 then (if r < 26234584975 then (if r=26233852934 then 89 else r) else (if r < 26246719738 then (if r=26234584975 then 10 else r) else (if r=26246719738 then 57627779347 else r))) else (if r < 26344593337 then (if r=26256508273 then 89018627491 else r) else (if r < 26365389425 then (if r=26344593337 then 85 else r) else (if r=26365389425 then 3765860900 else r))))) else (if r < 26887908467 then (if r < 26601198815 then (if r < 26441580460 then (if r=26407528619 then 3808000094 else r) else (if r < 26510313566 then (if r=26441580460 then 183346878505 else r) else (if r=26510313566 then 3910785041 else r))) else (if r < 26646233390 then (if r=26601198815 then 4001670290 else r) else (if r < 26732013745 then (if r=26646233390 then 434600008307 else r) else (if r=26732013745 then 4 else r)))) else (if r < 26968320998 then (if r < 26926455638 then (if r=26887908467 then 560365921820 else r) else (if r < 26926455640 then (if r=26926455638 then 101 else r) else (if r=26926455640 then 103 else r))) else (if r < 26975945161 then (if r=26968320998 then 309397857479 else r) else (if r < 27119436812 then (if r=26975945161 then 1 else r) else (if r=27119436812 then 2582 else r))))))
private def block27 (r : ℕ) : ℕ := (if r < 27577152134 then (if r < 27377836670 then (if r < 27322444694 then (if r < 27227385278 then (if r=27172001609 then 1470700743623 else r) else (if r < 27249617597 then (if r=27227385278 then 14948873 else r) else (if r=27249617597 then 5 else r))) else (if r < 27369236294 then (if r=27322444694 then 2 else r) else (if r < 27377836337 then (if r=27369236294 then 184274534339 else r) else (if r=27377836337 then 121781 else r)))) else (if r < 27520654603 then (if r < 27387147482 then (if r=27377836670 then 122114 else r) else (if r < 27399319211 then (if r=27387147482 then 498103041617 else r) else (if r=27399319211 then 11 else r))) else (if r < 27520654607 then (if r=27520654603 then 67 else r) else (if r < 27521203634 then (if r=27520654607 then 71 else r) else (if r=27521203634 then 8 else r))))) else (if r < 27748234529 then (if r < 27664140236 then (if r < 27608671190 then (if r=27577152134 then 655198344314 else r) else (if r < 27650911367 then (if r=27608671190 then 2813759894 else r) else (if r=27650911367 then 2856000071 else r))) else (if r < 27711821249 then (if r=27664140236 then 2869228940 else r) else (if r < 27728000077 then (if r=27711821249 then 184617119294 else r) else (if r=27728000077 then 2933088781 else r)))) else (if r < 27796164014 then (if r < 27778913063 then (if r=27748234529 then 2953323233 else r) else (if r < 27778914998 then (if r=27778913063 then 432944 else r) else (if r=27778914998 then 434879 else r))) else (if r < 27809408378 then (if r=27796164014 then 3001252718 else r) else (if r < 27841287718 then (if r=27809408378 then 435763183295 else r) else (if r=27841287718 then 1377226850905 else r))))))
private def block28 (r : ℕ) : ℕ := (if r < 28085381761 then (if r < 27920614639 then (if r < 27895023496 then (if r < 27894286900 then (if r=27894275209 then 1 else r) else (if r < 27894288053 then (if r=27894286900 then 11692 else r) else (if r=27894288053 then 12845 else r))) else (if r < 27895058882 then (if r=27895023496 then 748288 else r) else (if r < 27920614280 then (if r=27895058882 then 783674 else r) else (if r=27920614280 then 3218 else r)))) else (if r < 27950608217 then (if r < 27944710873 then (if r=27920614639 then 3577 else r) else (if r < 27947048287 then (if r=27944710873 then 50435665 else r) else (if r=27947048287 then 52773079 else r))) else (if r < 27977248691 then (if r=27950608217 then 263 else r) else (if r < 28040106631 then (if r=27977248691 then 467312083217 else r) else (if r=28040106631 then 76 else r))))) else (if r < 28480100359 then (if r < 28265803861 then (if r < 28117480454 then (if r=28085381761 then 18919669 else r) else (if r < 28149839822 then (if r=28117480454 then 26 else r) else (if r=28149839822 then 153674078258 else r))) else (if r < 28325643461 then (if r=28265803861 then 11211655 else r) else (if r < 28385625514 then (if r=28325643461 then 38785996664 else r) else (if r=28385625514 then 373577281213 else r)))) else (if r < 28706510732 then (if r < 28637739539 then (if r=28480100359 then 22 else r) else (if r < 28669139020 then (if r=28637739539 then 60018799148 else r) else (if r=28669139020 then 22834 else r))) else (if r < 28726230691 then (if r=28706510732 then 122849689559 else r) else (if r < 28801803787 then (if r=28726230691 then 1032920138179 else r) else (if r=28801803787 then 3547438 else r))))))
private def block29 (r : ℕ) : ℕ := (if r < 28991129212 then (if r < 28894294114 then (if r < 28807822292 then (if r < 28802076947 then (if r=28801971515 then 3715166 else r) else (if r < 28807456274 then (if r=28802076947 then 3820598 else r) else (if r=28807456274 then 47 else r))) else (if r < 28845121292 then (if r=28807822292 then 5 else r) else (if r < 28873224517 then (if r=28845121292 then 436798896209 else r) else (if r=28873224517 then 1882930450 else r)))) else (if r < 28979628578 then (if r < 28934900702 then (if r=28894294114 then 1904000047 else r) else (if r < 28959176222 then (if r=28934900702 then 123078079529 else r) else (if r=28959176222 then 1968882155 else r))) else (if r < 28979629865 then (if r=28979628578 then 288629 else r) else (if r < 28979629868 then (if r=28979629865 then 289916 else r) else (if r=28979629868 then 289919 else r))))) else (if r < 29224645721 then (if r < 29111852330 then (if r < 29056536677 then (if r=28991129212 then 2000835145 else r) else (if r < 29057059124 then (if r=29056536677 then 2 else r) else (if r=29057059124 then 522449 else r))) else (if r < 29134484038 then (if r=29111852330 then 311541388811 else r) else (if r < 29205340172 then (if r=29134484038 then 280182960910 else r) else (if r=29205340172 then 17 else r)))) else (if r < 29446617743 then (if r < 29344115510 then (if r=29224645721 then 60605705330 else r) else (if r < 29417812607 then (if r=29344115510 then 25857331109 else r) else (if r=29417812607 then 25931028206 else r))) else (if r < 29446707842 then (if r=29446617743 then 2660579 else r) else (if r < 29446743539 then (if r=29446707842 then 2750678 else r) else (if r=29446743539 then 2786375 else r))))))
private def block30 (r : ℕ) : ℕ := (if r < 30017896130 then (if r < 29853351535 then (if r < 29699766899 then (if r < 29546440429 then (if r=29446822613 then 2865449 else r) else (if r < 29579986336 then (if r=29546440429 then 92308559647 else r) else (if r=29579986336 then 216472 else r))) else (if r < 29710583120 then (if r=29699766899 then 314 else r) else (if r < 29756564756 then (if r=29710583120 then 38 else r) else (if r=29756564756 then 92518683974 else r)))) else (if r < 29930579984 then (if r < 29890350341 then (if r=29853351535 then 19392998332 else r) else (if r < 29908624358 then (if r=29890350341 then 26403565940 else r) else (if r=29908624358 then 19448271155 else r))) else (if r < 29940163183 then (if r=29930579984 then 11 else r) else (if r < 29943450350 then (if r=29940163183 then 971371951453 else r) else (if r=29943450350 then 40403803553 else r))))) else (if r < 30091568278 then (if r < 30091431698 then (if r < 30026230847 then (if r=30017896130 then 783163326746 else r) else (if r < 30038034239 then (if r=30026230847 then 61407290456 else r) else (if r=30038034239 then 61419093848 else r))) else (if r < 30091491764 then (if r=30091431698 then 1773719 else r) else (if r < 30091515562 then (if r=30091491764 then 1833785 else r) else (if r=30091515562 then 1857583 else r)))) else (if r < 30127142063 then (if r < 30120090077 then (if r=30091568278 then 1910299 else r) else (if r < 30120090083 then (if r=30120090077 then 236 else r) else (if r=30120090083 then 242 else r))) else (if r < 30180344737 then (if r=30127142063 then 941465225 else r) else (if r < 30186410768 then (if r=30180344737 then 144958 else r) else (if r=30186410768 then 1000733930 else r))))))
private def block31 (r : ℕ) : ℕ := (if r < 30559706648 then (if r < 30422653436 then (if r < 30344212295 then (if r < 30267408617 then (if r=30218798143 then 1 else r) else (if r < 30298063040 then (if r=30267408617 then 26 else r) else (if r=30298063040 then 61679122649 else r))) else (if r < 30347938307 then (if r=30344212295 then 12910290290 else r) else (if r < 30399436108 then (if r=30347938307 then 2 else r) else (if r=30399436108 then 12965514103 else r)))) else (if r < 30540413249 then (if r < 30435332465 then (if r=30422653436 then 26935869035 else r) else (if r < 30500197382 then (if r=30435332465 then 182 else r) else (if r=30500197382 then 2792033442974 else r))) else (if r < 30540413254 then (if r=30540413249 then 152 else r) else (if r < 30540413258 then (if r=30540413254 then 157 else r) else (if r=30540413258 then 161 else r))))) else (if r < 30746607425 then (if r < 30617205572 then (if r < 30603424124 then (if r=30559706648 then 9639000242 else r) else (if r < 30606218633 then (if r=30603424124 then 9682717718 else r) else (if r=30606218633 then 2 else r))) else (if r < 30635704975 then (if r=30617205572 then 9696499166 else r) else (if r < 30746125781 then (if r=30635704975 then 13201782970 else r) else (if r=30746125781 then 62127185390 else r)))) else (if r < 30780702173 then (if r < 30750574843 then (if r=30746607425 then 62127667034 else r) else (if r < 30750574846 then (if r=30750574843 then 118 else r) else (if r=30750574846 then 121 else r))) else (if r < 30822043634 then (if r=30780702173 then 72479 else r) else (if r < 30824234113 then (if r=30822043634 then 9901337228 else r) else (if r=30824234113 then 13 else r))))))
private def block32 (r : ℕ) : ℕ := (if r < 31065817226 then (if r < 30908196037 then (if r < 30864498958 then (if r < 30862635952 then (if r=30833490968 then 6426000161 else r) else (if r=30862635952 then 6455145145 else r)) else (if r < 30908196035 then (if r=30864498958 then 1 else r) else (if r=30908196035 then 89 else r))) else (if r < 30993639121 then (if r < 30960736429 then (if r=30908196037 then 91 else r) else (if r=30960736429 then 76 else r)) else (if r < 31008382292 then (if r=30993639121 then 1 else r) else (if r < 31059755090 then (if r=31008382292 then 6600891485 else r) else (if r=31059755090 then 3165479882 else r))))) else (if r < 31251919447 then (if r < 31170898019 then (if r < 31122779285 then (if r=31065817226 then 59 else r) else (if r=31122779285 then 2 else r)) else (if r < 31216763846 then (if r=31170898019 then 38 else r) else (if r < 31223438417 then (if r=31216763846 then 3322488638 else r) else (if r=31223438417 then 29 else r)))) else (if r < 31275978814 then (if r < 31270684517 then (if r=31251919447 then 1 else r) else (if r=31270684517 then 3376409309 else r)) else (if r < 31314457703 then (if r=31275978814 then 19 else r) else (if r < 31372689413 then (if r=31314457703 then 345125053793 else r) else (if r=31372689413 then 62753749022 else r))))))
def decode (r : ℕ) : ℕ := (if r < 15817279076 then (if r < 8859400042 then (if r < 5086519510 then (if r < 2624965453 then (if r < 1229241899 then block0 r else block1 r) else (if r < 3792845947 then block2 r else block3 r)) else (if r < 7021569077 then (if r < 6026541577 then block4 r else block5 r) else (if r < 7933799897 then block6 r else block7 r))) else (if r < 11692852195 then (if r < 10374052589 then (if r < 9768158513 then block8 r else block9 r) else (if r < 10754971022 then block10 r else block11 r)) else (if r < 14058740227 then (if r < 12938601035 then block12 r else block13 r) else (if r < 15214690667 then block14 r else block15 r)))) else (if r < 23947220863 then (if r < 20247281882 then (if r < 17764155593 then (if r < 16831273007 then block16 r else block17 r) else (if r < 19201384631 then block18 r else block19 r)) else (if r < 21502101311 then (if r < 20920706951 then block20 r else block21 r) else (if r < 23219454329 then block22 r else block23 r))) else (if r < 27894275209 then (if r < 26023582763 then (if r < 24548324494 then block24 r else block25 r) else (if r < 27172001609 then block26 r else block27 r)) else (if r < 29446822613 then (if r < 28801971515 then block28 r else block29 r) else (if r < 30218798143 then block30 r else (if r < 30833490968 then block31 r else block32 r))))))

def key (a : Node) (v : ℕ) := (a.1+3^a.2*offset*v)%m
def good (a : Node) (v : ℕ) : Bool := decide (decode (key a v)=a.1)
def verify : ℕ → Node → ℕ → Bool
  | 0,a,v => good a v
  | j+1,a,v => good a v && verify j (turn a) ((half*v)%m)

theorem prefix_valid {n j v : ℕ} (a : Node) (hj : j ≤ n) (pass : verify n a v=true) (small : v < m) :
    good (turn^[j] a) ((half^j*v)%m)=true := by
  induction n generalizing a j v with
  | zero =>
    have z : j=0 := by omega
    subst j;simpa [Nat.mod_eq_of_lt small,verify] using pass
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp pass
    cases j with
    | zero => simpa [Nat.mod_eq_of_lt small] using both.1
    | succ j =>
      have step:=ih (turn a) (by omega : j ≤ n) both.2 (Nat.mod_lt _ (by decide : 0 < m))
      rw [iterate_succ_apply]
      have vnext : (half^j*((half*v)%m))%m=(half^(j+1)*v)%m := by
        rw [Nat.mul_mod_mod,pow_succ,Nat.mul_assoc]
      rwa [vnext] at step
private theorem lowerPass0 : verify 274 (31,0) 1=true := by decide +kernel
private theorem lowerPass1 : verify 274 (289733338871,21) 1=true := by decide +kernel
private theorem lowerPass2 : verify 274 (6779,5) 1=true := by decide +kernel
private theorem lowerPass3 : verify 274 (14948873,12) 1=true := by decide +kernel
private theorem lowerPass4 : verify 274 (1210863100,16) 1=true := by decide +kernel
private theorem lowerPass5 : verify 274 (3765860900,17) 1=true := by decide +kernel
private theorem lowerPass6 : verify 274 (34574704274,19) 1=true := by decide +kernel
private theorem lowerPass7 : verify 274 (3910785041,17) 1=true := by decide +kernel
private theorem lowerPass8 : verify 274 (11734918195,18) 1=true := by decide +kernel
private theorem lowerPass9 : verify 274 (5366648,11) 1=true := by decide +kernel
private theorem lowerPass10 : verify 274 (1312588103,16) 1=true := by decide +kernel
private theorem lowerPass11 : verify 274 (1824646,10) 1=true := by decide +kernel
private theorem lowerPass12 : verify 274 (35914492046,19) 1=true := by decide +kernel
private theorem lowerPass13 : verify 274 (971371951453,22) 1=true := by decide +kernel
private theorem lowerPass14 : verify 274 (7532,5) 1=true := by decide +kernel
private theorem lowerPass15 : verify 274 (5488904,11) 1=true := by decide +kernel
private theorem lowerPass16 : verify 274 (4001670290,17) 1=true := by decide +kernel
private theorem lowerPass17 : verify 274 (444770635,15) 1=true := by decide +kernel
theorem lowerPass (a : Node) (ha : a∈lower) : verify 274 a 1=true := by
  simp only [lower, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowerPass0
  · exact lowerPass1
  · exact lowerPass2
  · exact lowerPass3
  · exact lowerPass4
  · exact lowerPass5
  · exact lowerPass6
  · exact lowerPass7
  · exact lowerPass8
  · exact lowerPass9
  · exact lowerPass10
  · exact lowerPass11
  · exact lowerPass12
  · exact lowerPass13
  · exact lowerPass14
  · exact lowerPass15
  · exact lowerPass16
  · exact lowerPass17
private theorem upperPass0 : verify 274 (89,1) 1=true := by decide +kernel
private theorem upperPass1 : verify 274 (278,2) 1=true := by decide +kernel
private theorem upperPass2 : verify 274 (11255039576,18) 1=true := by decide +kernel
private theorem upperPass3 : verify 274 (1717229,10) 1=true := by decide +kernel
private theorem upperPass4 : verify 274 (2754453701810,23) 1=true := by decide +kernel
private theorem upperPass5 : verify 274 (192419,8) 1=true := by decide +kernel
private theorem upperPass6 : verify 274 (306777825593,21) 1=true := by decide +kernel
private theorem upperPass7 : verify 274 (3808000094,17) 1=true := by decide +kernel
private theorem upperPass8 : verify 274 (308047780934,21) 1=true := by decide +kernel
private theorem upperPass9 : verify 274 (193277,8) 1=true := by decide +kernel
private theorem upperPass10 : verify 274 (193279,8) 1=true := by decide +kernel
private theorem upperPass11 : verify 274 (34427440772,19) 1=true := by decide +kernel
private theorem upperPass12 : verify 274 (11476915760,18) 1=true := by decide +kernel
private theorem upperPass13 : verify 274 (310285567873,21) 1=true := by decide +kernel
private theorem upperPass14 : verify 274 (11492147159,18) 1=true := by decide +kernel
theorem upperPass (a : Node) (ha : a∈upper) : verify 274 a 1=true := by
  simp only [upper, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact upperPass0
  · exact upperPass1
  · exact upperPass2
  · exact upperPass3
  · exact upperPass4
  · exact upperPass5
  · exact upperPass6
  · exact upperPass7
  · exact upperPass8
  · exact upperPass9
  · exact upperPass10
  · exact upperPass11
  · exact upperPass12
  · exact upperPass13
  · exact upperPass14

theorem late_one (a : Node) (cyc : Cyclic a) (big : 22 ≤ a.2) (v : ℕ) : good a v=true := by
  have div : m∣3^a.2 := by
    change 3^22∣3^a.2
    exact pow_dvd_pow 3 big
  have rest : m∣3^a.2*offset*v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div offset) v
  have k : key a v=a.1%m := by
    unfold key
    obtain ⟨u,hu⟩:=rest
    rw [hu,Nat.add_mul_mod_self_left]
  unfold good
  rw [k]
  rcases cyc with e|e <;> rw [e] <;> decide +kernel

theorem late (a : Node) (cyc : Cyclic a) (big : 22 ≤ a.2) (j : ℕ) :
    Cyclic (turn^[j] a) ∧ 22 ≤ (turn^[j] a).2 := by
  induction j with
  | zero => exact ⟨cyc,big⟩
  | succ j ih =>
    obtain ⟨c,i⟩:=ih
    rw [iterate_succ_apply']
    generalize turn^[j] a=b at c i ⊢
    rcases b with ⟨y,e⟩
    rcases c with h|h
    · change y=1 at h;subst y;constructor
      · right;simp [turn]
      · simp [turn];change 22 ≤ e at i;omega
    · change y=2 at h;subst y;constructor
      · left;simp [turn]
      · simpa [turn] using i

theorem every (a : Node) (aIn : a∈lower ∨ a∈upper) (j : ℕ) :
    decode (key (turn^[j] a) ((half^j)%m))=(turn^[j] a).1 := by
  apply of_decide_eq_true
  change good (turn^[j] a) ((half^j)%m)=true
  by_cases near : j ≤ 274
  · have pass:=aIn.elim (lowerPass a) (upperPass a)
    simpa using prefix_valid a near pass (by decide : 1 < m)
  · have reached : Cyclic (turn^[274] a) ∧ 22 ≤ (turn^[274] a).2 := by
      rw [←RayFortyMenuControl.run_eq]
      rcases aIn with l|u
      · have mem : run 274 a∈RayFortyMenuControl.lowerEnd := by rw [←RayFortyMenuControl.lower_finish];exact List.mem_map_of_mem l
        exact (by decide +kernel : ∀ z∈RayFortyMenuControl.lowerEnd, (z.1=1 ∨ z.1=2) ∧ 22 ≤ z.2) _ mem
      · have mem : run 274 a∈RayFortyMenuControl.upperEnd := by rw [←RayFortyMenuControl.upper_finish];exact List.mem_map_of_mem u
        exact (by decide +kernel : ∀ z∈RayFortyMenuControl.upperEnd, (z.1=1 ∨ z.1=2) ∧ 22 ≤ z.2) _ mem
    have c:=late _ reached.1 reached.2 (j-274)
    rw [←iterate_add_apply,show j-274+274=j by omega] at c
    exact late_one _ c.1 c.2 _
#print axioms every
end CollatzConjecture.RayFortyResidueDecoder

namespace CollatzConjecture.RayFortyTernaryRectangle
open RayFortyMenuControl (Node turn lower upper)
open RayFortyResidueDecoder (m half offset key decode)
open RayFortyRectangle (physical)
open Function
private theorem exp_unique (m n : ℕ) (hm : m%2=1) (hn : n%2=1) :
    ∀ i j : ℕ, 2^i*m=2^j*n → i=j := by
  intro i
  induction i with
  | zero =>
    intro j eq
    cases j with
    | zero => rfl
    | succ j =>
      rw [pow_zero,one_mul,pow_succ,Nat.mul_right_comm (2^j) 2 n] at eq
      omega
  | succ i ih =>
    intro j eq
    cases j with
    | zero =>
      rw [pow_zero,one_mul,pow_succ,Nat.mul_right_comm (2^i) 2 m] at eq
      omega
    | succ j =>
      rw [pow_succ,pow_succ,Nat.mul_right_comm (2^i) 2 m,Nat.mul_right_comm (2^j) 2 n] at eq
      exact congrArg Nat.succ (ih j (by omega))


set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

private theorem odd_power (j : ℕ) : (3^j)%2=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ];omega

private theorem coefficients {h j t w : ℕ} (hj : j ≤ h) (eq : 40125677255+m*t=31+2^h*w) :
    Nat.ModEq m (2^(h-j)*w) (offset*(half^j%m)) := by
  have p : Nat.ModEq m ((2*half)^j) 1 := by
    simpa only [one_pow] using (by decide +kernel : Nat.ModEq m (2*half) 1).pow j
  have src : Nat.ModEq m (2^h*w) offset := by
    have id : 2^h*w=offset+m*t := by dsimp only [offset,m] at *;omega
    rw [id];exact Nat.add_mul_mod_self_left _ _ _
  calc
    2^(h-j)*w ≡ (2^(h-j)*w)*((2*half)^j) [MOD m] := by simpa only [mul_one] using p.symm.mul_left (2^(h-j)*w)
    _ = (2^h*w)*half^j := by
      rw [mul_pow,show 2^(h-j)*w*(2^j*half^j)=(2^(h-j)*2^j)*w*half^j by ring,←pow_add,show h-j+j=h by omega]
    _ ≡ offset*(half^j%m) [MOD m] := src.mul (by change half^j%m=half^j%m%m;rw [Nat.mod_mod])

theorem residue (a : Node) {j h w t : ℕ} (hj : j ≤ h) (eq : 40125677255+m*t=31+2^h*w) :
    (shortcutStep^[j] (physical a h w))%m=key (turn^[j] a) ((half^j)%m) := by
  have orb := RayFortyRectangle.orbit j (h-j) w a
  rw [show j+(h-j)=h by omega] at orb
  rw [orb]
  let A:=turn^[j] a
  change (A.1+2^(h-j)*3^A.2*w)%m=(A.1+3^A.2*offset*(half^j%m))%m
  rw [show 2^(h-j)*3^A.2*w=3^A.2*(2^(h-j)*w) by ring,Nat.mul_assoc (3^A.2) offset]
  exact ((coefficients hj eq).mul_left (3^A.2)).add_left A.1

/-- At any precision available on the original source, all independent
clock rectangles miss on the entire cylinder, including the least caller. -/
theorem missed {a b : Node} (ha : a∈lower) (hb : b∈upper) {j k h w t : ℕ}
    (hj : j ≤ h) (hk : k ≤ h) (eq : 40125677255+m*t=31+2^h*w) :
    shortcutStep^[j] (physical a h w)≠shortcutStep^[k] (physical b h w) := by
  intro hit
  let A:=turn^[j] a
  let B:=turn^[k] b
  have fingerprint := congrArg (fun n : ℕ=> decode (n%m)) hit
  change decode ((shortcutStep^[j] (physical a h w))%m)=decode ((shortcutStep^[k] (physical b h w))%m) at fingerprint
  rw [residue a hj eq,residue b hk eq,RayFortyResidueDecoder.every a (.inl ha) j,
      RayFortyResidueDecoder.every b (.inr hb) k] at fingerprint
  have left := RayFortyRectangle.orbit j (h-j) w a
  have right := RayFortyRectangle.orbit k (h-k) w b
  rw [show j+(h-j)=h by omega] at left
  rw [show k+(h-k)=h by omega] at right
  rw [left,right] at hit
  have pos : 0 < w := by
    by_contra! no
    have z : w=0 := by omega
    rw [z,Nat.mul_zero,Nat.add_zero] at eq
    omega
  change A.1+2^(h-j)*3^A.2*w=B.1+2^(h-k)*3^B.2*w at hit
  change A.1=B.1 at fingerprint
  rw [fingerprint] at hit
  have slopes := Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel hit)
  have powers:=exp_unique _ _ (odd_power A.2) (odd_power B.2) (h-j) (h-k) slopes
  have jk : j=k := by omega
  subst k
  have eqPow := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) slopes
  have exp : A.2=B.2 := (Nat.pow_right_injective (by decide : 1 < 3)) eqPow
  exact RayFortyMenuControl.all_clocks a b ha hb j (Prod.ext fingerprint exp)
#print axioms missed
end CollatzConjecture.RayFortyTernaryRectangle

namespace CollatzConjecture.RayFortyCompletePhase
open RayFortyCofinalSeparation (x lowerForms upperForms value)
open Function

def Miss (t h : ℕ) : Prop :=
  ∀ l∈lowerForms, ∀ u∈upperForms, ∀ j ≤ h, ∀ k ≤ h,
    shortcutStep^[j] (value l t)≠shortcutStep^[k] (value u t)

theorem full {t h w : ℕ} (eq : x t=31+2^h*w) : Miss t h := by
  intro l hl u hu j hj k hk
  rw [←RayFortyCofinalSeparation.lower_eq] at hl
  rw [←RayFortyCofinalSeparation.upper_eq] at hu
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hu
  rw [RayFortyCofinalSeparation.geometric eq a,RayFortyCofinalSeparation.geometric eq b]
  exact RayFortyTernaryRectangle.missed ha hb hj hk eq

theorem all_blocks (h : ℕ) (large : 61 ≤ h) : ∃ r < 2^h, ∀ i,
    let t:=r+2^h*i
    2^h*i ≤ t ∧ t < 2^h*(i+1) ∧ t=2066241023243409176+2^61*(t/2^61) ∧ Miss t h := by
  obtain ⟨r,w,hr,eq⟩:=RayFortyMenuPopulation.representative h
  refine ⟨r,hr,?_⟩
  intro i
  let t:=r+2^h*i
  have ph : x t=31+2^h*(w+31381059609*i) := by
    change 40125677255+31381059609*r=31+2^h*w at eq
    change 40125677255+31381059609*(r+2^h*i)=_
    rw [Nat.mul_add,←Nat.add_assoc,eq];ring
  have split : 2^h=2^61*2^(h-61) := by rw [←pow_add,show 61+(h-61)=h by omega]
  have ph61 : x t=31+2^61*(2^(h-61)*(w+31381059609*i)) := by rw [ph,split,Nat.mul_assoc]
  refine ⟨Nat.le_add_left ..,?_,RayFortyCofinalSeparation.address61 ph61,full ph⟩
  rw [Nat.mul_succ]
  omega
#print axioms full
#print axioms all_blocks
end CollatzConjecture.RayFortyCompletePhase

namespace CollatzConjecture.RayFortyStrictMenu
open Function
open Row314CommonRank (Below)
open FifthBatchPhysical (cost)
open RayFortyPaidDoors (b)
open ThreeLowPairRank (Q)
open RayFortyCofinalSeparation (lowerForms upperForms value)
open RayFortyMenuPopulation (index)

def Purchased (t : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → ∀ extra, Below (cost extra) P (b t) → Q P (b t)

theorem strict (K N : ℕ) : ∃ t, N ≤ t ∧ Purchased t ∧
    ∀ l∈lowerForms, ∀ u∈upperForms, ∀ j ≤ K, ∀ k ≤ K,
      shortcutStep^[j] (value l t)≠shortcutStep^[k] (value u t) := by
  obtain ⟨t,v,large,eq,miss⟩:=RayFortyCofinalSeparation.cofinal K N
  refine ⟨t,large,?_,miss⟩
  intro P inv extra
  rw [eq]
  exact RayFortyBeyondFirstMenu.paid inv extra v

theorem population (h : ℕ) (large : 61 ≤ h) : ∃ r, r < 2^h ∧ StrictMono (index r h) ∧
    ∀ i < 3^h, let t:=index r h i
      128*6^h ≤ t ∧ t < 129*6^h ∧ Purchased t ∧
      ∀ l∈lowerForms, ∀ u∈upperForms, ∀ j ≤ h, ∀ k ≤ h,
        shortcutStep^[j] (value l t)≠shortcutStep^[k] (value u t) := by
  obtain ⟨r,hr,mono,all⟩:=RayFortyMenuPopulation.population h large
  refine ⟨r,hr,mono,?_⟩
  intro i ilt
  obtain ⟨lo,hi,eq,miss⟩:=all i ilt
  refine ⟨lo,hi,?_,miss⟩
  intro P inv extra
  have pay := RayFortyBeyondFirstMenu.paid inv extra ((index r h i)/2^61)
  rw [←eq] at pay
  exact pay
theorem every_block (h : ℕ) (large : 61 ≤ h) : ∃ r < 2^h, ∀ i,
    let t:=r+2^h*i
    2^h*i ≤ t ∧ t < 2^h*(i+1) ∧ Purchased t ∧ RayFortyCompletePhase.Miss t h := by
  obtain ⟨r,hr,all⟩:=RayFortyCompletePhase.all_blocks h large
  refine ⟨r,hr,?_⟩
  intro i
  obtain ⟨lo,hi,addr,miss⟩:=all i
  refine ⟨lo,hi,?_,miss⟩
  intro P inv extra
  have use := RayFortyBeyondFirstMenu.paid inv extra ((r+2^h*i)/2^61)
  rw [←addr] at use
  exact use
#print axioms every_block
#print axioms strict
#print axioms population
end CollatzConjecture.RayFortyStrictMenu
