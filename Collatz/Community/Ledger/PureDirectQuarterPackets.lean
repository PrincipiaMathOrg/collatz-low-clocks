import Collatz.Community.Ledger.DirectCofinalPackets
import Collatz.Community.Ledger.PureTernaryPhaseUniqueness
import Collatz.Community.Ledger.DirectPreimageShrinkSlope

namespace CollatzConjecture.PureDirectQuarterPackets
open Function TriplingNineStackedThree
open DirectSimultaneousPackets PureDirectArbitraryShrink
open PureTernaryPhaseLift PureTernaryPhaseUniqueness

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Check one exact affine packet from its finite orbit, odd counts,
bottom-row residue, base shrink and strict slope. -/
private theorem make_packet {H O c b : ℕ}
    (hH : 7≤H) (hc : 0<c) (hrow : c%1152=667)
    (lo : shortcutStep^[H] c=b) (hi : shortcutStep^[H] (9*c-1)=9*b-1)
    (olo : shortcutOddCount H c=O) (ohi : shortcutOddCount H (9*c-1)=O)
    (small : 4*c<b) (slope : 4*(2:ℕ)^H<3^O) :
    Packet H O 2 c b := by
  constructor
  · intro v
    have he : input H c v=c+2^H*(9*v) := by unfold input;ring
    have he' : 9*input H c v-1=(9*c-1)+2^H*(81*v) := by
      have h : 9*input H c v=9*c+2^H*(81*v) := by unfold input;ring
      rw [h]
      omega
    constructor
    · rw [he,shortcutIterate_add_two_pow_mul,lo,olo]
      unfold output
      ring
    · rw [he',shortcutIterate_add_two_pow_mul,hi,ohi]
      have hb : 0<b := by omega
      unfold output
      have h : 9*(b+9*3^O*v)=9*b+3^O*(81*v) := by ring
      rw [h]
      omega
  · intro v
    have hp : (2:ℕ)^H=128*2^(H-7) := by
      calc
        _ = 2^(7+(H-7)) := by congr 1;omega
        _ = _ := by rw [pow_add];norm_num
    have hd : 1152∣9*(2:ℕ)^H*v := ⟨2^(H-7)*v,by rw [hp];ring⟩
    have hr : input H c v%1152=667 := by
      unfold input
      rw [Nat.add_mod,hrow,Nat.mod_eq_zero_of_dvd hd,Nat.add_zero] <;> decide
    have norm : MersenneFiveWords.normal (input H c v) := by
      unfold MersenneFiveWords.normal
      right
      have hm : input H c v%32=27 := by omega
      refine ⟨by omega,?_,by omega⟩
      intro d
      obtain ⟨q,hq⟩ := (by decide : (32:ℕ) ∣ 2^23).trans d
      omega
    exact ⟨by unfold input;omega,by omega,MersenneAdjacentPrice.exact_fee norm⟩
  · intro v
    change 4*(c+9*2^H*v)<b+9*3^O*v
    have h : (4*2^H)*(9*v)≤3^O*(9*v) := Nat.mul_le_mul_right _ slope.le
    have e1 : (4*2^H)*(9*v)=4*(9*2^H*v) := by ring
    have e2 : 3^O*(9*v)=9*3^O*v := by ring
    rw [e1,e2] at h
    rw [Nat.mul_add]
    omega

-- A small binary modular-power certificate. Bits are most significant first.
private def expStep (e : ℕ) (a : Bool) : ℕ := e+e+(if a then 1 else 0)
private def resStep (m z : ℕ) (a : Bool) : ℕ := (z*z*(if a then 2 else 1))%m

private theorem fold_mod (m : ℕ) (bits : List Bool) (e z : ℕ)
    (hz : (2:ℕ)^e ≡ z [MOD m]) :
    (2:ℕ)^(bits.foldl expStep e) ≡ bits.foldl (resStep m) z [MOD m] := by
  induction bits generalizing e z with
  | nil => exact hz
  | cons a bits ih =>
    simp only [List.foldl_cons]
    apply ih
    cases a
    · change (2:ℕ)^(e+e+0) ≡ (z*z*1)%m [MOD m]
      rw [Nat.add_zero,pow_add,Nat.mul_one]
      exact (hz.mul hz).trans (by simp [Nat.ModEq])
    · change (2:ℕ)^(e+e+1) ≡ (z*z*2)%m [MOD m]
      rw [pow_succ,pow_add]
      exact ((hz.mul hz).mul_right 2).trans (by simp [Nat.ModEq])

private theorem phase_certificate (O r b : ℕ) (bits : List Bool)
    (he : bits.foldl expStep 0=812+66*r)
    (hr : bits.foldl (resStep (3^(O+2))) 1=(b+12)%3^(O+2)) :
    (2:ℕ)^(812+66*r) ≡ b+12 [MOD 3^(O+2)] := by
  have h := fold_mod (3^(O+2)) bits 0 1 (by simp [Nat.ModEq])
  rw [he,hr] at h
  exact h.trans (by simp [Nat.ModEq])

/-- The nine published exact quarter packets, including their least
phase representatives. No census or search is performed. -/
theorem nine_quarter_packets (s : ℕ) (hs : s<9) :
    ∃ H O c b r : ℕ, H≤223 ∧ O≤142 ∧ 2≤O ∧ r<3^O ∧ r%9=s ∧
      b+12≤(2:ℕ)^812 ∧ Packet H O 2 c b ∧
      (2:ℕ)^(812+66*r) ≡ b+12 [MOD 3^(O+2)] := by
  interval_cases s
  · refine ⟨186,119,310305220531811019345037187628128152369838726899735265947,1895130845351625113667408082333341111782574073740926770648,90593995721134963522851155187507136693933657739122360947,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 119 90593995721134963522851155187507136693933657739122360947 1895130845351625113667408082333341111782574073740926770648 [true,true,true,true,false,false,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,false,true,false,true,false,true,false,true,true,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,false,true,true,true,false,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,true,false,false,true,true,false,true,false,false,true,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨131,84,3411489399250503185097201943034880393883,15003755923814072230842610157983889332432,2667541189402505582129512779849848977732,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 84 2667541189402505582129512779849848977732 15003755923814072230842610157983889332432 [true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,true,false,false,false,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,true,false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨186,119,110314552448812523329272900585012803907593271454775181979,673725407128535150339699916963531436340086733148793596766,598520693004144922885312983469938095607991088601216177569,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 119 598520693004144922885312983469938095607991088601216177569 673725407128535150339699916963531436340086733148793596766 [true,true,false,false,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,true,true,false,true,true,false,true,true,true,false,true,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,false,false,false,false,true,false,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,true,false,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨126,81,489513957516311867486408072773612929691,2551568652722372643790331215173759579142,18113726826399388727290222753744955475,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 81 18113726826399388727290222753744955475 2551568652722372643790331215173759579142 [true,true,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,false,false,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,true,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true,true,false,true,true,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,true,false,true,false,false,true,true,false,true,false,false,false,true,false,false,true,false,false,true,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨156,100,405392207180983106312922308822382536400388817563,2287291649348549978441531805326985780154987695112,383169522295134505286144126687714031074603189362,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 100 383169522295134505286144126687714031074603189362 2287291649348549978441531805326985780154987695112 [true,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,true,false,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,true,false,false,true,true,true,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,true,false,false,false,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨99,64,2745885942928829791579407188635,14875556613006537440640112918960,1476192714907896668517741093686,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 64 1476192714907896668517741093686 14875556613006537440640112918960 [true,false,false,true,true,false,false,true,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,true,false,false,true,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨223,142,61780172303106713025493442086562054757195460819933700524005946884763,258451021093258547101630510476299964769544144074397221949721162742597,17975713232602440389147872533462040400890884514290970026608264418660,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 142 17975713232602440389147872533462040400890884514290970026608264418660 258451021093258547101630510476299964769544144074397221949721162742597 [true,false,true,true,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,true,true,true,true,false,true,false,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨158,101,3285132036157639533825712680806010754390651896475,13901454456096999739580715249666785878067024804116,1028207563736147896153320144746313931094278392961,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 101 1028207563736147896153320144746313931094278392961 13901454456096999739580715249666785878067024804116 [true,false,true,true,true,false,false,true,true,false,true,true,true,false,true,true,false,false,true,true,true,true,true,true,false,true,false,true,true,false,false,false,false,true,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,true,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,true,false,true,true,false,false,false,false,false,true,false,false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,false,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false] (by decide +kernel) (by decide +kernel)
  · refine ⟨191,122,15347534591393128969771727804783749439332811678545785717403,79086530731829104978421775002550103467337321062597088441762,14659235978184225643200121473069249854123845386919980990500,by decide,by decide,by decide,by decide,by decide,by decide +kernel,?_,?_⟩
    · exact make_packet (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact phase_certificate 122 14659235978184225643200121473069249854123845386919980990500 79086530731829104978421775002550103467337321062597088441762 [true,false,false,true,true,false,true,false,false,false,true,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false,false,true,true,true,true,true,false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,true,true,true,true,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true,false,true,false,false,true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,false,false,false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,true,true,true,true,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,false,false] (by decide +kernel) (by decide +kernel)

private theorem parent_price (t : ℕ) :
    EvenCoverActualParent.W (parent t)=81000*parent t := by
  have h : MixedBundleHeight.parent t 0=parent t := by
    have aeq : MixedBundleTrajectory.a (MixedBundleHeight.grade t)=812+66*t := by
      change 11*(73+6*t)+9=812+66*t
      ring
    change (2^(MixedBundleTrajectory.a (MixedBundleHeight.grade t))*(1+9*0)-12)=parent t
    rw [aeq] <;> simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] <;> rfl
  have row := MixedBundleHeight.row t 0
  rw [h] at row
  obtain ⟨i,hi⟩ : ∃ i, parent t=HeightThreeNormalForm.source i :=
    ⟨parent t/576,by change parent t=244+576*(parent t/576);omega⟩
  rw [hi,HeightThreeNormalForm.price]

/-- If the affine base fits below the first pure grade, every compatible
grade is usable, with no additional cofinal shift. -/
theorem packet_at_phase {H O d c b t : ℕ} (p : Packet H O d c b)
    (hb : b+12≤(2:ℕ)^812)
    (hphase : (2:ℕ)^(812+66*t) ≡ b+12 [MOD 3^(O+2)]) :
    ∃ C : ℕ, 0<C ∧ 2^d*C<parent t ∧ C%9=1 ∧
      EvenCoverActualParent.W C=81000*C ∧
      EvenCoverActualParent.W C<EvenCoverActualParent.W (parent t) ∧
      shortcutStep^[H] C=parent t ∧
      shortcutStep^[H] (9*C-1)=9*parent t-1 := by
  let A := (2:ℕ)^(812+66*t)
  let M := (3:ℕ)^(O+2)
  let X := b+12
  have hAX : X≤A := by
    have hp : 1≤(2:ℕ)^(66*t) := by
      have hh : 0<(2:ℕ)^(66*t) := by positivity
      omega
    have hm := Nat.mul_le_mul_left ((2:ℕ)^812) hp
    dsimp [X,A]
    rw [pow_add]
    exact hb.trans (by simpa only [mul_one] using hm)
  have hdiv : X/M≤A/M := Nat.div_le_div_right hAX
  have hmod : A%M=X%M := hphase
  let q := A/M-X/M
  have hqs : A/M=X/M+q := by dsimp [q];omega
  have he : A=X+M*q := calc
    _ = A%M+M*(A/M) := (Nat.mod_add_div _ _).symm
    _ = X%M+M*(X/M+q) := by rw [hmod,hqs]
    _ = (X%M+M*(X/M))+M*q := by ring
    _ = _ := by rw [Nat.mod_add_div]
  have hM : M=9*3^O := by dsimp [M];rw [pow_add];ring
  rw [hM] at he
  have hq : parent t=output O b q := by
    change A-12=b+9*3^O*q
    dsimp [X] at he
    omega
  let C := input H c q
  have hdon := p.donor q
  have hsh := p.shrink q
  have hct := p.contacts q
  have hsmall : 2^d*C<parent t := hq.symm ▸ hsh
  have hfee : EvenCoverActualParent.W C=81000*C := hdon.2.2
  have hcost : EvenCoverActualParent.W C<EvenCoverActualParent.W (parent t) := by
    rw [hfee,parent_price]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    have hp : 1≤(2:ℕ)^d := by
      have hh : 0<(2:ℕ)^d := by positivity
      omega
    have hm := Nat.mul_le_mul_right C hp
    omega
  exact ⟨C,hdon.1,hsmall,hdon.2.1,hfee,hcost,hct.1.trans hq.symm,by rw [hq];exact hct.2⟩

/-- Every mod9 class contains a full pure progression (least grade
representative r, no discarded initial grades) with a quarter helper
at common clock at most 223. -/
theorem every_mod9_quarter (s : ℕ) (hs : s<9) :
    ∃ H O r : ℕ, H≤223 ∧ O≤142 ∧ r<3^O ∧ r%9=s ∧ 9∣3^O ∧
      ∀ t : ℕ, t%3^O=r →
        ∃ C : ℕ, 0<C ∧ 4*C<parent t ∧ C%9=1 ∧
          EvenCoverActualParent.W C=81000*C ∧
          EvenCoverActualParent.W C<EvenCoverActualParent.W (parent t) ∧
          shortcutStep^[H] C=parent t ∧
          shortcutStep^[H] (9*C-1)=9*parent t-1 := by
  obtain ⟨H,O,c,b,r,hH,hO,ho,hr,hrs,hb,p,hphase⟩ := nine_quarter_packets s hs
  have hd : 9∣(3:ℕ)^O := by
    refine ⟨3^(O-2),?_⟩
    calc
      _ = 3^(2+(O-2)) := by congr 1;omega
      _ = _ := by rw [pow_add];norm_num
  refine ⟨H,O,r,hH,hO,hr,hrs,hd,?_⟩
  intro t ht
  have htr : t ≡ r [MOD 3^O] := by
    change t%3^O=r%3^O
    rw [ht,Nat.mod_eq_of_lt hr]
  have hg := ((phase_iff O t r).2 htr).trans hphase
  exact packet_at_phase p hb hg

private theorem label {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- On each full quarter progression, the original matching Below
hypothesis pays the two labels through a single strictly cheaper gate. -/
theorem every_mod9_quarter_payment (s : ℕ) (hs : s<9) :
    ∃ O r : ℕ, O≤142 ∧ r<3^O ∧ r%9=s ∧ 9∣3^O ∧
      ∀ t : ℕ, t%3^O=r → ∀ {P : ℕ → Prop},
      (∀ x,P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith EvenCoverActualParent.W P (parent t) →
        (P (parent t) ↔ P (9*parent t-1)) := by
  obtain ⟨H,O,r,_,hO,hr,hrs,hd,hp⟩ := every_mod9_quarter s hs
  refine ⟨O,r,hO,hr,hrs,hd,?_⟩
  intro t ht P inv below
  obtain ⟨C,pos,small,unit,fee,cost,lo,hi⟩ := hp t ht
  have buy := below C pos unit cost
  have left := label inv H C
  have right := label inv H (9*C-1)
  rw [lo] at left
  rw [hi] at right
  exact left.symm.trans (buy.trans right)


private theorem pow_exp_le (base m n : ℕ) (hb : 0<base) (hm : m≤n) :
    base^m≤base^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have h : 1≤base^(n-m) := by
    have hp : 0<base^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (base^m) h

private theorem pow_base_le {a b : ℕ} (hab : a≤b) (q : ℕ) : a^q≤b^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,pow_succ]
    exact Nat.mul_le_mul ih hab

private theorem base_headroom (r : ℕ) (hr : r<5) :
    4*(3:ℕ)^(511+208*r/5)+12≤2^(812+66*r) := by
  interval_cases r <;> decide +kernel

/-- All-grade headroom for the direct quarter parity criterion, at
clocks growing linearly with the grade. -/
theorem quarter_headroom (t H : ℕ) (hH : H≤511+208*t/5) :
    4*(3:ℕ)^H≤parent t := by
  let q := t/5
  let r := t%5
  have hr : r<5 := by dsimp [r];omega
  have htr : t=5*q+r := by dsimp [q,r];omega
  let b := 511+208*r/5
  have hb : 4*(3:ℕ)^b+12≤2^(812+66*r) := base_headroom r hr
  have hlim : H≤b+208*q := by dsimp only [b];omega
  have hm := pow_exp_le 3 H (b+208*q) (by decide) hlim
  have hg : (3:ℕ)^(208*q)≤2^(330*q) := by
    rw [pow_mul,pow_mul]
    exact pow_base_le (by decide +kernel) q
  have hp : 1≤(3:ℕ)^(208*q) := by
    have hp' : 0<(3:ℕ)^(208*q) := by positivity
    omega
  have h12 : 12≤12*(3:ℕ)^(208*q) := by
    simpa only [mul_one] using Nat.mul_le_mul_left 12 hp
  have hbound : 4*(3:ℕ)^H+12≤2^(812+66*t) := calc
    _ ≤ 4*3^(b+208*q)+12 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hm) _
    _ = (4*3^b)*3^(208*q)+12 := by rw [pow_add];ring
    _ ≤ (4*3^b+12)*3^(208*q) := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left h12 _
    _ ≤ 2^(812+66*r)*2^(330*q) := Nat.mul_le_mul hb hg
    _ = _ := by rw [←pow_add];congr 1;omega
  change 4*(3:ℕ)^H≤2^(812+66*t)-12
  omega

/-- This count-only test applies even to different parity words, not
just to the particular published recipes. -/
theorem quarter_parity_iff {t H C : ℕ} (hH : H≤511+208*t/5)
    (hit : shortcutStep^[H] C=parent t) :
    4*C<parent t ↔ 2^(H+2)<3^shortcutOddCount H C := by
  exact DirectPreimageShrinkSlope.shrink_iff hit (by decide : 0<2) (quarter_headroom t H hH)

#print axioms quarter_headroom
#print axioms quarter_parity_iff
#print axioms nine_quarter_packets
#print axioms packet_at_phase
#print axioms every_mod9_quarter
#print axioms every_mod9_quarter_payment
end CollatzConjecture.PureDirectQuarterPackets
