import Collatz.Community.Ledger.Row314DirectFullLocalization
import Collatz.Community.Ledger.Row314OppositeAnchorSixDonor

namespace CollatzConjecture.Row314Ray40Requests
open ThreeHeightSixGateCertificates
open Row314OppositeAnchorSixDonor (miss)
open Row314TwoFamilyIndependentOne (SixDonor)
open Row314DirectShieldCrossings (Root)
open Row314CarrySix (Edge)
set_option maxRecDepth 70000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

abbrev B (t : ℕ) := 27023769890578 + 21134460321792*t
abbrev D (t : ℕ) := 7422300082 + 5804752896*t

theorem no_terminal (h t : ℕ) : ¬ Row314CostedPointed.terminal h (B t) := by
  rintro ⟨z,sel,used,_⟩
  have eq : B t = Root.row40.buyer t := by
    simp only [B,Root.buyer,Root.p,Root.seed,Root.stride]
    omega
  have hit : Row314DirectFullGroups.Hit (B t) := by
    rw [eq]
    apply (Row314DirectFullLocalization.classified .row40 t).resolve_left
    rintro ⟨s,mem,_⟩
    change s ∈ ([] : List Row314GraphModularAvoid.Ray) at mem
    simp at mem
  exact Row314DirectFullAudit.safe used (Row314DirectFullSelected.pick_safe _ sel) hit

theorem no_interior {t a : ℕ} : ¬Row314ConditionalInterior.Transition a (B t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,eqn⟩
  have ok : ∀ r ∈ rs, 27023769890578 % Nat.gcd r.gate.form.slope 21134460321792 ≠
      r.gate.form.constant % Nat.gcd r.gate.form.slope 21134460321792 := by
    cases reg <;> decide +kernel
  exact miss (ok r mem) eqn

theorem only_caller {t b : ℕ} (edge : Edge b (B t)) : b = D t := by
  obtain ⟨f,gs,reg,g,mem,u,hb,eqn⟩ := edge
  have ok : ∀ g ∈ gs, 27023769890578 % Nat.gcd g.form.slope 21134460321792 ≠
      g.form.constant % Nat.gcd g.form.slope 21134460321792 ∨
      (f = ⟨45426610,30233088⟩ ∧ g.form = ⟨165393231634,110075314176⟩) := by
    cases reg <;> decide +kernel
  rcases ok g mem with sep|⟨hf,hg⟩
  · exact (miss sep eqn).elim
  rw [hb,hf]
  rw [hg] at eqn
  change 27023769890578 + 21134460321792*t = 165393231634+110075314176*u at eqn
  change 45426610+30233088*u = 7422300082+5804752896*t
  omega

theorem caller (t : ℕ) : Edge (D t) (B t) := by
  refine ⟨_,_,.b6561_3297,Row314FootRank.b6561_3297[16]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),244+192*t,?_,?_⟩
  · change D t = 45426610+30233088*(244+192*t)
    unfold D
    omega
  · change B t = 165393231634+110075314176*(244+192*t)
    unfold B
    omega

theorem no_six {t a : ℕ} : ¬Edge a (D t) := by
  rintro ⟨f,gs,reg,g,mem,u,_,eqn⟩
  have ok : ∀ g ∈ gs, 7422300082 % Nat.gcd g.form.slope 5804752896 ≠
      g.form.constant % Nat.gcd g.form.slope 5804752896 := by
    cases reg <;> decide +kernel
  exact miss (ok g mem) eqn

/-- Exactly the 36 congruence classes of the incoming requests to D from the height-one books. -/
inductive Phase (t : ℕ) : Prop where
  | p0 (hit : t%256=76) : Phase t
  | p1 (hit : t%512=238) : Phase t
  | p2 (hit : t%2048=1048) : Phase t
  | p3 (hit : t%4096=841) : Phase t
  | p4 (hit : t%4096=3122) : Phase t
  | p5 (hit : t%8192=6855) : Phase t
  | p6 (hit : t%16384=11694) : Phase t
  | p7 (hit : t%32768=13663) : Phase t
  | p8 (hit : t%32768=20439) : Phase t
  | p9 (hit : t%32768=21061) : Phase t
  | p10 (hit : t%65536=10) : Phase t
  | p11 (hit : t%65536=40106) : Phase t
  | p12 (hit : t%65536=40322) : Phase t
  | p13 (hit : t%65536=54902) : Phase t
  | p14 (hit : t%65536=62366) : Phase t
  | p15 (hit : t%131072=95480) : Phase t
  | p16 (hit : t%262144=9734) : Phase t
  | p17 (hit : t%262144=23330) : Phase t
  | p18 (hit : t%262144=41832) : Phase t
  | p19 (hit : t%262144=88460) : Phase t
  | p20 (hit : t%262144=148778) : Phase t
  | p21 (hit : t%262144=163706) : Phase t
  | p22 (hit : t%262144=188077) : Phase t
  | p23 (hit : t%262144=199518) : Phase t
  | p24 (hit : t%262144=202566) : Phase t
  | p25 (hit : t%262144=205983) : Phase t
  | p26 (hit : t%262144=218423) : Phase t
  | p27 (hit : t%524288=44757) : Phase t
  | p28 (hit : t%524288=135498) : Phase t
  | p29 (hit : t%524288=160938) : Phase t
  | p30 (hit : t%1048576=459123) : Phase t
  | p31 (hit : t%1048576=496914) : Phase t
  | p32 (hit : t%1048576=738611) : Phase t
  | p33 (hit : t%1048576=979362) : Phase t
  | p34 (hit : t%1048576=1010270) : Phase t
  | p35 (hit : t%2097152=1998442) : Phase t

private def forms : List Form := [
  ⟨128536498,75497472⟩,
  ⟨252989362,150994944⟩,
  ⟨2687193010,1811939328⟩,
  ⟨3023097778,1207959552⟩,
  ⟨2011844530,1207959552⟩,
  ⟨3983921074,2415919104⟩,
  ⟨5707681714,4831838208⟩,
  ⟨85278183346,28991029248⟩,
  ⟨9811382194,9663676416⟩,
  ⟨15816380338,9663676416⟩,
  ⟨65469829042,57982058496⟩,
  ⟨34204438450,19327352832⟩,
  ⟨12425777074,19327352832⟩,
  ⟨30572302258,19327352832⟩,
  ⟨25322868658,19327352832⟩,
  ⟨91368411058,38654705664⟩,
  ⟨152326131634,77309411328⟩,
  ⟨140837539762,77309411328⟩,
  ⟨157603286962,77309411328⟩,
  ⟨84062850994,77309411328⟩,
  ⟨390061772722,231928233984⟩,
  ⟨302253494194,231928233984⟩,
  ⟨139044769714,77309411328⟩,
  ⟨142438322098,77309411328⟩,
  ⟨131469954994,77309411328⟩,
  ⟨97791889330,77309411328⟩,
  ⟨101927735218,77309411328⟩,
  ⟨205744426930,154618822656⟩,
  ⟨766973464498,463856467968⟩,
  ⟨933530324914,463856467968⟩,
  ⟨402196516786,309237645312⟩,
  ⟨520122683314,309237645312⟩,
  ⟨809524252594,309237645312⟩,
  ⟨555431907250,309237645312⟩,
  ⟨610900135858,309237645312⟩,
  ⟨5913135959986,5566277615616⟩]

private theorem in_phase {t u : ℕ} {f : Form} (hf : f ∈ forms) (eqn : D t = value f u) : Phase t := by
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 7422300082+5804752896*t = 128536498+75497472*u at eqn
    have h : t + 256*(15608*t + 203*5940) = 76 + 256*(15608*76 + 203*u) := by omega
    have e := congrArg (· % 256) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p0 (e.trans (by decide))
  · change 7422300082+5804752896*t = 252989362+150994944*u at eqn
    have h : t + 512*(7804*t + 203*9197) = 238 + 512*(7804*238 + 203*u) := by omega
    have e := congrArg (· % 512) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p1 (e.trans (by decide))
  · change 7422300082+5804752896*t = 2687193010+1811939328*u at eqn
    have h : t + 2048*(1951*t + 609*3360) = 1048 + 2048*(1951*1048 + 609*u) := by omega
    have e := congrArg (· % 2048) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p2 (e.trans (by decide))
  · change 7422300082+5804752896*t = 3023097778+1207959552*u at eqn
    have h : t + 4096*(10817*t + 2251*4045) = 841 + 4096*(10817*841 + 2251*u) := by omega
    have e := congrArg (· % 4096) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p3 (e.trans (by decide))
  · change 7422300082+5804752896*t = 2011844530+1207959552*u at eqn
    have h : t + 4096*(10817*t + 2251*15007) = 3122 + 4096*(10817*3122 + 2251*u) := by omega
    have e := congrArg (· % 4096) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p4 (e.trans (by decide))
  · change 7422300082+5804752896*t = 3983921074+2415919104*u at eqn
    have h : t + 8192*(15250*t + 6347*16472) = 6855 + 8192*(15250*6855 + 6347*u) := by omega
    have e := congrArg (· % 8192) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p5 (e.trans (by decide))
  · change 7422300082+5804752896*t = 5707681714+4831838208*u at eqn
    have h : t + 16384*(7625*t + 6347*14049) = 11694 + 16384*(7625*11694 + 6347*u) := by omega
    have e := congrArg (· % 16384) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p6 (e.trans (by decide))
  · change 7422300082+5804752896*t = 85278183346+28991029248*u at eqn
    have h : t + 32768*(532*t + 2657*2733) = 13663 + 32768*(532*13663 + 2657*u) := by omega
    have e := congrArg (· % 32768) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p7 (e.trans (by decide))
  · change 7422300082+5804752896*t = 9811382194+9663676416*u at eqn
    have h : t + 32768*(13654*t + 22731*12277) = 20439 + 32768*(13654*20439 + 22731*u) := by omega
    have e := congrArg (· % 32768) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p8 (e.trans (by decide))
  · change 7422300082+5804752896*t = 15816380338+9663676416*u at eqn
    have h : t + 32768*(13654*t + 22731*12650) = 21061 + 32768*(13654*21061 + 22731*u) := by omega
    have e := congrArg (· % 32768) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p9 (e.trans (by decide))
  · change 7422300082+5804752896*t = 65469829042+57982058496*u at eqn
    have h : t + 65536*(266*t + 2657*0) = 10 + 65536*(266*10 + 2657*u) := by omega
    have e := congrArg (· % 65536) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p10 (e.trans (by decide))
  · change 7422300082+5804752896*t = 34204438450+19327352832*u at eqn
    have h : t + 65536*(6827*t + 22731*12044) = 40106 + 65536*(6827*40106 + 22731*u) := by omega
    have e := congrArg (· % 65536) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p11 (e.trans (by decide))
  · change 7422300082+5804752896*t = 12425777074+19327352832*u at eqn
    have h : t + 65536*(6827*t + 22731*12110) = 40322 + 65536*(6827*40322 + 22731*u) := by omega
    have e := congrArg (· % 65536) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p12 (e.trans (by decide))
  · change 7422300082+5804752896*t = 30572302258+19327352832*u at eqn
    have h : t + 65536*(6827*t + 22731*16488) = 54902 + 65536*(6827*54902 + 22731*u) := by omega
    have e := congrArg (· % 65536) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p13 (e.trans (by decide))
  · change 7422300082+5804752896*t = 25322868658+19327352832*u at eqn
    have h : t + 65536*(6827*t + 22731*18730) = 62366 + 65536*(6827*62366 + 22731*u) := by omega
    have e := congrArg (· % 65536) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p14 (e.trans (by decide))
  · change 7422300082+5804752896*t = 91368411058+38654705664*u at eqn
    have h : t + 131072*(13255*t + 88267*14336) = 95480 + 131072*(13255*95480 + 88267*u) := by omega
    have e := congrArg (· % 131072) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p15 (e.trans (by decide))
  · change 7422300082+5804752896*t = 152326131634+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*729) = 9734 + 262144*(16469*9734 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p16 (e.trans (by decide))
  · change 7422300082+5804752896*t = 140837539762+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*1750) = 23330 + 262144*(16469*23330 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p17 (e.trans (by decide))
  · change 7422300082+5804752896*t = 157603286962+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*3139) = 41832 + 262144*(16469*41832 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p18 (e.trans (by decide))
  · change 7422300082+5804752896*t = 84062850994+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*6641) = 88460 + 262144*(16469*88460 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p19 (e.trans (by decide))
  · change 7422300082+5804752896*t = 390061772722+231928233984*u at eqn
    have h : t + 262144*(3347*t + 133729*3722) = 148778 + 262144*(3347*148778 + 133729*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p20 (e.trans (by decide))
  · change 7422300082+5804752896*t = 302253494194+231928233984*u at eqn
    have h : t + 262144*(3347*t + 133729*4096) = 163706 + 262144*(3347*163706 + 133729*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p21 (e.trans (by decide))
  · change 7422300082+5804752896*t = 139044769714+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*14120) = 188077 + 262144*(16469*188077 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p22 (e.trans (by decide))
  · change 7422300082+5804752896*t = 142438322098+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*14979) = 199518 + 262144*(16469*199518 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p23 (e.trans (by decide))
  · change 7422300082+5804752896*t = 131469954994+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*15208) = 202566 + 262144*(16469*202566 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p24 (e.trans (by decide))
  · change 7422300082+5804752896*t = 97791889330+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*15465) = 205983 + 262144*(16469*205983 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p25 (e.trans (by decide))
  · change 7422300082+5804752896*t = 101927735218+77309411328*u at eqn
    have h : t + 262144*(16469*t + 219339*16399) = 218423 + 262144*(16469*218423 + 219339*u) := by omega
    have e := congrArg (· % 262144) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p26 (e.trans (by decide))
  · change 7422300082+5804752896*t = 205744426930+154618822656*u at eqn
    have h : t + 524288*(18076*t + 481483*1679) = 44757 + 524288*(18076*44757 + 481483*u) := by omega
    have e := congrArg (· % 524288) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p27 (e.trans (by decide))
  · change 7422300082+5804752896*t = 766973464498+463856467968*u at eqn
    have h : t + 524288*(4954*t + 395873*1694) = 135498 + 524288*(4954*135498 + 395873*u) := by omega
    have e := congrArg (· % 524288) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p28 (e.trans (by decide))
  · change 7422300082+5804752896*t = 933530324914+463856467968*u at eqn
    have h : t + 524288*(4954*t + 395873*2012) = 160938 + 524288*(4954*160938 + 395873*u) := by omega
    have e := congrArg (· % 524288) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p29 (e.trans (by decide))
  · change 7422300082+5804752896*t = 402196516786+309237645312*u at eqn
    have h : t + 1048576*(9038*t + 481483*8617) = 459123 + 1048576*(9038*459123 + 481483*u) := by omega
    have e := congrArg (· % 1048576) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p30 (e.trans (by decide))
  · change 7422300082+5804752896*t = 520122683314+309237645312*u at eqn
    have h : t + 1048576*(9038*t + 481483*9326) = 496914 + 1048576*(9038*496914 + 481483*u) := by omega
    have e := congrArg (· % 1048576) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p31 (e.trans (by decide))
  · change 7422300082+5804752896*t = 809524252594+309237645312*u at eqn
    have h : t + 1048576*(9038*t + 481483*13862) = 738611 + 1048576*(9038*738611 + 481483*u) := by omega
    have e := congrArg (· % 1048576) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p32 (e.trans (by decide))
  · change 7422300082+5804752896*t = 555431907250+309237645312*u at eqn
    have h : t + 1048576*(9038*t + 481483*18382) = 979362 + 1048576*(9038*979362 + 481483*u) := by omega
    have e := congrArg (· % 1048576) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p33 (e.trans (by decide))
  · change 7422300082+5804752896*t = 610900135858+309237645312*u at eqn
    have h : t + 1048576*(9038*t + 481483*18962) = 1010270 + 1048576*(9038*1010270 + 481483*u) := by omega
    have e := congrArg (· % 1048576) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p34 (e.trans (by decide))
  · change 7422300082+5804752896*t = 5913135959986+5566277615616*u at eqn
    have h : t + 2097152*(145*t + 139043*2083) = 1998442 + 2097152*(145*1998442 + 139043*u) := by omega
    have e := congrArg (· % 2097152) h
    simp only [Nat.add_mul_mod_self_left] at e
    exact .p35 (e.trans (by decide))

/-- Both directions use the same ticket parameter as the actual calling book. -/
theorem one_iff (t : ℕ) : SixDonor (D t) ↔ Phase t := by
  constructor
  · rintro ⟨_,rs,used,r,mem,u,eqn⟩
    have ok : ∀ r ∈ rs, 7422300082 % Nat.gcd r.gate.form.slope 5804752896 ≠
        r.gate.form.constant % Nat.gcd r.gate.form.slope 5804752896 ∨ r.gate.form ∈ forms := by
      cases used <;> decide +kernel
    rcases ok r mem with sep|found
    · exact (miss sep eqn).elim
    exact in_phase found eqn
  intro hit
  refine ⟨by unfold D; omega,?_⟩
  cases hit with
  | p0 hm =>
    refine ⟨_,.breplace729_512,Row314IndependentOwnOne.replace729_512[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),5940+19683*(t/256),?_⟩
    change 7422300082+5804752896*t = 128536498+75497472*(5940+19683*(t/256))
    omega
  | p1 hm =>
    refine ⟨_,.breplace243_164,Row314IndependentOwnOne.replace243_164[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),9197+19683*(t/512),?_⟩
    change 7422300082+5804752896*t = 252989362+150994944*(9197+19683*(t/512))
    omega
  | p2 hm =>
    refine ⟨_,.breplace729_352,Row314IndependentOwnOne.replace729_352[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),3360+6561*(t/2048),?_⟩
    change 7422300082+5804752896*t = 2687193010+1811939328*(3360+6561*(t/2048))
    omega
  | p3 hm =>
    refine ⟨_,.breplace243_122,Row314IndependentOwnOne.replace243_122[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),4045+19683*(t/4096),?_⟩
    change 7422300082+5804752896*t = 3023097778+1207959552*(4045+19683*(t/4096))
    omega
  | p4 hm =>
    refine ⟨_,.breplace729_485,Row314IndependentOwnOne.replace729_485[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),15007+19683*(t/4096),?_⟩
    change 7422300082+5804752896*t = 2011844530+1207959552*(15007+19683*(t/4096))
    omega
  | p5 hm =>
    refine ⟨_,.breplace729_473,Row314IndependentOwnOne.replace729_473[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),16472+19683*(t/8192),?_⟩
    change 7422300082+5804752896*t = 3983921074+2415919104*(16472+19683*(t/8192))
    omega
  | p6 hm =>
    refine ⟨_,.breplace729_132,Row314IndependentOwnOne.replace729_132[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),14049+19683*(t/16384),?_⟩
    change 7422300082+5804752896*t = 5707681714+4831838208*(14049+19683*(t/16384))
    omega
  | p7 hm =>
    refine ⟨_,.breplace2187_2059,Row314IndependentOwnOne.replace2187_2059[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),2733+6561*(t/32768),?_⟩
    change 7422300082+5804752896*t = 85278183346+28991029248*(2733+6561*(t/32768))
    omega
  | p8 hm =>
    refine ⟨_,.breplace729_11,Row314IndependentOwnOne.replace729_11[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),12277+19683*(t/32768),?_⟩
    change 7422300082+5804752896*t = 9811382194+9663676416*(12277+19683*(t/32768))
    omega
  | p9 hm =>
    refine ⟨_,.breplace729_464,Row314IndependentOwnOne.replace729_464[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),12650+19683*(t/32768),?_⟩
    change 7422300082+5804752896*t = 15816380338+9663676416*(12650+19683*(t/32768))
    omega
  | p10 hm =>
    refine ⟨_,.breplace729_94,Row314IndependentOwnOne.replace729_94[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),0+6561*(t/65536),?_⟩
    change 7422300082+5804752896*t = 65469829042+57982058496*(0+6561*(t/65536))
    omega
  | p11 hm =>
    refine ⟨_,.breplace729_561,Row314IndependentOwnOne.replace729_561[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),12044+19683*(t/65536),?_⟩
    change 7422300082+5804752896*t = 34204438450+19327352832*(12044+19683*(t/65536))
    omega
  | p12 hm =>
    refine ⟨_,.breplace6561_4218,Row314IndependentOwnOne.replace6561_4218[8]'(by decide +kernel),List.getElem_mem (by decide +kernel),12110+19683*(t/65536),?_⟩
    change 7422300082+5804752896*t = 12425777074+19327352832*(12110+19683*(t/65536))
    omega
  | p13 hm =>
    refine ⟨_,.breplace729_424,Row314IndependentOwnOne.replace729_424[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),16488+19683*(t/65536),?_⟩
    change 7422300082+5804752896*t = 30572302258+19327352832*(16488+19683*(t/65536))
    omega
  | p14 hm =>
    refine ⟨_,.breplace729_226,Row314IndependentOwnOne.replace729_226[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),18730+19683*(t/65536),?_⟩
    change 7422300082+5804752896*t = 25322868658+19327352832*(18730+19683*(t/65536))
    omega
  | p15 hm =>
    refine ⟨_,.breplace729_265,Row314IndependentOwnOne.replace729_265[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),14336+19683*(t/131072),?_⟩
    change 7422300082+5804752896*t = 91368411058+38654705664*(14336+19683*(t/131072))
    omega
  | p16 hm =>
    refine ⟨_,.breplace2187_2122,Row314IndependentOwnOne.replace2187_2122[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),729+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 152326131634+77309411328*(729+19683*(t/262144))
    omega
  | p17 hm =>
    refine ⟨_,.breplace2187_1797,Row314IndependentOwnOne.replace2187_1797[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),1750+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 140837539762+77309411328*(1750+19683*(t/262144))
    omega
  | p18 hm =>
    refine ⟨_,.breplace729_28,Row314IndependentOwnOne.replace729_28[18]'(by decide +kernel),List.getElem_mem (by decide +kernel),3139+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 157603286962+77309411328*(3139+19683*(t/262144))
    omega
  | p19 hm =>
    refine ⟨_,.breplace6561_573,Row314IndependentOwnOne.replace6561_573[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),6641+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 84062850994+77309411328*(6641+19683*(t/262144))
    omega
  | p20 hm =>
    refine ⟨_,.breplace2187_1491,Row314IndependentOwnOne.replace2187_1491[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),3722+6561*(t/262144),?_⟩
    change 7422300082+5804752896*t = 390061772722+231928233984*(3722+6561*(t/262144))
    omega
  | p21 hm =>
    refine ⟨_,.breplace2187_663,Row314IndependentOwnOne.replace2187_663[6]'(by decide +kernel),List.getElem_mem (by decide +kernel),4096+6561*(t/262144),?_⟩
    change 7422300082+5804752896*t = 302253494194+231928233984*(4096+6561*(t/262144))
    omega
  | p22 hm =>
    refine ⟨_,.breplace729_582,Row314IndependentOwnOne.replace729_582[7]'(by decide +kernel),List.getElem_mem (by decide +kernel),14120+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 139044769714+77309411328*(14120+19683*(t/262144))
    omega
  | p23 hm =>
    refine ⟨_,.breplace729_614,Row314IndependentOwnOne.replace729_614[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),14979+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 142438322098+77309411328*(14979+19683*(t/262144))
    omega
  | p24 hm =>
    refine ⟨_,.breplace2187_1532,Row314IndependentOwnOne.replace2187_1532[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),15208+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 131469954994+77309411328*(15208+19683*(t/262144))
    omega
  | p25 hm =>
    refine ⟨_,.breplace729_193,Row314IndependentOwnOne.replace729_193[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),15465+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 97791889330+77309411328*(15465+19683*(t/262144))
    omega
  | p26 hm =>
    refine ⟨_,.breplace729_232,Row314IndependentOwnOne.replace729_232[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),16399+19683*(t/262144),?_⟩
    change 7422300082+5804752896*t = 101927735218+77309411328*(16399+19683*(t/262144))
    omega
  | p27 hm =>
    refine ⟨_,.breplace2187_723,Row314IndependentOwnOne.replace2187_723[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),1679+19683*(t/524288),?_⟩
    change 7422300082+5804752896*t = 205744426930+154618822656*(1679+19683*(t/524288))
    omega
  | p28 hm =>
    refine ⟨_,.breplace2187_1429,Row314IndependentOwnOne.replace2187_1429[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),1694+6561*(t/524288),?_⟩
    change 7422300082+5804752896*t = 766973464498+463856467968*(1694+6561*(t/524288))
    omega
  | p29 hm =>
    refine ⟨_,.breplace729_9,Row314IndependentOwnOne.replace729_9[13]'(by decide +kernel),List.getElem_mem (by decide +kernel),2012+6561*(t/524288),?_⟩
    change 7422300082+5804752896*t = 933530324914+463856467968*(2012+6561*(t/524288))
    omega
  | p30 hm =>
    refine ⟨_,.breplace729_219,Row314IndependentOwnOne.replace729_219[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),8617+19683*(t/1048576),?_⟩
    change 7422300082+5804752896*t = 402196516786+309237645312*(8617+19683*(t/1048576))
    omega
  | p31 hm =>
    refine ⟨_,.breplace729_497,Row314IndependentOwnOne.replace729_497[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),9326+19683*(t/1048576),?_⟩
    change 7422300082+5804752896*t = 520122683314+309237645312*(9326+19683*(t/1048576))
    omega
  | p32 hm =>
    refine ⟨_,.breplace2187_1351,Row314IndependentOwnOne.replace2187_1351[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),13862+19683*(t/1048576),?_⟩
    change 7422300082+5804752896*t = 809524252594+309237645312*(13862+19683*(t/1048576))
    omega
  | p33 hm =>
    refine ⟨_,.breplace2187_1741,Row314IndependentOwnOne.replace2187_1741[11]'(by decide +kernel),List.getElem_mem (by decide +kernel),18382+19683*(t/1048576),?_⟩
    change 7422300082+5804752896*t = 555431907250+309237645312*(18382+19683*(t/1048576))
    omega
  | p34 hm =>
    refine ⟨_,.breplace729_711,Row314IndependentOwnOne.replace729_711[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),18962+19683*(t/1048576),?_⟩
    change 7422300082+5804752896*t = 610900135858+309237645312*(18962+19683*(t/1048576))
    omega
  | p35 hm =>
    refine ⟨_,.breplace243_15,Row314IndependentOwnOne.replace243_15[10]'(by decide +kernel),List.getElem_mem (by decide +kernel),2083+2187*(t/2097152),?_⟩
    change 7422300082+5804752896*t = 5913135959986+5566277615616*(2083+2187*(t/2097152))
    omega

theorem requests_iff (t : ℕ) :
    (∃ b, (SixDonor b ∨ (b%4608=946 ∧ ∃ a, Edge a b)) ∧ Edge b (B t)) ↔ Phase t := by
  constructor
  · rintro ⟨b,h,edge⟩
    rw [only_caller edge] at h
    rcases h with one|⟨_,a,co⟩
    · exact (one_iff t).mp one
    exact (no_six co).elim
  exact fun p => ⟨_,Or.inl ((one_iff t).mpr p),caller t⟩

#print axioms no_terminal
#print axioms no_interior
#print axioms only_caller
#print axioms no_six
#print axioms one_iff
#print axioms requests_iff
end CollatzConjecture.Row314Ray40Requests
