import Collatz.Community.Ledger.Row314OwnGradeReplay

namespace CollatzConjecture.Row314NearOwnNoPrefix
open ThreeHeightSixGateCertificates (Form value)
open Row314FootOne (Ticket)
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from
  Collatz.Community.Ledger.Row314OwnGradeReplay
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

private structure Move where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
private def Hits (r : Move) (x y : ℕ) : Prop :=
  ∃ t : ℕ, x=r.a+r.b*t ∧ y=r.c+r.d*t

private def rawNear : List Move := [
  ⟨13884422482,24794911296,27395086546,48922361856⟩,
  ⟨1844626391506,6025163444928,1704136773394,5566277615616⟩,
  ⟨324359031826,18075490334784,399540457234,22265110462464⟩,
  ⟨7205027986,8264970432,3554025490,4076863488⟩,
  ⟨3531707794,8264970432,3097042066,7247757312⟩,
  ⟨244699282,2754990144,241405714,2717908992⟩,
  ⟨253517266,306110016,375157522,452984832⟩,
  ⟨151480594,306110016,224162578,452984832⟩,
  ⟨661663954,918330048,979137298,1358954496⟩,
  ⟨355553938,918330048,526152466,1358954496⟩,
  ⟨49443922,918330048,73167634,1358954496⟩,
  ⟨853176798802,6025163444928,1576395050770,11132555231232⟩,
  ⟨590733586,918330048,655630354,1019215872⟩,
  ⟨794806930,918330048,1568218258,1811939328⟩,
  ⟨58845141010,2008387814976,81545105170,2783138807808⟩,
  ⟨3576711662866,18075490334784,4405738311442,22265110462464⟩
]

def nearOwn : List (ℕ × ℕ × ℕ × ℕ) :=
  rawNear.map (fun r => (r.a,r.b,r.c,r.d))

private def apart (l r : Move) : Bool :=
  decide (l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b)

private theorem apart_sound {l r : Move} (ok : apart l r=true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z) : False := by
  obtain ⟨u,_,hy⟩ := first
  obtain ⟨v,hy',_⟩ := second
  have eq := congrArg (fun n => n % Nat.gcd l.d r.b) (hy.symm.trans hy')
  have dl : l.d % Nat.gcd l.d r.b=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have dr : r.b % Nat.gcd l.d r.b=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have neq : l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b := of_decide_eq_true ok
  apply neq
  simpa only [Nat.add_mod,Nat.mul_mod,dl,dr,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using eq

/-- A strict product lower bound before imposing the shared middle endpoint. -/
private def large (l r : Move) : Bool := decide (
  21*l.a*r.a < 10*l.c*r.c ∧
  21*l.b*r.a < 10*l.d*r.c ∧
  21*l.a*r.b < 10*l.c*r.d ∧
  21*l.b*r.b < 10*l.d*r.d)

private theorem large_sound {l r : Move} (ok : large l r=true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z)
    (bound : 10*z≤21*x) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := of_decide_eq_true ok
  obtain ⟨u,hx,hy⟩ := first
  obtain ⟨v,hy',hz⟩ := second
  rw [hx,hz] at bound
  have meet : l.c+l.d*u=r.a+r.b*v := hy.symm.trans hy'
  have s1 := Nat.add_lt_add_of_lt_of_le h0 (Nat.mul_le_mul_right u h1.le)
  have s2 := Nat.add_lt_add_of_lt_of_le s1 (Nat.mul_le_mul_right v h2.le)
  have s3 := Nat.add_lt_add_of_lt_of_le s2 (Nat.mul_le_mul_right (u*v) h3.le)
  have strict : 21*(l.a+l.b*u)*(r.a+r.b*v) < 10*(l.c+l.d*u)*(r.c+r.d*v) := by
    calc
      _ = 21*l.a*r.a+(21*l.b*r.a)*u+(21*l.a*r.b)*v+(21*l.b*r.b)*(u*v) := by ring
      _ < 10*l.c*r.c+(10*l.d*r.c)*u+(10*l.c*r.d)*v+(10*l.d*r.d)*(u*v) := s3
      _ = _ := by ring
  have weak : 10*(l.c+l.d*u)*(r.c+r.d*v) ≤ 21*(l.a+l.b*u)*(r.a+r.b*v) := by
    rw [meet]
    calc
      _ = (10*(r.c+r.d*v))*(r.a+r.b*v) := by ring
      _ ≤ (21*(l.a+l.b*u))*(r.a+r.b*v) := Nat.mul_le_mul_right _ bound
      _ = _ := by ring
  exact (Nat.not_lt_of_ge weak strict)

private def wrongOwn (f : Form) : Bool :=
  decide (f.slope%576=0 ∧ f.constant%576≠82)

private theorem wrongOwn_sound {f : Form} (ok : wrongOwn f=true) (t : ℕ)
    (one : value f t%576=82) : False := by
  obtain ⟨flat,miss⟩ := of_decide_eq_true ok
  apply miss
  change (f.constant+f.slope*t)%576=82 at one
  simpa only [Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using one

private def row (f g : Form) : Move := ⟨f.constant,f.slope,g.constant,g.slope⟩
private def ticketOK (f : Form) (r : Ticket) : Bool :=
  wrongOwn r.gate.form || rawNear.all (fun q => large (row f r.gate.form) q || apart (row f r.gate.form) q)

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Bool := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    exact rs.all (ticketOK ⟨a+d*cs.length,d⟩)
  | @node a d z o t ih0 ih1 ih2 => exact ih0 && (ih1 && ih2)

private theorem tree_no_prefix {a d : ℕ} (tr : Tree a d) :
    Good tr=true → ∀ t g z : ℕ, g∈atTree tr t → g%576=82 →
    (∃ q∈rawNear, Hits q g z) → 10*z≤21*(a+d*t) → False := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    intro ok t g z hit one near bound
    by_cases small : t<cs.length
    · simp only [atTree,if_pos small,List.not_mem_nil] at hit
    · simp only [atTree,if_neg small] at hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have checked := List.all_eq_true.mp ok r hr
      rcases Bool.or_eq_true_iff.mp checked with wrong | checks
      · exact wrongOwn_sound wrong _ one
      · obtain ⟨q,hq,second⟩ := near
        have first : Hits (row ⟨a+d*cs.length,d⟩ r.gate.form) (a+d*t)
            (value r.gate.form (t-cs.length)) := by
          refine ⟨t-cs.length,?_,rfl⟩
          have sum : cs.length+(t-cs.length)=t := by omega
          change a+d*t=(a+d*cs.length)+d*(t-cs.length)
          calc
            _ = a+d*(cs.length+(t-cs.length)) := by rw [sum]
            _ = _ := by ring
        have caseOK := List.all_eq_true.mp checks q hq
        rcases Bool.or_eq_true_iff.mp caseOK with tooLarge | disjoint
        · exact large_sound tooLarge first second bound
        · exact apart_sound disjoint first second
  | @node a d zero one two ih0 ih1 ih2 =>
    intro ok t g z hit own near bound
    obtain ⟨ok0,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp rest
    by_cases z0 : t%3=0
    · have req : g∈atTree zero (t/3) := by simpa only [atTree,if_pos z0] using hit
      have same : a+d*t=a+(3*d)*(t/3) := by
        have div : t=3*(t/3) := by omega
        conv_lhs => rw [div]
        ring
      exact ih0 ok0 (t/3) g z req own near (by simpa only [←same] using bound)
    by_cases z1 : t%3=1
    · have req : g∈atTree one (t/3) := by simpa only [atTree,if_neg z0,if_pos z1] using hit
      have same : a+d*t=(a+d)+(3*d)*(t/3) := by
        have div : t=3*(t/3)+1 := by omega
        conv_lhs => rw [div]
        ring
      exact ih1 ok1 (t/3) g z req own near (by simpa only [←same] using bound)
    · have req : g∈atTree two (t/3) := by simpa only [atTree,if_neg z0,if_neg z1] using hit
      have same : a+d*t=(a+2*d)+(3*d)*(t/3) := by
        have div : t=3*(t/3)+2 := by omega
        conv_lhs => rw [div]
        ring
      exact ih2 ok2 (t/3) g z req own near (by simpa only [←same] using bound)

private theorem checked0 : Good sub0=true := by decide +kernel
private theorem checked1 : Good sub1=true := by decide +kernel
private theorem checked2 : Good sub2=true := by decide +kernel
private theorem checked3 : Good sub3=true := by decide +kernel
private theorem checked4 : Good sub4=true := by decide +kernel
private theorem checked5 : Good sub5=true := by decide +kernel
private theorem checked6 : Good sub6=true := by decide +kernel
private theorem checked7 : Good sub7=true := by decide +kernel
private theorem checked8 : Good sub8=true := by decide +kernel
private theorem checked9 : Good sub9=true := by decide +kernel
private theorem checked10 : Good sub10=true := by decide +kernel
private theorem checked11 : Good sub11=true := by decide +kernel
private theorem checked12 : Good sub12=true := by decide +kernel
private theorem checked13 : Good sub13=true := by decide +kernel
private theorem checked14 : Good sub14=true := by decide +kernel
private theorem checked15 : Good sub15=true := by decide +kernel
private theorem checked16 : Good sub16=true := by decide +kernel
private theorem checked17 : Good sub17=true := by decide +kernel
private theorem checked18 : Good sub18=true := by decide +kernel
private theorem checked19 : Good sub19=true := by decide +kernel
private theorem checked20 : Good sub20=true := by decide +kernel
private theorem checked21 : Good sub21=true := by decide +kernel
private theorem checked22 : Good sub22=true := by decide +kernel
private theorem checked23 : Good sub23=true := by decide +kernel
private theorem checked24 : Good sub24=true := by decide +kernel
private theorem checked25 : Good sub25=true := by decide +kernel
private theorem checked26 : Good sub26=true := by decide +kernel

private theorem catalogue_good : Good catalogue=true := by
  change (((Good sub0 && (Good sub9 && Good sub18)) && ((Good sub3 && (Good sub12 && Good sub21)) && (Good sub6 && (Good sub15 && Good sub24)))) && (((Good sub1 && (Good sub10 && Good sub19)) && ((Good sub4 && (Good sub13 && Good sub22)) && (Good sub7 && (Good sub16 && Good sub25)))) && ((Good sub2 && (Good sub11 && Good sub20)) && ((Good sub5 && (Good sub14 && Good sub23)) && (Good sub8 && (Good sub17 && Good sub26))))))=true
  simp only [checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,Bool.true_and]


/-- One genuine own request followed by a listed near-own ray is too large
for the original 21/10 cutoff. No price or semantic label hypothesis occurs. -/
theorem own_prefix_growth {b g d : ℕ} (one : b%576=82)
    (request : g∈Row314OwnGradeReplay.requests b) (next : g%576=82)
    (near : ∃ r∈nearOwn, ∃ t : ℕ,
      g=r.1+r.2.1*t ∧ d=r.2.2.1+r.2.2.2*t) : 21*b<10*d := by
  by_contra outside
  have bound : 10*d≤21*b := Nat.le_of_not_gt outside
  obtain ⟨r,mem,t,hg,hd⟩ := near
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  have same : 82+576*(b/576)=b := by omega
  exact tree_no_prefix catalogue catalogue_good (b/576) g d request next
    ⟨q,hq,t,hg,hd⟩ (by simpa only [same] using bound)

#print axioms own_prefix_growth
end CollatzConjecture.Row314NearOwnNoPrefix
