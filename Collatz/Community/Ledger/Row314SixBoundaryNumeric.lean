import Collatz.Community.Ledger.Row314SixGradeReplay

namespace CollatzConjecture.Row314SixBoundaryNumeric
open ThreeHeightSixGateCertificates (Form Gate value)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from
  Collatz.Community.Ledger.Row314SixGradeReplay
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
private def row (f g : Form) : Move := ⟨f.constant,f.slope,g.constant,g.slope⟩
private def sixMoves : List Move := [
  ⟨734811058,272097792,290295730,107495424⟩,
  ⟨734811058,272097792,129020338,47775744⟩
]

private def Entry (b g : ℕ) : Prop :=
  (g%576=82 ∧ 64*b≤729*g) ∨
  (g%2304=2098 ∧ 16*b≤729*g) ∨
  (g%4608=946 ∧ 128*b≤729*g ∧ ∃ r∈sixMoves, Hits r b g)

private def gateOK (f : Form) (g : Gate) : Bool := decide (
  (g.form.constant%576=82 ∧ g.form.slope%576=0 ∧
    64*f.constant≤729*g.form.constant ∧ 64*f.slope≤729*g.form.slope) ∨
  (g.form.constant%2304=2098 ∧ g.form.slope%2304=0 ∧
    16*f.constant≤729*g.form.constant ∧ 16*f.slope≤729*g.form.slope) ∨
  (g.form.constant%4608=946 ∧ g.form.slope%4608=0 ∧
    128*f.constant≤729*g.form.constant ∧ 128*f.slope≤729*g.form.slope ∧
    row f g.form∈sixMoves))

private theorem lower_at {f g : Form} {a : ℕ}
    (constant : a*f.constant≤729*g.constant) (slope : a*f.slope≤729*g.slope)
    (t : ℕ) : a*value f t≤729*value g t := by
  change a*(f.constant+f.slope*t)≤729*(g.constant+g.slope*t)
  calc
    _ = a*f.constant+(a*f.slope)*t := by ring
    _ ≤ 729*g.constant+(729*g.slope)*t := Nat.add_le_add constant (Nat.mul_le_mul_right t slope)
    _ = _ := by ring

private theorem gate_sound {f : Form} {g : Gate} (ok : gateOK f g=true)
    (t : ℕ) : Entry (value f t) (value g.form t) := by
  rcases of_decide_eq_true ok with ⟨phase,flat,a,b⟩ | ⟨phase,flat,a,b⟩ | ⟨phase,flat,a,b,mem⟩
  · exact Or.inl ⟨mod_val g.form t _ _ phase flat,lower_at a b t⟩
  · exact Or.inr (Or.inl ⟨mod_val g.form t _ _ phase flat,lower_at a b t⟩)
  · exact Or.inr (Or.inr ⟨mod_val g.form t _ _ phase flat,lower_at a b t,
      row f g.form,mem,t,rfl,rfl⟩)

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Bool := by
  induction tr with
  | @leaf a d gs cs clock reg seeds cert data bases =>
    exact gs.all (gateOK ⟨a+d*cs.length,d⟩)
  | @node a d z o t ih0 ih1 ih2 => exact ih0 && (ih1 && ih2)

private theorem tree_entry {a d : ℕ} (tr : Tree a d) :
    Good tr=true → ∀ t g : ℕ, g∈atTree tr t → Entry (a+d*t) g := by
  induction tr with
  | @leaf a d gs cs clock reg seeds cert data bases =>
    intro ok t g hit
    by_cases small : t<cs.length
    · simp only [atTree,if_pos small,List.not_mem_nil] at hit
    · simp only [atTree,if_neg small] at hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      have checked := List.all_eq_true.mp ok r hr
      have facts := gate_sound checked (t-cs.length)
      have same : value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length)=a+d*t := by
        have sum : cs.length+(t-cs.length)=t := by omega
        change (a+d*cs.length)+d*(t-cs.length)=a+d*t
        calc
          _ = a+d*(cs.length+(t-cs.length)) := by ring
          _ = _ := by rw [sum]
      simpa only [same] using facts
  | @node a d zero one two ih0 ih1 ih2 =>
    intro ok t g hit
    obtain ⟨ok0,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok1,ok2⟩ := Bool.and_eq_true_iff.mp rest
    by_cases z : t%3=0
    · have req : g∈atTree zero (t/3) := by simpa only [atTree,if_pos z] using hit
      have same : a+d*t=a+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih0 ok0 (t/3) g req
    by_cases o : t%3=1
    · have req : g∈atTree one (t/3) := by simpa only [atTree,if_neg z,if_pos o] using hit
      have same : a+d*t=(a+d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+1) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih1 ok1 (t/3) g req
    · have req : g∈atTree two (t/3) := by simpa only [atTree,if_neg z,if_neg o] using hit
      have same : a+d*t=(a+2*d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+2) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [←same] using ih2 ok2 (t/3) g req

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


private theorem request_entry {b g : ℕ} (six : b%4608=946)
    (hit : g∈Row314SixGradeReplay.requests b) : Entry b g := by
  have same : 946+4608*(b/4608)=b := by omega
  simpa only [same] using tree_entry catalogue catalogue_good (b/4608) g hit

/-- Physical lower bounds at the same actual Six request source. -/
theorem request_lower {b g : ℕ} (six : b%4608=946)
    (hit : g∈Row314SixGradeReplay.requests b) :
    (g%576=82 → 64*b≤729*g) ∧
    (g%2304=2098 → 16*b≤729*g) ∧
    (g%4608=946 → 128*b≤729*g) := by
  rcases request_entry six hit with ⟨phase,bound⟩ | ⟨phase,bound⟩ | ⟨phase,bound,_⟩
  · exact ⟨fun _ => bound,by intro other; omega,by intro other; omega⟩
  · exact ⟨by intro other; omega,fun _ => bound,by intro other; omega⟩
  · exact ⟨by intro other; omega,by intro other; omega,fun _ => bound⟩

/-- The two actual internal-six rows, with each source and target sharing
its original natural parameter. -/
theorem internal_six {b g : ℕ} (six : b%4608=946)
    (hit : g∈Row314SixGradeReplay.requests b) (next : g%4608=946) :
    (∃ t : ℕ, b=734811058+272097792*t ∧ g=290295730+107495424*t) ∨
    (∃ t : ℕ, b=734811058+272097792*t ∧ g=129020338+47775744*t) := by
  have found : ∃ r∈sixMoves, Hits r b g := by
    rcases request_entry six hit with ⟨other,_⟩ | ⟨other,_⟩ | ⟨_,_,found⟩
    · omega
    · omega
    · exact found
  obtain ⟨r,mem,t,hb,hg⟩ := found
  simp only [sixMoves,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact Or.inl ⟨t,hb,hg⟩
  · exact Or.inr ⟨t,hb,hg⟩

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
private theorem all_apart : sixMoves.all (fun l => sixMoves.all (apart l))=true := by decide +kernel

/-- The actual two internal-six rows have no consecutive natural occurrence. -/
theorem no_two_six {b g d : ℕ} (six : b%4608=946)
    (first : g∈Row314SixGradeReplay.requests b) (next : g%4608=946)
    (second : d∈Row314SixGradeReplay.requests g) (last : d%4608=946) : False := by
  have get {x y : ℕ} (phase : x%4608=946) (hit : y∈Row314SixGradeReplay.requests x)
      (target : y%4608=946) : ∃ r∈sixMoves, Hits r x y := by
    rcases request_entry phase hit with ⟨other,_⟩ | ⟨other,_⟩ | ⟨_,_,found⟩
    · omega
    · omega
    · exact found
  obtain ⟨p,hp,on⟩ := get six first next
  obtain ⟨q,hq,on'⟩ := get next second last
  exact apart_sound (List.all_eq_true.mp (List.all_eq_true.mp all_apart p hp) q hq) on on'

/-- Whole finite SixBoundary lower bounds; the source and end remain unchanged. -/
theorem boundary_lower {b d : ℕ} (six : b%4608=946)
    (hit : Row314SixGradeReplay.Boundary b d) :
    (d%576=82 → 8192*b≤531441*d) ∧
    (d%2304=2098 → 2048*b≤531441*d) := by
  cases hit with
  | direct edge last =>
    have bounds := request_lower six edge
    constructor
    · intro one
      have scaled := Nat.mul_le_mul_left 729 (bounds.1 one)
      omega
    · intro five
      have scaled := Nat.mul_le_mul_left 729 (bounds.2.1 five)
      omega
  | @viaSix b g d edge next rest =>
    have firstBound := (request_lower six edge).2.2 next
    cases rest with
    | direct ending last =>
      have secondBounds := request_lower next ending
      constructor
      · intro one
        have a := Nat.mul_le_mul_left 64 firstBound
        have z := Nat.mul_le_mul_left 729 (secondBounds.1 one)
        omega
      · intro five
        have a := Nat.mul_le_mul_left 16 firstBound
        have z := Nat.mul_le_mul_left 729 (secondBounds.2.1 five)
        omega
    | @viaSix _ h _ ending more tail =>
      exact (no_two_six six edge next ending more).elim

#print axioms request_lower
#print axioms internal_six
#print axioms no_two_six
#print axioms boundary_lower
end CollatzConjecture.Row314SixBoundaryNumeric
