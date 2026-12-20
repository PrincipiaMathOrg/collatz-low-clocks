import Collatz.Community.Ledger.HardSquareReceiptFamily

/-! Exact opening heights for ordinary source wallets by transporting the entire
    predecessor tree of the last vertex before an escape. -/
namespace CollatzConjecture.AffineSourceEscapeTree
open Function TriplingOrbitComponentResidual SourceWalletOrbit

/-- A forward prefix to r, strictly below the proposed opening height. -/
def BelowTo (H r x : ℕ) : Prop :=
  ∃ k, shortcutStep^[k] x = r ∧ ∀ j ≤ k, shortcutStep^[j] x < H

private theorem below_step {H r x y : ℕ} (exit : H ≤ shortcutStep r)
    (xc : x < H) (yc : y < H) (e : shortcutStep x = y) :
    BelowTo H r x ↔ BelowTo H r y := by
  constructor
  · rintro ⟨k, hit, bound⟩
    cases k with
    | zero =>
      change x = r at hit
      subst x
      omega
    | succ k =>
      refine ⟨k, ?_, fun j hj => ?_⟩
      · simpa only [iterate_succ_apply, e] using hit
      · simpa only [iterate_succ_apply, e] using bound (j+1) (by omega)
  · rintro ⟨k, hit, bound⟩
    refine ⟨k+1, by simpa only [iterate_succ_apply, e] using hit, ?_⟩
    intro j hj
    cases j with
    | zero => exact xc
    | succ j => simpa only [iterate_succ_apply, e] using bound j (by omega)

private theorem below_reachable {H r M : ℕ} (cap : M < H) (exit : H ≤ shortcutStep r)
    {a b : Fin M} (path : (ordinaryGraph M).Reachable a b) :
    BelowTo H r (value a) ↔ BelowTo H r (value b) := by
  obtain ⟨w⟩ := path
  induction w with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    rcases e.2 with f | b
    · exact (below_step exit ((value_le _).trans_lt cap) ((value_le _).trans_lt cap) f).trans ih
    · exact (below_step exit ((value_le _).trans_lt cap) ((value_le _).trans_lt cap) b).symm.trans ih

/-- Once the next step of r leaves the band, every ordinary walk starting from
    its capped basin stays there, including walks in any smaller band. -/
theorem reject_before_escape {n C H r : ℕ} (small : C < n) (exit : H ≤ shortcutStep r)
    (arm : BelowTo H r (upper C)) (tree : ∀ y, BelowTo H r y → n ≤ y)
    {M : ℕ} (cap : M < H) : ¬Accept n C M := by
  rintro ⟨a,b,lo,hi,pay⟩
  have start : BelowTo H r (value b) := by simpa only [hi] using arm
  obtain ⟨z,sm,path⟩ : Paid n b := pay.elim
    (fun join => ⟨a, by simpa only [lo] using small, join.symm⟩) (fun both => both.2)
  exact sm.not_ge (tree _ ((below_reachable cap exit path).mp start))

/-- f(t) = base + stride*t. -/
structure Ray where
  base : ℕ
  stride : ℕ
  deriving DecidableEq, Repr

def Ray.eval (f : Ray) (t : ℕ) := f.base + f.stride*t

def Ray.dom (x y : Ray) : Bool := decide (x.base ≤ y.base ∧ x.stride ≤ y.stride)

theorem Ray.eval_le {x y : Ray} (h : x.dom y = true) (t : ℕ) : x.eval t ≤ y.eval t := by
  have h' : x.base ≤ y.base ∧ x.stride ≤ y.stride := of_decide_eq_true h
  exact Nat.add_le_add h'.1 (Nat.mul_le_mul_right t h'.2)

def Ray.double (x : Ray) : Ray := ⟨2*x.base, 2*x.stride⟩
def Ray.oddPre (x : Ray) : Ray := ⟨(2*x.base-1)/3, 2*x.stride/3⟩

private theorem oddPre_eval {x : Ray} {t w : ℕ} (div : x.stride % 3 = 0)
    (res : x.base % 3 = 2) (eq : 3*w+1=2*x.eval t) : x.oddPre.eval t = w := by
  have c : 3*((2*x.base-1)/3)+1=2*x.base := by omega
  have d : 3*(2*x.stride/3)=2*x.stride := by omega
  have id : 3*x.oddPre.eval t+1=2*x.eval t := calc
    _ = (3*((2*x.base-1)/3)+1)+(3*(2*x.stride/3))*t := by unfold Ray.oddPre Ray.eval; ring
    _ = _ := by rw [c,d]; unfold Ray.eval; ring
  omega

/-- A true answer covers every in-band predecessor, at every parameter.
    An exhausted branch succeeds only after it has reached the upper boundary. -/
def closed (n H : Ray) : ℕ → Ray → Bool
  | 0,x => H.dom x
  | k+1,x =>
    if H.dom x then true else
      n.dom x && decide (x.stride % 3 = 0) && closed n H k x.double &&
        (if x.base % 3 = 2 then closed n H k x.oddPre else true)

theorem closed_sound {n H x : Ray} {fuel : ℕ} (cert : closed n H fuel x = true)
    (t y : ℕ) (walk : BelowTo (H.eval t) (x.eval t) y) : n.eval t ≤ y := by
  induction fuel generalizing x y with
  | zero =>
    obtain ⟨k,eq,bound⟩ := walk
    exact False.elim ((eq ▸ bound k le_rfl).not_ge (Ray.eval_le cert t))
  | succ k ih =>
    rw [closed] at cert
    split at cert
    next out =>
      obtain ⟨j,eq,bound⟩ := walk
      exact False.elim ((eq ▸ bound j le_rfl).not_ge (Ray.eval_le out t))
    next inside =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
      obtain ⟨⟨⟨high,div⟩,evenBranch⟩,oddBranch⟩ := cert
      obtain ⟨j,hit,bound⟩ := walk
      cases j with
      | zero =>
        change y = x.eval t at hit
        exact hit ▸ Ray.eval_le high t
      | succ j =>
        let w := shortcutStep^[j] y
        have nextStep : shortcutStep w = x.eval t := by simpa only [iterate_succ_apply'] using hit
        have tail : BelowTo (H.eval t) w y := ⟨j,rfl,fun i hi => bound i (by omega)⟩
        unfold shortcutStep at nextStep
        split at nextStep
        next par =>
          rw [Nat.even_iff] at par
          have eq : x.double.eval t=w := calc
            _ = 2*x.eval t := by unfold Ray.double Ray.eval; ring
            _ = _ := by omega
          apply ih (x:=x.double) (y:=y) evenBranch
          simpa only [eq] using tail
        next par =>
          rw [Nat.even_iff] at par
          have e : 3*w+1=2*x.eval t := by omega
          have mod : x.eval t % 3=x.base%3 := by
            unfold Ray.eval
            rw [Nat.add_mod, Nat.mul_mod, div]
            simp
          have res : x.base%3=2 := by omega
          rw [if_pos res] at oddBranch
          apply ih (x:=x.oddPre) (y:=y) oddBranch
          simpa only [oddPre_eval div res e] using tail

end CollatzConjecture.AffineSourceEscapeTree

namespace CollatzConjecture.AffineSourceEscapeTree
open Function TriplingOrbitComponentResidual SourceWalletOrbit

def Ray.after (f : Ray) (j : ℕ) : Ray :=
  ⟨shortcutStep^[j] f.base, shortcutSlope j f.base * (f.stride/2^j)⟩

theorem Ray.after_eval (f : Ray) {j : ℕ} (div : 2^j ∣ f.stride) (t : ℕ) :
    shortcutStep^[j] (f.eval t) = (f.after j).eval t :=
  ForwardSourceReduction.iterate_on_ray div t

def Ray.below (x y : Ray) : Prop := x.base < y.base ∧ x.stride ≤ y.stride
instance (x y : Ray) : Decidable (x.below y) := by unfold Ray.below; infer_instance

theorem Ray.eval_lt {x y : Ray} (h : x.below y) (t : ℕ) : x.eval t < y.eval t :=
  Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right t h.2)

/-- Data taken from a physical seed. The two clocks at the meeting need not be equal. -/
structure Lift where
  parent : Ray
  mate : Ray
  last : ℕ
  armClock : ℕ
  mateClock : ℕ
  fuel : ℕ

def Lift.source (w : Lift) : Ray := ⟨4*w.parent.base-1,4*w.parent.stride⟩
def Lift.arm (w : Lift) : Ray := ⟨9*w.parent.base-1,9*w.parent.stride⟩
def Lift.root (w : Lift) := w.arm.after w.last
def Lift.height (w : Lift) := w.arm.after (w.last+1)

/-- Both coefficients of every height comparison are checked. The inverse tree
    supplies the quantifier over paths of arbitrary length and all smaller mates. -/
structure Evidence (w : Lift) : Prop where
  parentPos : 0 < w.parent.base
  matePos : 0 < w.mate.base
  smaller : w.mate.below w.source
  clocks : w.last+1 ≤ w.armClock
  armDiv : 2^w.armClock ∣ w.arm.stride
  mateDiv : 2^w.mateClock ∣ w.mate.stride
  meeting : w.arm.after w.armClock = w.mate.after w.mateClock
  before : ∀ j : Fin (w.last+1), (w.arm.after j.val).below w.height
  armFits : ∀ j : Fin (w.armClock+1), (w.arm.after j.val).dom w.height = true
  mateFits : ∀ j : Fin (w.mateClock+1), (w.mate.after j.val).dom w.height = true
  tree : closed w.source w.height w.fuel w.root = true

theorem source_value {w : Lift} (positive : 0 < w.parent.base) (t : ℕ) :
    w.source.eval t = 4*w.parent.eval t-1 := by
  simp only [Lift.source, Ray.eval, Nat.mul_add, Nat.mul_assoc]
  omega

/-- Reusable exact least-height test for a supplied row-zero source and its lifts. -/
theorem opens_iff {w : Lift} (ok : Evidence w) (t M : ℕ) :
    Accept (4*w.parent.eval t-1) (w.parent.eval t) M ↔ w.height.eval t ≤ M := by
  have pos : 0 < w.parent.eval t := (ok.parentPos).trans_le (Nat.le_add_right ..)
  have uEq : w.arm.eval t = upper (w.parent.eval t) := by
    simp only [Lift.arm, upper, Ray.eval, Nat.mul_add, Nat.mul_assoc]
    have := ok.parentPos
    omega
  have aclock (j : ℕ) (hj : j ≤ w.armClock) :
      shortcutStep^[j] (upper (w.parent.eval t)) = (w.arm.after j).eval t := by
    rw [←uEq]
    exact Ray.after_eval _ ((Nat.pow_dvd_pow 2 hj).trans ok.armDiv) t
  have mclock (j : ℕ) (hj : j ≤ w.mateClock) :
      shortcutStep^[j] (w.mate.eval t) = (w.mate.after j).eval t :=
    Ray.after_eval _ ((Nat.pow_dvd_pow 2 hj).trans ok.mateDiv) t
  have small : w.parent.eval t < 4*w.parent.eval t-1 := by omega
  have beforeRoot : BelowTo (w.height.eval t) (w.root.eval t) (upper (w.parent.eval t)) := by
    refine ⟨w.last, aclock _ ((Nat.le_succ _).trans ok.clocks), ?_⟩
    intro j hj
    rw [aclock j (hj.trans ((Nat.le_succ _).trans ok.clocks))]
    exact Ray.eval_lt (ok.before ⟨j,by omega⟩) t
  have exit : shortcutStep (w.root.eval t) = w.height.eval t := by
    rw [show w.root.eval t = shortcutStep^[w.last] (upper (w.parent.eval t)) from
      (aclock _ ((Nat.le_succ _).trans ok.clocks)).symm]
    exact (iterate_succ_apply' shortcutStep w.last _).symm.trans (aclock _ ok.clocks)
  constructor
  · intro accepts
    by_contra! miss
    refine reject_before_escape small exit.ge beforeRoot ?_ miss accepts
    intro y walk
    rw [←source_value ok.parentPos t]
    exact closed_sound ok.tree t y walk
  · intro cap
    have upos : 0 < upper (w.parent.eval t) := by unfold upper; omega
    have ypos : 0 < w.mate.eval t := (ok.matePos).trans_le (Nat.le_add_right ..)
    have fromArm (j : ℕ) (hj : j ≤ w.armClock) : shortcutStep^[j] (upper (w.parent.eval t)) ≤ M := by
      rw [aclock j hj]
      exact (Ray.eval_le (ok.armFits ⟨j,by omega⟩) t).trans cap
    have fromMate (j : ℕ) (hj : j ≤ w.mateClock) : shortcutStep^[j] (w.mate.eval t) ≤ M := by
      rw [mclock j hj]
      exact (Ray.eval_le (ok.mateFits ⟨j,by omega⟩) t).trans cap
    have meet : shortcutStep^[w.armClock] (upper (w.parent.eval t)) =
        shortcutStep^[w.mateClock] (w.mate.eval t) := by
      rw [aclock _ le_rfl, mclock _ le_rfl, ok.meeting]
    obtain ⟨b,y,bv,yv,way⟩ :=
      AffineSourceWalletShare.capped_ordinary upos ypos fromArm fromMate meet
    have high : upper (w.parent.eval t) ≤ M := fromArm 0 (Nat.zero_le _)
    have pc : w.parent.eval t ≤ M := by unfold upper at high; omega
    let a : Fin M := vertex (w.parent.eval t) pos pc
    have av : value a = w.parent.eval t := value_vertex pos pc
    refine ⟨a,b,av,bv,Or.inr ⟨⟨a,by simpa only [av] using small,SimpleGraph.Reachable.refl _⟩,y,?_,way⟩⟩
    rw [yv,←source_value ok.parentPos t]
    exact Ray.eval_lt ok.smaller t

/-- Keep the parity of the supplied source 788583 through the mixed receipt. -/
def original : Lift :=
  ⟨⟨197146, 2^92*3^27⟩,
   ⟨666759, 127706828613994877745095893618315169127264⟩,37,92,5,91⟩

/-- Keep the last pre-escape component and change the parity of its first
    escaping vertex. The last four steps of the new upper word are OOEE. -/
def raised : Lift :=
  ⟨⟨43340759168566096781450498367750682, 2^53*3^40⟩,
   ⟨160494221391897300813256463629351717,405511191808905139413122661745907538⟩,
   38,53,1,114⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem original_evidence : Evidence original := by constructor <;> decide +kernel

theorem raised_evidence : Evidence raised := by constructor <;> decide +kernel

/-- Integer formulas in the physical parent, including the intercept. -/
theorem original_price (t : ℕ) :
    2^38*original.height.eval t = 3^32*original.parent.eval t + 372477027788006 := by
  change 274877906944*(1329011468+254550406149423216090222668092576061800316928*t) =
    1853020188851841*(197146+37760129800557215204114641470653152100352*t)+372477027788006
  omega

theorem raised_price (t : ℕ) :
    2^39*raised.height.eval t = 3^33*raised.parent.eval t + 1117705961270962 := by
  change 549755813888*(438256220547474229420732316683883088896+1107315894432850300690766948340824850432*t) =
    5559060566555523*(43340759168566096781450498367750682+109506515262207869483735826240110592*t)+1117705961270962
  omega

#print axioms opens_iff
#print axioms original_evidence
#print axioms raised_evidence
#print axioms original_price
#print axioms raised_price
end CollatzConjecture.AffineSourceEscapeTree

namespace CollatzConjecture.AffineSourceEscapeTree
open Function TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingOrbitComponentResidual
open SourceWalletOrbit FullHorizonOccupancy MarkedBandSources AffinePhysicalShare

theorem seed_height (M : ℕ) : Accept 788583 197146 M ↔ 1329011468 ≤ M :=
  opens_iff original_evidence 0 M

theorem seed_live : LiveAt paperRequests 788583 197146 :=
  ⟨TiedPaperSourceResidue.rowZero, TiedPaperSourceResidue.row_zero_paper,1368,rfl,rfl,
    by decide +kernel⟩

theorem raised_from_seed (t : ℕ) : raised.parent.eval t =
    197146+(2^38*3^40)*(12969+32768*t) := by
  change 43340759168566096781450498367750682+109506515262207869483735826240110592*t =
    197146+3341873634710933516959711494144*(12969+32768*t)
  omega

theorem raised_above (t : ℕ) : 10111*raised.parent.eval t < raised.height.eval t := by
  change 10111*(43340759168566096781450498367750682+109506515262207869483735826240110592*t) <
    438256220547474229420732316683883088896+1107315894432850300690766948340824850432*t
  omega

theorem raised_fits (t : ℕ) : raised.height.eval t ≤ 10112*raised.parent.eval t := by
  change 438256220547474229420732316683883088896+1107315894432850300690766948340824850432*t ≤
    10112*(43340759168566096781450498367750682+109506515262207869483735826240110592*t)
  omega

/-- The target counted against all of the original sparse parents. -/
def ExactLive (w : Lift) (C : ℕ) : Prop :=
  ∃ t, C = w.parent.eval t ∧ LiveAt paperRequests (4*C-1) C ∧
    ∀ M, Accept (4*C-1) C M ↔ w.height.eval t ≤ M

private theorem occurrence {w : Lift} {a d t : ℕ} (base : w.parent.base = 154+144*a)
    (stride : w.parent.stride = 144*d) (alive : Live (4*w.parent.eval t-1)) :
    LiveAt paperRequests (4*w.parent.eval t-1) (w.parent.eval t) := by
  have par : w.parent.eval t = 154+144*(a+d*t) := by
    rw [Ray.eval,base,stride]; ring
  have size (n : ℕ) (pos : 0<n) : n.size=n.log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
  refine ⟨TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,a+d*t,?_,?_,?_⟩
  · change 615+576*(a+d*t)=4*w.parent.eval t-1
    rw [par]; omega
  · exact par.symm
  · rw [size _ alive.1]
    exact (live_iff_drops alive.1).mp alive

private theorem stream_source {w : Lift} {h v : ℕ} (base : 0 < w.parent.base)
    (stride : 4*w.parent.stride = 2^h*v) (t : ℕ) :
    4*w.parent.eval t-1 = (4*w.parent.base-1)+(2^h*v)*t := by
  rw [←source_value base t]
  change 4*w.parent.base-1+(4*w.parent.stride)*t=_
  rw [stride]

private theorem counted {w : Lift} {a d h v e r shift X : ℕ}
    (ok : Evidence w) (base : w.parent.base = 154+144*a) (stride : w.parent.stride = 144*d)
    (scale : 4*w.parent.stride=2^h*v)
    (b : Bounds (4*w.parent.base-1) h v e r w.parent.base w.parent.stride shift)
    (large : 2^shift ≤ X) (paper : 51208120046 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^(shift+5)*(upTo (ExactLive w) X).card := by
  apply sparse_share b _ _ large paper
  intro t alive
  refine ⟨t,rfl,?_,fun M => opens_iff ok t M⟩
  apply occurrence base stride
  rwa [stream_source ok.parentPos scale]

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem original_bounds : Bounds 788583 94 (3^27) 44 75 original.parent.base original.parent.stride 212 := by
  refine ⟨⟨3812798742493,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have pre : ∀ j : Fin 95, 2^j.val ≤ shortcutSlope j.val 788583 := by decide +kernel
  exact fun j hj => pre ⟨j,by omega⟩

private theorem raised_bounds : Bounds (4*raised.parent.base-1) 55 (3^40) 65 111
    raised.parent.base raised.parent.stride 230 := by
  refine ⟨⟨6078832729528464400,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have pre : ∀ j : Fin 56, 2^j.val ≤ shortcutSlope j.val (4*raised.parent.base-1) := by decide +kernel
  exact fun j hj => pre ⟨j,by omega⟩

theorem original_share (X : ℕ) (large : 2^212 ≤ X) : (SymmetricShare.sparseUpTo X).card ≤
    18822*24*2^217*(upTo (ExactLive original) X).card :=
  counted (a:=1368) (d:=original.parent.stride/144) original_evidence (by decide) (by decide)
    (by decide) original_bounds large ((by decide : 51208120046 ≤ 2^212).trans large)

theorem raised_share (X : ℕ) (large : 2^230 ≤ X) : (SymmetricShare.sparseUpTo X).card ≤
    18822*24*2^235*(upTo (ExactLive raised) X).card :=
  counted (a:=(raised.parent.base-154)/144) (d:=raised.parent.stride/144) raised_evidence
    (by decide) (by decide) (by decide) raised_bounds large ((by decide : 51208120046 ≤ 2^230).trans large)

/-- A supplied live member of the raised progression. Its final short-path vertex
    was prescribed to start 180 odd steps to guarantee enough height for liveness. -/
abbrev witnessIndex : ℕ := 1137165335833481413137689102388722561605300234706942757

theorem raised_witness : LiveAt paperRequests (4*raised.parent.eval witnessIndex-1)
    (raised.parent.eval witnessIndex) := by
  apply occurrence (a:=(raised.parent.base-154)/144) (d:=raised.parent.stride/144) (by decide) (by decide)
  exact (live_iff_drops (by decide)).mpr (by decide +kernel)

/-- No integer policy with multiplier below 10112 covers every live tied row-zero source. -/
theorem necessary_K {K : ℕ}
    (all : ∀ t, let C := 154+144*t
      LiveAt paperRequests (4*C-1) C → Accept (4*C-1) C (K*C)) : 10112 ≤ K := by
  let C := raised.parent.eval witnessIndex
  have row : C=154+144*((C-154)/144) := by decide
  have useRow := all ((C-154)/144)
  dsimp only at useRow
  rw [←row] at useRow
  have paid : Accept (4*C-1) C (K*C) := useRow raised_witness
  have price := (opens_iff raised_evidence witnessIndex (K*C)).mp paid
  by_contra! small
  have cut : K*C ≤ 10111*C := Nat.mul_le_mul_right C (by omega)
  exact (raised_above witnessIndex).not_ge (price.trans cut)

#print axioms seed_live
#print axioms raised_share
#print axioms original_share
#print axioms raised_witness
#print axioms necessary_K
end CollatzConjecture.AffineSourceEscapeTree
