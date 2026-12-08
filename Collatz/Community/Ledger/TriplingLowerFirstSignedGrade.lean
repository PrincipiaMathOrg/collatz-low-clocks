import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute
import Collatz.Community.Ledger.TriplingLowerFirstSignedGaps
import Collatz.Community.Ledger.ClockTwo4510ThirdClockNeighbor

/-! A signed comparison at the original lower-first parent. The physical
return uses one admitted gate. Fifteen ordinary minus-ten laps carry its
label to the depth-forty signed grade. -/
namespace CollatzConjecture.TriplingLowerFirstSignedGrade
open Function TriplingAffineRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

private abbrev gate : Form := (203896,3538944)
private abbrev first : Form := (5878838,102036672)
private abbrev last : Form := (16991,294912)
private def word : List ℕ := [3,0,3,3,3,3,0,0,3,3,3,5,1,1,1,3]
private theorem cert : follow (fun c => decide (c=gate)) first word=some last := by decide +kernel

/-- A single light gate funds the signed site throughout the physical
ternary progression, independently of the binary height. -/
theorem physical_paid {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {C B : ℕ} (residue : C%531441=30619)
    (parent : 2048*C=81*B+509) (below : TriplingAgreementBelowWith W P B) :
    P (96*C-5) ↔ P 1 := by
  let j:=C/531441
  have rep : C=30619+531441*j := by
    have h:=Nat.mod_add_div C 531441
    rw [residue] at h;exact h.symm
  clear_value j
  have bb : B=774163+13436928*j := by rw [rep] at parent;nlinarith only [parent]
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have wl : W (value gate j) ≤ value gate j := light_sound hw (by decide) _
  have cap : value gate j < B := by rw [bb];dsimp [gate,value];nlinarith only [Nat.zero_le j]
  have use_gate : ∀ c : Form, 0<value c j → value c j%9=1 → decide (c=gate)=true →
      (P (value c j) ↔ P (9*value c j-1)) := by
    intro c pos adm he
    have : c=gate := of_decide_eq_true he
    subst c
    exact below _ pos adm (wl.trans_lt (cap.trans_le rank))
  have route:=walk_label hp use_gate word first last cert
  have start:=hp (value first j)
  have fr : value first j=2*(96*C-5) := by
    rw [rep];dsimp [first,value];clear * -j;omega
  rw [show shortcutStep (value first j)=96*C-5 by rw [fr];simp [shortcutStep]] at start
  have ep : 0<value last j := by dsimp [last,value];positivity
  have fee : 38*value last j<B := by rw [bb];dsimp [last,value];nlinarith only [Nat.zero_le j]
  exact start.symm.trans (route.trans (TriplingInitialInterval38.initial_interval hp hw below ep (fee.trans_le rank)))

private theorem label {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply];exact (hp n).trans (ih _)

/-- At every height at least forty, the same original-rank payment passes
through fifteen signed laps to the stated ternary grade. -/
theorem paid {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u B : ℕ}
    (residue : u%531441=497443) (parent : 2048*(2^40*u)=81*B+509)
    (below : TriplingAgreementBelowWith W P B) : P (9*(3^29*u)-5) ↔ P 1 := by
  have tr : (2^40*u)%531441=30619 := by
    rw [Nat.mul_mod,residue];decide
  have paidSite:=physical_paid hp hw tr parent below
  have pos : 0 < u := by by_contra! h; have : u=0 := Nat.eq_zero_of_le_zero h;subst u;contradiction
  have size : 2≤6*u := by omega
  have lap:=ClockTwo4510LastExit.lowLadderThreeStepIterate 15 (6*u) size
  have pre : 8^15*(6*u)-10=2*(96*(2^40*u)-5) := by clear * -pos;omega
  have post : 9^15*(6*u)-10=2*(9*(3^29*u)-5) := by clear * -pos;omega
  have tag:=label hp (3*15) (8^15*(6*u)-10)
  rw [lap,pre,post] at tag
  have ha (n : ℕ) : P (2*n) ↔ P n := by simpa [shortcutStep] using hp (2*n)
  exact (ha _).symm.trans (tag.symm.trans ((ha _).trans paidSite))

private theorem physical_trit {u j : ℕ} (shape : u=935833603+1549681956*j) :
    u%531441=497443 := by rw [shape,Nat.add_mod,Nat.mul_mod];norm_num

private theorem third {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u B m w j : ℕ}
    (physical : u=935833603+1549681956*j) (parent : 2048*(2^40*u)=81*B+509)
    (inner : 3^29*u=1+4*m) (third : 9*m=1+8*w) (odd : Odd w)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have e:=paid hp hw (physical_trit physical) parent below
  clear physical parent below hw
  obtain ⟨t,ht⟩:=odd
  have label (n a : ℕ) : P a ↔ P (shortcutStep^[n] a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply];exact (hp a).trans (ih _)
  have eqn : 9*(3^29*u)-5=40+2^6*t := by
    rw [inner]
    have a : 9*(1+4*m)=45+2^6*t := by nlinarith only [third,ht]
    rw [a]
    clear * -t;omega
  rw [eqn] at e
  have right:=label 6 (40+2^6*t)
  rw [shortcutIterate_add_pow,show shortcutStep^[6] 40=2 by decide,show shortcutSlope 6 40=3 by decide] at right
  have left:=hp w
  have head : shortcutStep w=2+3*t := by rw [ht];clear * -t;simp [shortcutStep];omega
  rw [head] at left
  exact left.trans (right.symm.trans e)

private theorem second_phase {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {u m w g d : ℕ} (inner : 3^29*u=1+4*m) (third : 9*m=1+4*w)
    (shape : w+1=2^g*d) (phase : (3^g*d)%4=3)
    (funded : P (9*(3^29*u)-5) ↔ P 1) : P w ↔ P 1 := by
  have dp : 0 < d := by by_contra! h;have : d=0 := Nat.eq_zero_of_le_zero h;subst d;simp at phase
  have source : 9*(3^29*u)-5=2^3*(2*w+1) := by
    rw [inner]
    have lhs : 9*(1+4*m)=13+16*w := by nlinarith only [third]
    rw [lhs];clear * -w;omega
  rw [source] at funded
  have hal:=label hp 3 (2^3*(2*w+1))
  rw [shortcutFork_halvings] at hal
  have lo:=label hp g (2^g*d-1)
  have up:=label hp (g+1) (2^(g+1)*d-1)
  rw [adaptive_odd_shift g d dp] at lo
  rw [adaptive_odd_shift (g+1) d dp] at up
  have a : 2^g*d-1=w := by rw [←shape];exact Nat.add_sub_cancel w 1
  have b : 2^(g+1)*d-1=2*w+1 := by rw [pow_succ',Nat.mul_assoc,←shape];clear * -w;omega
  rw [a] at lo
  rw [b,pow_succ',Nat.mul_assoc] at up
  exact lo.trans ((adaptive_free_phase hp phase).trans (up.symm.trans (hal.symm.trans funded)))

/-- The whole third-clock-three family and the free adjacent phase at third clock two. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {u B m w j : ℕ}
    (physical : u=935833603+1549681956*j) (parent : 2048*(2^40*u)=81*B+509)
    (inner : 3^29*u=1+4*m) (branch : (9*m=1+8*w ∧ Odd w) ∨ (9*m=1+4*w ∧ ∃ g d : ℕ, w+1=2^g*d ∧ (3^g*d)%4=3))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let C:=2^40*u
  let s:=1411467665517159063+2337302235907620864*j
  have shape : C=1+729*s := by dsimp [C,s];rw [physical];ring
  have bb : B=19+18432*s := by dsimp [s];rw [physical] at parent;nlinarith only [parent]
  have pos : 0<u := by rw [physical];positivity
  have tern : C%729=1 := by rw [shape];clear * -s;omega
  have fixed:=TriplingLowerFirstSignedGaps.comparison_iff_fixed_gap hp hw tern parent
    (i:=12) (l:=2) (v:=u) rfl pos (by decide) (Or.inr (Or.inl rfl)) below
  change (P (3^30*u-1) ↔ P 1) ∧ ((P (9*C-1) ↔ P 1) ↔ (P (3^30*u-7) ↔ P (3^30*u-1))) at fixed
  have low : P (3*m-1) ↔ P 1 := by
    rcases branch with ⟨eqN,ho⟩|⟨eqN,g,d,sh,ph⟩
    · have z:=label hp 3 (3*m-1)
      rw [ClockTwo4510ThirdClockNeighbor.thirdClock m 3 w (by decide) eqN] at z
      exact z.trans (third hp hw physical parent inner eqN ho below)
    · have z:=label hp 2 (3*m-1)
      rw [ClockTwo4510ThirdClockNeighbor.thirdClock m 2 w (by decide) eqN] at z
      exact z.trans (second_phase hp inner eqN sh ph (paid hp hw (physical_trit physical) parent below))
  have mpos : 0 < m := by rcases branch with h|h <;> clear * -h <;> omega
  have quad : 3^30*u-7=4*(3*m-1) := by
    have e : 3^30*u=3+12*m := by nlinarith only [inner]
    rw [e];clear * -mpos;omega
  have q:=label hp 2 (2^2*(3*m-1))
  rw [shortcutFork_halvings 2] at q
  have uq : P (9*C-1) ↔ P 1 := fixed.2.mpr ((quad.symm ▸ q.trans low).trans fixed.1.symm)
  have l : shortcutStep^[11] B=9*C-1 := by
    rw [show B=19+2^11*(9*s) by rw [bb];ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 19=8 by decide,show shortcutSlope 11 19=729 by decide,shape]
    clear * -s;omega
  have r : shortcutStep^[11] (9*B-1)=C := by
    rw [show 9*B-1=170+2^11*(81*s) by rw [bb];clear * -s;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 170=1 by decide,show shortcutSlope 11 170=9 by decide,shape];ring
  have cli:=label hp 40 C
  change P C ↔ P (shortcutStep^[40] (2^40*u)) at cli
  rw [shortcutFork_halvings] at cli
  have cost : 38*u<B := by nlinarith only [parent,pos]
  have pid:=TriplingInitialInterval38.initial_interval hp hw below pos (cost.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have bl:=label hp 11 B
  have br:=label hp 11 (9*B-1)
  rw [l] at bl;rw [r] at br
  exact (bl.trans uq).trans (br.trans (cli.trans pid)).symm

#print axioms agreement
#print axioms paid
#print axioms physical_paid
end CollatzConjecture.TriplingLowerFirstSignedGrade
