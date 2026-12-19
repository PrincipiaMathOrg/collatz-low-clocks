import Collatz.Community.Ledger.OriginalSignedWallTerminalExit
import Collatz.Community.Ledger.ShortCanonicalTowerChart

/-! # Factoring an original-pair comparison through its doubled parent

Writing B=2^d u sends the two upper arms of B and 2B to the adjacent
pair h−1, 3h−1 with h=3^d·9u. The lower arms already meet. A reversed
return from Y to the doubled pair therefore reduces the entire two-arm
test to one ordinary meeting. The 19-denominator exit provides such a
return after exactly 29 synchronous steps on a whole ternary class.
-/
namespace CollatzConjecture.OriginalPairDoublingTransfer

open Function
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (Coupled upper)
open TriplingProfile214ThickOriginalS (T even_step odd_run_endpoint)
open private trans sym from Collatz.Community.Ledger.OriginalSinglePairReduction
open private crest_pair from Collatz.Community.Ledger.SparseRow6138Meeting
open private halves from Collatz.Community.Ledger.SparseReturnClockBarrier
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open OriginalSignedWallTerminalExit (Exit Address)

def crest (d u : ℕ) := 3^d*(9*u)

private theorem tails {x y a b i j : ℕ} (l : T^[i] x=a) (r : T^[j] y=b) :
    Meet x y ↔ Meet a b := by
  have lo : Meet x a := ⟨i,0,l⟩
  have hi : Meet y b := ⟨j,0,r⟩
  exact ⟨fun h=>trans (sym lo) (trans h hi),fun h=>trans lo (trans h (sym hi))⟩

/-- Any power-of-two dilation of an original pair is controlled by one
tower comparison. The two ordinary clocks are independent. -/
theorem scale_iff (r : ℕ) {B d u : ℕ} (form : B=2^d*u) (up : 0<u) :
    Coupled B (2^r*B) ↔ Meet (crest d u-1) (3^r*crest d u-1) := by
  have low : Meet B (2^r*B) := ⟨0,r,(halves r B).symm⟩
  have high : Coupled B (2^r*B) ↔ Meet (upper B) (upper (2^r*B)) := by
    constructor
    · rintro (⟨_,h⟩|⟨l,r⟩)
      · exact h
      · exact trans r (trans (sym low) l)
    · intro h;exact Or.inl ⟨low,h⟩
  rw [high]
  apply tails (i:=d) (j:=d+r)
  · rw [form,show upper (2^d*u)=2^d*(9*u)-1 by unfold upper;ring_nf,
      odd_run_endpoint _ _ (by positivity)];rfl
  · rw [form,show upper (2^r*(2^d*u))=2^(d+r)*(9*u)-1 by unfold upper;rw [pow_add];ring_nf,
      odd_run_endpoint _ _ (by positivity),pow_add];unfold crest;ring_nf

theorem doubling_iff {B d u : ℕ} (form : B=2^d*u) (up : 0<u) :
    Coupled B (2*B) ↔ Meet (crest d u-1) (3*crest d u-1) := by
  simpa only [pow_one] using scale_iff 1 form up

/-- All binary depths share the two-step finish at h congruent to 3
modulo four. -/
theorem doubling_of_phase {B d u : ℕ} (form : B=2^d*u) (up : 0<u) (phase : crest d u%4=3) :
    Coupled B (2*B) := by
  obtain ⟨_,r,l⟩:=crest_pair phase
  exact (doubling_iff form up).mpr ⟨2,2,l.trans r.symm⟩

/-- A different residue reduces exactly to an ordinary original pair. -/
theorem doubling_iff_original {B d u D : ℕ} (form : B=2^d*u) (up : 0<u)
    (phase : crest d u%8=5) (center : 8*D=3*crest d u+1) :
    Coupled B (2*B) ↔ Meet D (upper D) := by
  obtain ⟨_,l,r,_⟩:=TowerClockChart.prefix_values phase center
  exact (doubling_iff form up).trans (tails l r)

private theorem plus_head (q : ℕ) : T^[3] ((8*q+1)-1)=q ∧ T^[3] (3*(8*q+1)-1)=9*q+1 := by
  constructor
  · rw [Nat.add_sub_cancel];exact halves 3 q
  · change T (T (T (3*(8*q+1)-1)))=9*q+1
    rw [show 3*(8*q+1)-1=2*(12*q+1) by omega,even_step,
      show 12*q+1=2*(6*q)+1 by ring,TriplingProfile214ThickOriginalS.odd_step,
      show 3*(6*q)+2=2*(9*q+1) by ring,even_step]

/-- For an odd cofactor this exhausts every possible dyadic phase.
The two unresolved forms have one smaller state variable than the
adjacent tower and are written directly at positive integers. -/
theorem doubling_classification {B d u : ℕ} (form : B=2^d*u) (odd : Odd u) :
    let h:=crest d u
    Coupled B (2*B) ↔ if h%4=3 then True else if h%8=5 then
      Meet ((3*h+1)/8) (upper ((3*h+1)/8)) else Meet (h/8) (9*(h/8)+1) := by
  dsimp only
  by_cases fast : crest d u%4=3
  · rw [ite_eq_left fast];exact ⟨fun _=>trivial,fun _=>doubling_of_phase form odd.pos fast⟩
  rw [ite_eq_right fast]
  by_cases minus : crest d u%8=5
  · rw [ite_eq_left minus];apply doubling_iff_original form odd.pos minus;omega
  rw [ite_eq_right minus,doubling_iff form odd.pos]
  have ho : Odd (crest d u) := (show Odd (3^d) from (by decide : Odd (3:ℕ)).pow).mul
    ((by decide : Odd (9:ℕ)).mul odd)
  have bit:=Nat.odd_iff.mp ho
  have shape : crest d u=8*(crest d u/8)+1 := by omega
  have ⟨l,r⟩:=plus_head (crest d u/8)
  rw [←shape] at l r
  exact tails l r

/-- The six-step adjacent-tower entrance gives a comparison for a
separate class, with an unbounded meeting clock. -/
theorem doubling_of_long_phase {B d u n v : ℕ} (form : B=2^d*u) (up : 0<u) (vp : 0<v)
    (head : crest d u+7=2^(n+6)*v) (phase : 9*3^n*v%4=3) : Coupled B (2*B) := by
  have m:=(ShortCanonicalTowerChart.direct vp head phase).adjacent
  exact (doubling_iff form up).mpr ⟨_,_,m.lower.trans m.upper.symm⟩

/-- A physical twenty-nine-step return with both endpoints specified,
before any comparison of the upper trajectories from B and 2B. -/
structure Bridge (B Y : ℕ) : Prop where
  smaller : Y<B
  positive : 0<Y
  profile : Y%144=127
  equation : 3^19*Y+7798220251=2^30*(B+6)
  lower : T^[29] Y=upper (2*B)
  upper_arm : T^[29] (upper Y)=2*B

theorem Bridge.doubled {B Y : ℕ} (b : Bridge B Y) : Coupled Y (2*B) :=
  .inr ⟨⟨29,0,b.lower⟩,⟨29,0,b.upper_arm⟩⟩

/-- A single adjacent meeting is necessary and sufficient for the
smaller child to carry both original components. -/
theorem Bridge.coupled_iff {B d u Y : ℕ} (b : Bridge B Y) (form : B=2^d*u) (up : 0<u) :
    Coupled B Y ↔ Meet (crest d u-1) (3*crest d u-1) := by
  rw [←doubling_iff form up]
  exact ⟨fun h=>h.trans b.doubled,fun h=>h.trans b.doubled.symm⟩

private abbrev b0 : ℕ := 8490970459
private abbrev bs : ℕ := 10460353203
private abbrev y0 : ℕ := 7844284927
private abbrev ys : ℕ := 9663676416

set_option maxRecDepth 9000 in
private theorem bridge_index (t : ℕ) : Bridge (b0+bs*t) (y0+ys*t) := by
  refine ⟨Nat.add_lt_add_of_lt_of_le (by decide +kernel) (Nat.mul_le_mul_right t (by decide +kernel)),
    Nat.add_pos_left (by decide : 0<y0) _,?_,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,show ys%144=0 by decide,Nat.zero_mul];rfl
  · dsimp only [b0,bs,y0,ys];ring
  · rw [line (by decide : 2^29∣ys),show T^[29] y0=18*b0-1 by decide +kernel,
      show shortcutSlope 29 y0*(ys/2^29)=18*bs by decide +kernel]
    unfold upper;rw [Nat.mul_assoc 18 bs t];dsimp only [b0];omega
  · unfold upper
    rw [positive_upper (by decide : 0<y0),line (by decide : 2^29∣9*ys),
      show T^[29] (9*y0-1)=2*b0 by decide +kernel,
      show shortcutSlope 29 (9*y0-1)*(9*ys/2^29)=2*bs by decide +kernel]
    ring

/-- The ternary address alone constructs the strict positive child and
its intermediate doubled pair; the dyadic phase only decides whether
the remaining adjacent comparison is already resolved. -/
theorem bridge_of_address {B : ℕ} (address : Address B) : ∃ Y, Bridge B Y := by
  have residue : B%bs=b0 := address
  have h:=Nat.mod_add_div B bs
  rw [residue] at h
  let t:=B/bs
  exact ⟨y0+ys*t,(congrArg (fun x=>Bridge x (y0+ys*t)) h).mp (bridge_index t)⟩

theorem of_exit {B Y : ℕ} (e : Exit B Y) : Bridge B Y := by
  obtain ⟨y,b⟩:=bridge_of_address e.address
  have eqn : Y=y := Nat.eq_of_mul_eq_mul_left (by decide : 0<3^19)
    (Nat.add_right_cancel (e.equation.trans b.equation.symm))
  exact eqn ▸ b

#print axioms doubling_iff
#print axioms bridge_of_address
#print axioms Bridge.coupled_iff
end CollatzConjecture.OriginalPairDoublingTransfer
