import Collatz.Community.Ledger.OriginalSparseSourceCenterMinimum
import Collatz.Community.Ledger.OriginalGapTwoMeetingDescent
import Collatz.Community.Ledger.OriginalPairReturnCriterion
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-!
# Testing a smaller affine parent by two actual ordinary-prefix matches

The two candidate arms follow arbitrary finite ordinary parity words. The
two original distance-two arms have independent clocks during their signed
prefixes. Equality at two distinct inputs recovers the affine slope and
constant equations. The signed-center minimum then applies.
-/
namespace CollatzConjecture.OriginalSparseSourceWordMinimum

open Function
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff odds_le)
open OriginalSparseSourceCenterMinimum (Ends Slopes Address)
open OriginalGapTwoMeetingDescent (physical)
open private determine from Collatz.Community.Ledger.OriginalPairReturnCriterion

private theorem halve {o p a : ℕ} (h : 3^o*p=2*a) :
    ∃ q, p=2*q ∧ 3^o*q=a := by
  have dv : 2∣3^o*p := ⟨a,h⟩
  obtain ⟨q,eq⟩ := ((by decide : Nat.Coprime 2 3).pow_right o).dvd_of_dvd_mul_left dv
  refine ⟨q,eq,?_⟩
  rw [eq] at h
  nlinarith only [h]

/-- The constant term of an ordinary word determines its signed orbit all
the way back from the negative fixed point, including the exact even count. -/
private theorem signed {d : ℕ} (odd : Odd d) (w : List Bool) {p : ℕ}
    (center : 3^(odds w)*p=d*(2^w.length+offset w)) : Ends d p (w.length-odds w) := by
  induction w generalizing p with
  | nil =>
    have eq : p=d := by simpa [odds,offset] using center
    subst p
    exact Ends.done
  | cons bit w ih =>
    have od := odds_le w
    cases bit with
    | false =>
      simp only [odds,offset,List.length_cons,pow_succ] at center
      have eq : 3^(odds w)*p=2*(d*(2^w.length+offset w)) := center.trans (by ring)
      obtain ⟨q,eq,tail⟩ := halve eq
      have par : p%2=0 := by omega
      have ne : p≠d := by have dp:=Nat.odd_iff.mp odd;omega
      simpa only [List.length_cons,odds,show (w.length+1)-odds w=(w.length-odds w)+1 by omega] using
        Ends.even ne par (show Ends d (p/2) (w.length-odds w) by simpa only [show p/2=q by omega] using ih tail)
    | true =>
      simp only [odds,offset,List.length_cons,pow_succ] at center
      have expanded : 3^(odds w)*(3*p)=3^(odds w)*d+2*(d*(2^w.length+offset w)) := by
        calc _ = 3^(odds w)*3*p := by ring
             _ = _ := center.trans (by ring)
      have le : d≤3*p := Nat.le_of_mul_le_mul_left (by rw [expanded];omega) (by positivity : 0<3^(odds w))
      have eq : 3^(odds w)*(3*p-d)=2*(d*(2^w.length+offset w)) := by rw [Nat.mul_sub,expanded];omega
      obtain ⟨q,pair,tail⟩ := halve eq
      have par : p%2=1 := by have dp:=Nat.odd_iff.mp odd;omega
      have next := ih tail
      have want : Ends d p (w.length-odds w) := by
        by_cases same : p=d
        · have qd : q=d := by omega
          rw [qd] at next
          exact same ▸ next
        · exact .odd same par (by simpa only [show (3*p-d)/2=q by omega] using next)
      simpa only [List.length_cons,odds,Nat.add_sub_add_right] using want

/-- A quarter of the distance-two coordinate `physical u + 3`. -/
abbrev mass (u : ℕ) := 165564077216+188286357654*u

private theorem stationary {u i : ℕ} (deep : 2^(i+3)∣physical u+3) :
    2^(i+3)*(shortcutStep^[i+3] (physical u)+1)=4*3^(1+i)*mass u ∧
    2^(i+3)*(shortcutStep^[i+3] (physical u+2)+1)=4*3^(3+i)*mass u := by
  obtain ⟨w,form⟩ := deep
  have pos : 0<w := by
    by_contra! z
    have zero : w=0 := by omega
    have bad : physical u+3=0 := by simpa only [zero,Nat.mul_zero] using form
    omega
  obtain ⟨lo,hi⟩ := OriginalGapTwoMeetingDescent.endpoints pos form
  change shortcutStep^[i+3] (physical u)=_ at lo
  change shortcutStep^[i+3] (physical u+2)=_ at hi
  have X : 2^(i+3)*w=4*mass u := by rw [←form];unfold physical mass;omega
  have gp : 0<3^(i+1)*w := by positivity
  rw [lo,hi,Nat.sub_add_cancel (by omega : 1≤3^(i+1)*w),
    Nat.sub_add_cancel (by omega : 1≤9*(3^(i+1)*w)),Nat.add_comm 1 i,Nat.add_comm 3 i]
  constructor
  · calc _ = 3^(i+1)*(2^(i+3)*w) := by ring
         _ = _ := by rw [X];ring
  · calc _ = (9*3^(i+1))*(2^(i+3)*w) := by ring
         _ = _ := by rw [X,show i+3=(i+1)+2 by omega,pow_add (3:ℕ) (i+1) 2];ring

private theorem law {d p beta A u x P G : ℕ} (w : List Bool)
    (source : d*x+p=beta*mass u) (route : Route w x A) (target : P*(A+1)=4*G*mass u) :
    P*3^(odds w)*p+(4*2^w.length*d*G)*mass u =
      P*d*(2^w.length+offset w)+(P*3^(odds w)*beta)*mass u := by
  have r := (route_iff ..).mp route
  calc _ = P*3^(odds w)*p+2^w.length*d*(4*G*mass u) := by ring
       _ = P*3^(odds w)*p+P*d*(2^w.length*A+2^w.length) := by rw [←target];ring
       _ = P*d*(2^w.length+offset w)+P*3^(odds w)*(d*x+p) := by rw [r];ring
       _ = _ := by rw [source];ring

private theorem recover {d p beta P G u v : ℕ} (positive : 0<P) (diff : u<v) (w : List Bool)
    (fits : ∀ q, q=u ∨ q=v → ∃ x A,
      d*x+p=beta*mass q ∧ Route w x A ∧ P*(A+1)=4*G*mass q) :
    3^(odds w)*p=d*(2^w.length+offset w) ∧ 4*2^w.length*d*G=P*3^(odds w)*beta := by
  obtain ⟨x,a,source,route,target⟩ := fits u (.inl rfl)
  obtain ⟨y,b,source',route',target'⟩ := fits v (.inr rfl)
  have growing : mass u < mass v := by dsimp only [mass];omega
  obtain ⟨center,slope⟩ := determine growing (law w source route target) (law w source' route' target')
  refine ⟨Nat.eq_of_mul_eq_mul_left positive ?_,slope⟩
  simpa only [Nat.mul_assoc] using center

/-- All matches here are literal ordinary prefix replays. A sample also
records enough divisibility for the two displayed gap clocks. -/
def Matches (s j p u i h : ℕ) (rev : Bool) (l k : List Bool) : Prop :=
  2^(max i h+3)∣physical u+3 ∧ ∃ c, 0<c ∧ 3^s*c+p=2^j*mass u ∧
    Route l c (shortcutStep^[i+3] (if rev then physical u+2 else physical u)) ∧
    Route k (9*c-1) (shortcutStep^[h+3] (if rev then physical u else physical u+2))

private theorem samples {s j p u v i h : ℕ} {rev : Bool} {l k : List Bool} (diff : u<v)
    (one : Matches s j p u i h rev l k) (two : Matches s j p v i h rev l k) :
    Ends (3^s) p (l.length-odds l) ∧ Ends (3^s) (9*p+3^s) (k.length-odds k) ∧
      Slopes s j (l.length-odds l) (k.length-odds k) l.length k.length i h rev := by
  have pick (q : ℕ) (atq : q=u ∨ q=v) := atq.elim (fun eq => eq ▸ one) (fun eq => eq ▸ two)
  have L := recover (d:=3^s) (p:=p) (beta:=2^j) (P:=2^(i+3))
    (G:=3^((if rev then 3 else 1)+i)) (by positivity) diff l (by
      intro q atq
      obtain ⟨deep,c,_,sc,lo,_⟩ := pick q atq
      have ends := stationary ((pow_dvd_pow 2 (Nat.add_le_add_right (Nat.le_max_left i h) 3)).trans deep)
      exact ⟨c,_,sc,lo,by cases rev <;> first | exact ends.1 | exact ends.2⟩)
  have R := recover (d:=3^s) (p:=9*p+3^s) (beta:=9*2^j) (P:=2^(h+3))
    (G:=3^((if rev then 1 else 3)+h)) (by positivity) diff k (by
      intro q atq
      obtain ⟨deep,c,cp,sc,_,hi⟩ := pick q atq
      have ends := stationary ((pow_dvd_pow 2 (Nat.add_le_add_right (Nat.le_max_right i h) 3)).trans deep)
      have pos : 1≤9*c := by omega
      have upper : 3^s*(9*c-1)+(9*p+3^s)=9*2^j*mass q := calc
        _ = 3^s*((9*c-1)+1)+9*p := by ring
        _ = 9*(3^s*c+p) := by rw [Nat.sub_add_cancel pos];ring
        _ = _ := by rw [sc];ring
      exact ⟨_,_,upper,hi,by cases rev <;> first | exact ends.1 | exact ends.2⟩)
  have odd : Odd ((3:ℕ)^s) := (by decide : Odd (3:ℕ)).pow
  refine ⟨signed odd l L.1,signed odd k R.1,Nat.sub_le ..,Nat.sub_le ..,?_,?_⟩
  · rw [Nat.sub_sub_self (odds_le l)]
    have e:=L.2.symm
    rw [pow_add] at e
    convert e using 1 <;> ring
  · rw [Nat.sub_sub_self (odds_le k)]
    have e:=R.2.symm
    rw [pow_add] at e
    convert e using 1 <;> ring

/-- Fixed ordinary words and two genuinely matched representatives force
the existing row source at every admitted address with no larger slope.
The input may have been refined by an arbitrary power of two. -/
theorem minimum_of_two_inputs {s j p r H u v i h : ℕ} {rev : Bool} {l k : List Bool}
    (legal : Address s j p r H) (size : 729*2^j≤1024*3^s) (diff : u<v)
    (one : Matches s j p u i h rev l k) (two : Matches s j p v i h rev l k) :
    s=6 ∧ j=10 ∧ p=953 ∧ rev=true ∧
      ∀ q c : ℕ, 3^s*c+p=2^j*mass q → c=OriginalPairSparseInheritance.Z q := by
  obtain ⟨first,second,sl⟩ := samples diff one two
  exact OriginalSparseSourceCenterMinimum.minimum legal first second sl size

/-- On the original source these very same two eleven-step words work
for every input, including the full range of heights above the entrance. -/
theorem source_matches : ∃ l k : List Bool, l.length=11 ∧ k.length=11 ∧
    ∀ u, Matches 6 10 953 u 0 0 true l k := by
  refine ⟨[true,true,true,true,true,false,true,false,true,true,true],
    [false,true,true,false,true,false,false,true,true,false,false],rfl,rfl,?_⟩
  intro u
  let w:=82782038608+94143178827*u
  have form : physical u+3=2^(0+3)*w := by dsimp only [physical,w];omega
  have ends := OriginalGapTwoMeetingDescent.endpoints (by dsimp only [w];omega : 0<w) form
  refine ⟨⟨w,form⟩,OriginalPairSparseInheritance.Z u,?_,?_,?_,?_⟩
  · rw [(OriginalPairSparseInheritance.coordinates u).2.2.2];omega
  · rw [(OriginalPairSparseInheritance.coordinates u).2.2.2];dsimp only [mass];omega
  · simp only [ite_true]
    apply (route_iff ..).mpr
    rw [ends.2,(OriginalPairSparseInheritance.coordinates u).2.2.2]
    norm_num [odds,offset,w];omega
  · simp only [ite_true]
    apply (route_iff ..).mpr
    rw [ends.1,(OriginalPairSparseInheritance.coordinates u).2.2.2]
    norm_num [odds,offset,w];omega

#print axioms minimum_of_two_inputs
#print axioms source_matches
end CollatzConjecture.OriginalSparseSourceWordMinimum
