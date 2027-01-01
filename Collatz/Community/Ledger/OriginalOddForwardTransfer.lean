import Collatz.Community.Ledger.OriginalAffineMeetingRatio
import Collatz.Community.Ledger.OriginalFourthUpperPartner

/-! # Strict halving of odd indices in the directed four-level comparison

Both ordinary comparisons transfer from u=2v+1 to the smaller index v.
The two component contacts are imposed separately, so this rule applies
also when the offset-four merger never occurs. A named class contains
an explicit pair of unmerged, three-free indices.
-/
namespace CollatzConjecture.OriginalOddForwardTransfer

open Function
open OriginalSinglePairReduction (Invariant)
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 10000

abbrev low (u : ℕ) := 4*u-1
abbrev high (u : ℕ) := 64*u-1
def At (P : ℕ→Prop) (u : ℕ) := P (low u) → P (high u)
def Unmerged (u : ℕ) := ∀ t : ℕ, T^[t+2] (low u)≠T^[t+6] (high u)

structure Link (u v i j : ℕ) : Prop where
  lower : T^[i+1] (low u)=T^[i] (low v)
  upper : T^[j+1] (high u)=T^[j] (high v)

theorem Link.forward {u v i j : ℕ} (h : Link u v i j) {P : ℕ→Prop} (inv : Invariant P) :
    At P u ↔ At P v :=
  imp_congr (of_meet inv ⟨_,_,h.lower⟩) (of_meet inv ⟨_,_,h.upper⟩)

private theorem carry {u v i : ℕ} (hit : T^[i+1] u=T^[i] v) {n : ℕ} (ge : i ≤ n) :
    T^[n+1] u=T^[n] v := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le ge
  rw [show i+s+1=s+(i+1) by omega,iterate_add_apply,hit,←iterate_add_apply,Nat.add_comm]

theorem Link.unmerged {u v i j : ℕ} (h : Link u v i j) : Unmerged u ↔ Unmerged v := by
  constructor
  · intro separate t touch
    let a:=i+j
    have lifted:=congrArg (T^[a]) touch
    rw [←iterate_add_apply,←iterate_add_apply] at lifted
    let k:=a+t+1
    apply separate k
    rw [show k+2=(a+(t+2))+1 by dsimp only [k];omega,
        show k+6=(a+(t+6))+1 by dsimp only [k];omega,
        carry h.lower (by dsimp only [a];omega),carry h.upper (by dsimp only [a];omega)]
    exact lifted
  · intro separate t touch
    let a:=i+j
    have lifted:=congrArg (T^[a+1]) touch
    rw [←iterate_add_apply,←iterate_add_apply,
      show a+1+(t+2)=(a+(t+2))+1 by omega,show a+1+(t+6)=(a+(t+6))+1 by omega,
      carry h.lower (by dsimp only [a];omega),carry h.upper (by dsimp only [a];omega)] at lifted
    exact separate (a+t) (by simpa only [Nat.add_assoc] using lifted)

private theorem start (v : ℕ) :
    T (low (2*v+1))=12*v+5 ∧ T (high (2*v+1))=192*v+95 := by
  have lo : low (2*v+1)=8*v+3 := by unfold low;omega
  have hi : high (2*v+1)=128*v+63 := by unfold high;omega
  rw [lo,hi]
  have l : ¬Even (8*v+3) := by rw [Nat.even_iff];omega
  have h : ¬Even (128*v+63) := by rw [Nat.even_iff];omega
  simp only [shortcutStep,ite_eq_right l,ite_eq_right h];omega

/-- Every prescribed arithmetic class for the smaller index has a full
subprogression on which the odd parent reduces by exactly (u-1)/2. -/
theorem dense (a M : ℕ) (ap : 0 < a) (mp : 0 < M) :
    ∃ d c i j : ℕ, ∀ t : ℕ, let v:=a+M*(c+2^d*t)
      Link (2*v+1) v i j := by
  have lo : OriginalParallelRayMeeting.Sync (12*a+5) (12*M) (4*a-1) (4*M) := by
    apply (OriginalAffineMeetingRatio.criterion (by positivity) (by positivity)).mpr
    exact Or.inl ⟨1,by ring⟩
  have hi : OriginalParallelRayMeeting.Sync (192*a+95) (192*M) (64*a-1) (64*M) := by
    apply (OriginalAffineMeetingRatio.criterion (by positivity) (by positivity)).mpr
    exact Or.inl ⟨1,by ring⟩
  obtain ⟨i,b,one⟩:=lo
  obtain ⟨j,z,two⟩:=(OriginalAffineMeetingRatio.inside (a:=192*a+95) (b:=64*a-1)
    (by positivity : 0 < 192*M) (by positivity : 0 < 64*M) b i).mpr hi
  refine ⟨i+j,b+2^i*z,i,j,?_⟩
  intro t
  let n:=z+2^j*t
  let v:=a+M*(b+2^i*n)
  have entry : b+2^i*z+2^(i+j)*t=b+2^i*n := by dsimp only [n];rw [pow_add];ring
  rw [entry]
  have lowV : low v=(4*a-1)+(4*M)*(b+2^i*n) := by
    dsimp only [low,v];rw [Nat.mul_add,←Nat.mul_assoc];omega
  have highV : high v=(64*a-1)+(64*M)*b+(64*M*2^i)*n := by
    dsimp only [high,v];rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc];omega
  constructor
  · change T^[i+1] (low (2*v+1))=T^[i] (low v)
    rw [iterate_succ_apply,(start v).1,lowV,
      show 12*v+5=12*a+5+(12*M)*(b+2^i*n) by dsimp only [v];ring]
    exact one n
  · change T^[j+1] (high (2*v+1))=T^[j] (high v)
    rw [iterate_succ_apply,(start v).2,highV,
      show 192*v+95=192*a+95+(192*M)*b+(192*M*2^i)*n by dsimp only [v];ring]
    exact two t

/-- Two literal states on the entire u=6307 mod 16384 ray. -/
theorem explicit (t : ℕ) : Link (6307+16384*t) (3153+8192*t) 9 19 := by
  have l:=lift_at (n:=10) (a:=25227) (step:=65536) (u:=64) (base:=5987) (slope:=15552)
    (by decide) (by decide +kernel) (by decide +kernel) t
  have c:=lift_at (n:=9) (a:=12611) (step:=32768) (u:=64) (base:=5987) (slope:=15552)
    (by decide) (by decide +kernel) (by decide +kernel) t
  have h:=lift_at (n:=20) (a:=403647) (step:=1048576) (u:=1) (base:=7577) (slope:=19683)
    (by decide) (by decide +kernel) (by decide +kernel) t
  have z:=lift_at (n:=19) (a:=201791) (step:=524288) (u:=1) (base:=7577) (slope:=19683)
    (by decide) (by decide +kernel) (by decide +kernel) t
  constructor
  · rw [show low (6307+16384*t)=25227+65536*t by unfold low;omega,
        show low (3153+8192*t)=12611+32768*t by unfold low;omega]
    exact l.trans c.symm
  · rw [show high (6307+16384*t)=403647+1048576*t by unfold high;omega,
        show high (3153+8192*t)=201791+524288*t by unfold high;omega]
    exact h.trans z.symm

private theorem cycle (i : ℕ) : T^[i] 1≠T^[i] 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [iterate_succ_apply,iterate_succ_apply,show T 1=2 by decide,show T 2=1 by decide]
    exact Ne.symm ih

private theorem apart {u k : ℕ} (left : T^[k+2] (low u)=1) (right : T^[k+6] (high u)=2) :
    Unmerged u := by
  intro t h
  have row:=congrArg (T^[k]) h
  rw [←iterate_add_apply,←iterate_add_apply,show k+(t+2)=t+(k+2) by omega,
    show k+(t+6)=t+(k+6) by omega,iterate_add_apply T t (k+2),iterate_add_apply T t (k+6),left,right] at row
  exact cycle t row

/-- Both endpoints are three-free and remain unmerged at every offset-four clock. -/
theorem witness : (¬3∣71843) ∧ (¬3∣35921) ∧ Unmerged 71843 ∧ Unmerged 35921 ∧ Link 71843 35921 9 19 := by
  have joined : Link 71843 35921 9 19 := explicit 4
  have outer:=apart (u:=71843) (k:=139) (by decide +kernel) (by decide +kernel)
  exact ⟨by decide,by decide,outer,joined.unmerged.mp outer,joined⟩

#print axioms dense
#print axioms explicit
#print axioms witness
end CollatzConjecture.OriginalOddForwardTransfer
