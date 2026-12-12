import Collatz.Community.Ledger.RayFortyBinaryMeet
namespace CollatzConjecture.RayFortyBinaryCensus
open RayFortyBinaryMeet (State step hit test initial)
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000

def tally (k : ℕ) : ℕ → State → ℕ
  | 0,s => if hit k s then 1 else 0
  | h+1,s => if hit k s then 2^(h+1) else tally k h (step s 0)+tally k h (step s 1)

def residues (k : ℕ) : ℕ → State → List ℕ
  | 0,s => if hit k s then [0] else []
  | h+1,s => if hit k s then List.range (2^(h+1)) else
      (residues k h (step s 0)).map (fun r=>2*r) ++ (residues k h (step s 1)).map (fun r=>2*r+1)

theorem size (k h : ℕ) (s : State) : (residues k h s).length=tally k h s := by
  induction h generalizing s with
  | zero => unfold residues tally;split <;> rfl
  | succ h ih =>
    unfold residues tally
    split
    · exact List.length_range
    · rw [List.length_append,List.length_map,List.length_map,ih,ih]

theorem membership (k h r : ℕ) (s : State) :
    r∈residues k h s ↔ r<2^h ∧ test k h s r=true := by
  induction h generalizing r s with
  | zero =>
    by_cases ok : hit k s=true
    · simp [residues,test,ok]
    · simp [residues,test,ok]
  | succ h ih =>
    by_cases ok : hit k s=true
    · simp [residues,test,ok]
    · rw [residues,if_neg ok,List.mem_append,List.mem_map,List.mem_map]
      simp only [test,Bool.or_eq_true_iff,ok,Bool.false_eq_true,false_or]
      constructor
      · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
        · obtain ⟨small,good⟩:=(ih u _).mp hu
          rw [show 2*u%2=0 by omega,show 2*u/2=u by omega]
          exact ⟨by rw [pow_succ];omega,good⟩
        · obtain ⟨small,good⟩:=(ih u _).mp hu
          rw [show (2*u+1)%2=1 by omega,show (2*u+1)/2=u by omega]
          exact ⟨by rw [pow_succ];omega,good⟩
      · rintro ⟨small,good⟩
        have half : r/2<2^h := by rw [pow_succ] at small;omega
        rcases (show r%2=0 ∨ r%2=1 by omega) with z|z
        · left;refine ⟨r/2,(ih _ _).mpr ⟨half,?_⟩,by omega⟩;simpa only [z] using good
        · right;refine ⟨r/2,(ih _ _).mpr ⟨half,?_⟩,by omega⟩;simpa only [z] using good

theorem unique (k h : ℕ) (s : State) : (residues k h s).Nodup := by
  induction h generalizing s with
  | zero => unfold residues;split <;> simp
  | succ h ih =>
    rw [residues]
    split
    · exact List.nodup_range
    · apply List.Nodup.append
      · exact (ih _).map (by intro a b eq;change 2*a=2*b at eq;omega : Function.Injective (fun r : ℕ=>2*r))
      · exact (ih _).map (by intro a b eq;change 2*a+1=2*b+1 at eq;omega : Function.Injective (fun r : ℕ=>2*r+1))
      · intro x left right
        obtain ⟨a,_,ha⟩:=List.mem_map.mp left
        obtain ⟨b,_,hb⟩:=List.mem_map.mp right
        omega

def count (k h : ℕ) := tally k h initial
#print axioms membership
#print axioms unique
#print axioms size
end CollatzConjecture.RayFortyBinaryCensus
