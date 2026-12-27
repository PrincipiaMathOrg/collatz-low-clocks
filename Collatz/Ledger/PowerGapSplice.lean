import Collatz.Ledger.PowerGapTrack

/-!
# Uniform unbounded gaps among the mixed blocks

The last gaps of two initial words can be raised together by any amount
when the zero-centered prefix identity and the suffix identity hold separately.
-/

namespace CollatzConjecture.PowerGapWords
open PowerGapClocks
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65000

variable {A B m x a b i j h : ℕ} {p q w z s t : List ℕ} {K : Prop → Prop}

theorem splice (ha : 0 < A) (l : p.length+s.length=q.length+t.length)
    (e : p.sum=q.sum) (f : s.sum=t.sum)
    (r : A*3^s.length*num p 1=B*3^t.length*num q 1)
    (k : A*C s+B*2^t.sum=B*C t+A*2^s.sum)
    (hp : 0 < p.length) (v : Valid q) (u : Valid t) :
    Leg A B A B (p++s) (q++t) := by
  refine ⟨by rw [List.length_append]; omega,ha,
    ⟨by simpa only [List.length_append] using l,?_,?_⟩,?_⟩
  · intro d hd
    exact (List.mem_append.mp hd).elim (v d) (u d)
  · rw [num_append,num_append,List.sum_append,List.sum_append,pow_add,pow_add,e]
    linarith only [r,congrArg (2^q.sum * ·) k]
  rw [List.sum_append,List.sum_append,e,f]
  ring

theorem last_gap (w : List ℕ) (i j : ℕ) : num (w++[i]) 1 = num (w++[j]) 1 := by
  rw [num_append,num_append]
  simp [C]

/-- A pair of independently chosen offsets i,j and any common positive increase. -/
theorem variable_gap (ha : 0 < A) (l : p.length+s.length=q.length+t.length)
    (e : p.sum+i=q.sum+j) (f : s.sum=t.sum)
    (r : A*3^s.length*num (p++[1]) 1=B*3^t.length*num (q++[1]) 1)
    (k : A*C s+B*2^t.sum=B*C t+A*2^s.sum)
    (v : Valid q) (u : Valid t) (hh : 0 < h) :
    Leg A B A B (p++[i+h]++s) (q++[j+h]++t) := by
  apply splice ha _ _ f _ k _ _ u
  · simp only [List.length_append,List.length_cons,List.length_nil]; omega
  · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero]; omega
  · rw [last_gap p _ 1,last_gap q _ 1]; exact r
  · simp
  intro d hd
  rcases List.mem_append.mp hd with g|g
  · exact v d g
  simp only [List.mem_singleton] at g
  omega

theorem all_heights (hh : 0 < h) :
    Leg 7 9 7 9 [1,1,1,2,4,5,h,1,1,2,2,1,2,2] [1,3,3,1,1,2,1,2,h,2,5,1,2,1] := by
  simpa only [zero_add,List.cons_append,List.nil_append] using variable_gap (A:=7) (B:=9)
    (p:=[1,1,1,2,4,5]) (q:=[1,3,3,1,1,2,1,2]) (i:=0) (j:=0)
    (s:=[1,1,2,2,1,2,2]) (t:=[2,5,1,2,1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hh

theorem offset_heights (hh : 0 < h) :
    Leg 7 9 7 9 [1,1,2,4,2,2+h,1,1,2,2,1,2,2] [1,2,1,1,3,1,3,h,2,5,1,2,1] := by
  simpa only [zero_add,List.cons_append,List.nil_append] using variable_gap (A:=7) (B:=9)
    (p:=[1,1,2,4,2]) (q:=[1,2,1,1,3,1,3]) (i:=2) (j:=0)
    (s:=[1,1,2,2,1,2,2]) (t:=[2,5,1,2,1])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hh

def gain (q : List ℕ) := 7*3^(q.length-2)
def fee (q : List ℕ) := 2*3^(q.length-2)+C q
def Cheap (q : List ℕ) := 2 ≤ q.length ∧ 13*gain q < 12*2^q.sum ∧
  13*(gain q * 19 + fee q) < 12*19*2^q.sum
instance (q : List ℕ) : Decidable (Cheap q) := by unfold Cheap; infer_instance

theorem small (a : Bad K m) : 19 ≤ m := by
  have hp := a.1
  by_contra! g
  apply a.2.1
  interval_cases m
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨7,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨5,by decide⟩
  · exact ⟨8,by decide⟩
  · exact ⟨16,by decide⟩
  · exact ⟨3,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨6,by decide⟩
  · exact ⟨14,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨9,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨17,by decide⟩
  · exact ⟨4,by decide⟩
  · exact ⟨12,by decide⟩
  · exact ⟨20,by decide⟩

theorem cheap_exclude (a : Least K m) (k : Leg 7 9 7 b w (q++t))
    (l : Walk m w x) (g : Live 7 b x) (u : Cheap q) : False := by
  obtain ⟨h,f,r⟩ := u
  have hm := small a.1
  have hr : Ready 7 9 m q (gain q*m+fee q) := by
    refine ⟨7*m+2,by omega,?_⟩
    have e : 3^q.length=3^(q.length-2)*9 := by
      rw [← show (3:ℕ)^2=9 from rfl,← pow_add,Nat.sub_add_cancel h]
    rw [e]
    unfold gain fee
    ring
  refine k.exclude a (by decide) (by decide) l g hr (by decide)
    (by unfold gain fee; positivity) ?_
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hm
  rw [hj]
  linarith only [r,Nat.mul_le_mul_right j f.le]

#print axioms splice
#print axioms variable_gap
#print axioms all_heights
#print axioms offset_heights
#print axioms small
#print axioms cheap_exclude

end CollatzConjecture.PowerGapWords
