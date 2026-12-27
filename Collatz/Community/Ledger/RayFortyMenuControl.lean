import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
namespace CollatzConjecture.RayFortyMenuControl
open Function
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000
abbrev Node := ℕ × ℕ
def turn (s : Node) : Node :=
  if s.1%2=0 then (s.1/2,s.2) else ((3*s.1+1)/2,s.2+1)
def lift (s : Node) (n : ℕ) : Node := (s.1,s.2+n)
def Cyclic (s : Node) := s.1=1 ∨ s.1=2

private theorem two (x : Node) (cx : Cyclic x) (d : ℕ) : turn^[2*d] x=lift x d := by
  induction d with
  | zero => simp [lift]
  | succ d ih =>
    rw [Nat.mul_succ,show 2*d+2=2+2*d by omega,iterate_add_apply,ih]
    rcases x with ⟨a,k⟩
    rcases cx with h|h
    · change a=1 at h;subst a;simp [lift,turn,iterate_succ_apply];omega
    · change a=2 at h;subst a;simp [lift,turn,iterate_succ_apply];omega

/-- Once both projected endpoint families are on the 1/2 cycle, every two
steps add one to their respective slope exponents. -/
theorem persists (x y : Node) (onx : Cyclic x) (ony : Cyclic y) (ne : x≠y) (j : ℕ) :
    turn^[j] x≠turn^[j] y := by
  intro eq
  have twice:=congrArg (turn^[j]) eq
  change turn^[j] (turn^[j] x)=turn^[j] (turn^[j] y) at twice
  rw [←iterate_add_apply,←iterate_add_apply,show j+j=2*j by omega,two x onx j,two y ony j] at twice
  apply ne
  have fst := congrArg (fun z : Node => z.1) twice
  have snd := congrArg (fun z : Node => z.2) twice
  change x.1=y.1 at fst
  change x.2+j=y.2+j at snd
  exact Prod.ext fst (Nat.add_right_cancel snd)

theorem wall (x y : Node) (k : ℕ) (onx : Cyclic (turn^[k] x))
    (ony : Cyclic (turn^[k] y)) (ne : turn^[k] x≠turn^[k] y) (j : ℕ) : turn^[j] x≠turn^[j] y := by
  by_cases h : j≤k
  · intro eq
    apply ne
    have sub := congrArg (turn^[k-j]) eq
    change turn^[k-j] (turn^[j] x)=turn^[k-j] (turn^[j] y) at sub
    rwa [←iterate_add_apply,←iterate_add_apply,show k-j+j=k by omega] at sub
  · obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
    rw [hd,Nat.add_comm,iterate_add_apply turn d k,iterate_add_apply turn d k]
    exact persists _ _ onx ony ne d

def run : ℕ → Node → Node
  | 0,x => x
  | n+1,x => run n (turn x)
theorem run_eq (n : ℕ) (x : Node) : run n x=turn^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (turn x)

def lower : List Node := [(31,0),(289733338871,21),(6779,5),(14948873,12),(1210863100,16),(3765860900,17),(34574704274,19),(3910785041,17),(11734918195,18),(5366648,11),(1312588103,16),(1824646,10),(35914492046,19),(971371951453,22),(7532,5),(5488904,11),(4001670290,17),(444770635,15)]
def lowerEnd : List Node := [(2,143),(2,152),(2,142),(1,149),(1,146),(2,161),(2,159),(1,167),(1,162),(2,159),(2,159),(2,148),(2,162),(1,163),(2,142),(2,142),(2,154),(2,147)]
private theorem lower_0 : run 274 (31,0)=(2,143) := by decide +kernel
private theorem lower_1 : run 274 (289733338871,21)=(2,152) := by decide +kernel
private theorem lower_2 : run 274 (6779,5)=(2,142) := by decide +kernel
private theorem lower_3 : run 274 (14948873,12)=(1,149) := by decide +kernel
private theorem lower_4 : run 274 (1210863100,16)=(1,146) := by decide +kernel
private theorem lower_5 : run 274 (3765860900,17)=(2,161) := by decide +kernel
private theorem lower_6 : run 274 (34574704274,19)=(2,159) := by decide +kernel
private theorem lower_7 : run 274 (3910785041,17)=(1,167) := by decide +kernel
private theorem lower_8 : run 274 (11734918195,18)=(1,162) := by decide +kernel
private theorem lower_9 : run 274 (5366648,11)=(2,159) := by decide +kernel
private theorem lower_10 : run 274 (1312588103,16)=(2,159) := by decide +kernel
private theorem lower_11 : run 274 (1824646,10)=(2,148) := by decide +kernel
private theorem lower_12 : run 274 (35914492046,19)=(2,162) := by decide +kernel
private theorem lower_13 : run 274 (971371951453,22)=(1,163) := by decide +kernel
private theorem lower_14 : run 274 (7532,5)=(2,142) := by decide +kernel
private theorem lower_15 : run 274 (5488904,11)=(2,142) := by decide +kernel
private theorem lower_16 : run 274 (4001670290,17)=(2,154) := by decide +kernel
private theorem lower_17 : run 274 (444770635,15)=(2,147) := by decide +kernel
theorem lower_finish : lower.map (run 274)=lowerEnd := by
  simp only [lower,lowerEnd,List.map_cons,List.map_nil,lower_0,lower_1,lower_2,lower_3,lower_4,lower_5,lower_6,lower_7,lower_8,lower_9,lower_10,lower_11,lower_12,lower_13,lower_14,lower_15,lower_16,lower_17]
def upper : List Node := [(89,1),(278,2),(11255039576,18),(1717229,10),(2754453701810,23),(192419,8),(306777825593,21),(3808000094,17),(308047780934,21),(193277,8),(193279,8),(34427440772,19),(11476915760,18),(310285567873,21),(11492147159,18)]
def upperEnd : List Node := [(2,137),(2,138),(1,150),(1,155),(2,165),(2,139),(2,150),(1,151),(1,160),(2,153),(1,155),(1,161),(1,147),(2,170),(2,157)]
private theorem upper_0 : run 274 (89,1)=(2,137) := by decide +kernel
private theorem upper_1 : run 274 (278,2)=(2,138) := by decide +kernel
private theorem upper_2 : run 274 (11255039576,18)=(1,150) := by decide +kernel
private theorem upper_3 : run 274 (1717229,10)=(1,155) := by decide +kernel
private theorem upper_4 : run 274 (2754453701810,23)=(2,165) := by decide +kernel
private theorem upper_5 : run 274 (192419,8)=(2,139) := by decide +kernel
private theorem upper_6 : run 274 (306777825593,21)=(2,150) := by decide +kernel
private theorem upper_7 : run 274 (3808000094,17)=(1,151) := by decide +kernel
private theorem upper_8 : run 274 (308047780934,21)=(1,160) := by decide +kernel
private theorem upper_9 : run 274 (193277,8)=(2,153) := by decide +kernel
private theorem upper_10 : run 274 (193279,8)=(1,155) := by decide +kernel
private theorem upper_11 : run 274 (34427440772,19)=(1,161) := by decide +kernel
private theorem upper_12 : run 274 (11476915760,18)=(1,147) := by decide +kernel
private theorem upper_13 : run 274 (310285567873,21)=(2,170) := by decide +kernel
private theorem upper_14 : run 274 (11492147159,18)=(2,157) := by decide +kernel
theorem upper_finish : upper.map (run 274)=upperEnd := by
  simp only [upper,upperEnd,List.map_cons,List.map_nil,upper_0,upper_1,upper_2,upper_3,upper_4,upper_5,upper_6,upper_7,upper_8,upper_9,upper_10,upper_11,upper_12,upper_13,upper_14]
theorem all_clocks (x y : Node) (hx : x∈lower) (hy : y∈upper) (j : ℕ) :
    turn^[j] x≠turn^[j] y := by
  have lx : run 274 x∈lowerEnd := by rw [←lower_finish];exact List.mem_map_of_mem hx
  have ry : run 274 y∈upperEnd := by rw [←upper_finish];exact List.mem_map_of_mem hy
  have dis : ∀ a∈lowerEnd, ∀ b∈upperEnd, a≠b := by decide +kernel
  have cl : ∀ a∈lowerEnd, a.1=1 ∨ a.1=2 := by decide +kernel
  have cr : ∀ a∈upperEnd, a.1=1 ∨ a.1=2 := by decide +kernel
  apply wall x y 274
  · rw [←run_eq];exact cl _ lx
  · rw [←run_eq];exact cr _ ry
  · rw [←run_eq,←run_eq];exact dis _ lx _ ry

#print axioms all_clocks
end CollatzConjecture.RayFortyMenuControl
