import Mathlib.Data.Nat.ModEq
namespace CollatzConjecture.NineCoarseObstruction
abbrev Form := ℕ×ℕ
def base : Form := (415540,419904)
def up (f : Form) : Form := (9*f.1-1,9*f.2)
def down (f : Form) : Form := ((f.1+1)/9,f.2/9)
def step (f : Form) : Option Form :=
  if f.2%2=0 then
    if f.1%2=0 then some (f.1/2,f.2/2) else some ((3*f.1+1)/2,3*f.2/2)
  else none
def walk : ℕ→Form→Option Form
  | 0,f=>some f
  | n+1,f=>(walk n f).bind step
def trace (f : Form) := (List.range 22).filterMap (fun i=>walk i f)
def parents (f : Form) : List Form :=
  (2*f.1,2*f.2) :: (if f.1%3=2 ∧ f.2%3=0 then [((2*f.1-1)/3,2*f.2/3)] else [])
def ancestors : ℕ→Form→List Form
  | 0,f=>[f]
  | n+1,f=>f :: (parents f).flatMap (ancestors n)
def initial := (trace base).flatMap (ancestors 21)
def Fits (h : Form) : Prop := 0<h.1 ∧ h.1%9=1 ∧ 0<h.2 ∧ h.2%9=0 ∧ h.1<57*415540 ∧ h.2≤57*419904
instance (h : Form) : Decidable (Fits h) := by unfold Fits;infer_instance
def overlap (f : Form) : Bool := (trace f).any (fun z=>decide (z∈trace (up base)))
def allowed (h : Form) := if Fits h then [h] else []
def hits (x : Form) : List Form :=
  (if Fits x ∧ overlap (up x)=true then [x] else []) ++
  (if up (down x)=x ∧ Fits (down x) ∧ overlap (down x)=true then [down x] else [])
def Good (h : Form) := h==base
set_option maxRecDepth 60000
set_option maxHeartbeats 15000000

theorem predecessor {f g : Form} (go : step f=some g) : f∈parents g := by
  rcases f with ⟨a,b⟩
  unfold step at go
  dsimp at go
  split at go
  · rename_i hb
    split at go
    · rename_i ha
      cases go
      apply List.mem_cons.mpr;left;apply Prod.ext <;> dsimp <;> omega
    · rename_i ha
      cases go
      apply List.mem_cons.mpr;right
      have ok : (3*a+1)/2%3=2 ∧ 3*b/2%3=0 := by omega
      simp only [ok,true_and,ite_true,List.mem_singleton] 
      apply Prod.ext <;> dsimp <;> omega
  · contradiction

theorem inAnc {m : ℕ} {x y : Form} (go : walk m x=some y) (n : ℕ) (hn : m≤n) :
    x∈ancestors n y := by
  induction m generalizing y n with
  | zero=>simp only [walk,Option.some.injEq] at go;subst y;cases n <;> simp [ancestors]
  | succ m ih=>
    cases n with
    | zero=>omega
    | succ n=>
      cases hy : walk m x with
      | none=>simp [walk,hy] at go
      | some u=>
        have hs : step u=some y := by simpa [walk,hy] using go
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨u,predecessor hs,ih hy n (by omega)⟩))

theorem countBound {m s : ℕ} (dv : 2^m∣s) (small : ¬2^22∣s) : m<22 := by
  by_contra! h
  exact small ((Nat.pow_dvd_pow 2 h).trans dv)
def Meets (f g : Form) := ∃ i j z, 2^i∣f.2 ∧ 2^j∣g.2 ∧ walk i f=some z ∧ walk j g=some z
theorem inTrace {m : ℕ} {x y : Form} (go : walk m x=some y) (small : m<22) : y∈trace x :=
  List.mem_filterMap.mpr ⟨m,List.mem_range.mpr small,go⟩
theorem isInitial {h : Form} (s : ¬2^22∣h.2) (m : Meets h base) : h∈initial := by
  obtain ⟨i,j,z,d,e,l,r⟩:=m
  have hj:=countBound e (by decide : ¬2^22∣base.2)
  exact List.mem_flatMap.mpr ⟨z,inTrace r hj,inAnc l 21 (by have := countBound d s;omega)⟩
theorem isOverlap {h : Form} (s : ¬2^22∣h.2) (m : Meets h (up base)) : overlap h=true := by
  obtain ⟨i,j,z,d,e,l,r⟩:=m
  have hj:=countBound e (by decide : ¬2^22∣(up base).2)
  exact List.any_eq_true.mpr ⟨z,inTrace l (countBound d s),decide_eq_true (inTrace r hj)⟩

theorem census : (initial.flatMap hits).all Good=true := by decide +kernel

theorem unique {h : Form} (ok : Fits h)
    (contacts : (Meets h base ∧ Meets (up h) (up base)) ∨
                (Meets (up h) base ∧ Meets h (up base))) : h=base := by
  obtain ⟨pos,unit,stepPos,stepUnit,lt,le⟩:=ok
  have sm : ¬2^22∣h.2 := by omega
  have us : ¬2^22∣(up h).2 := by change ¬2^22∣9*h.2;omega
  have dh : down (up h)=h := by apply Prod.ext <;> dsimp [down,up] <;> omega
  have fits : Fits h := ⟨pos,unit,stepPos,stepUnit,lt,le⟩
  apply beq_iff_eq.mp (List.all_eq_true.mp census h ?_)
  apply List.mem_flatMap.mpr
  rcases contacts with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨h,isInitial sm l,List.mem_append_left _ ?_⟩
    simp [fits,isOverlap us r]
  · refine ⟨up h,isInitial us l,List.mem_append_right _ ?_⟩
    simp [dh,fits,isOverlap sm r]
#print axioms unique
end CollatzConjecture.NineCoarseObstruction
