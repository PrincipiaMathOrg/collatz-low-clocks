import Collatz.Community.Ledger.TowerReturnWords
namespace CollatzConjecture.TowerReturnWords
open Function

private theorem align (a d h r : ℕ) (odd : Odd d) (small : r < 2^h) :
    ∃ t < 2^h, ∃ v, a+d*t=r+2^h*v := by
  let M := 2^h
  have pos : 0<M := Nat.two_pow_pos h
  have cap : a ≤ M*a := Nat.le_mul_of_pos_left a pos
  let b := r+M*a-a
  have sum : a+b=r+M*a := by dsimp [b];omega
  obtain ⟨t,lt,eq⟩ := Nat.exists_mul_mod_eq_of_coprime b (odd.coprime_two_right.pow_right h) pos.ne'
  have phase : (a+d*t)%M=r := by
    calc
      _ = (a+b)%M := by rw [Nat.add_mod a (d*t),eq,← Nat.add_mod]
      _ = r := by rw [sum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact ⟨t,lt,(a+d*t)/M,by rw [← phase,Nat.mod_add_div]⟩

/-- Every finite order of the returns occurs on exactly specified-width
progressions, even after the source is restricted to any odd stride. -/
theorem place (w : List Bool) (a d : ℕ) (odd : Odd d) :
    ∃ e < 2^clocks w, ∀ k, ∃ z, Replay w (a+d*(e+2^clocks w*k)) z := by
  induction w generalizing a d with
  | nil =>
    obtain ⟨e,he,v,ev⟩ := align a d 4 10 odd (by decide)
    refine ⟨e,he,fun k => ⟨2+3*(v+d*k),?_⟩⟩
    have eq : a+d*(e+2^(clocks [])*k)=10+16*(v+d*k) := by
      change a+d*(e+16*k)=_
      calc
        _ = a+d*e+16*(d*k) := by ring
        _ = _ := by rw [ev];ring
    rw [eq];exact Replay.stop _
  | cons bit w ih =>
    cases bit with
    | false =>
      obtain ⟨e,he,v,ev⟩ := align a d 3 3 odd (by decide)
      obtain ⟨f,hf,good⟩ := ih (4+9*v) (9*d) ((by decide : Odd 9).mul odd)
      refine ⟨e+8*f,?_,fun k => ?_⟩
      · simp only [clocks,pow_add];norm_num at he ⊢;omega
      let u := v+d*(f+2^clocks w*k)
      obtain ⟨z,rz⟩ := good k
      have eq : a+d*(e+8*f+2^(clocks (false::w))*k)=3+8*u := by
        simp only [clocks,pow_add]
        calc
          _ = a+d*e+8*(d*(f+2^clocks w*k)) := by ring
          _ = _ := by rw [ev];dsimp [u];ring
      have next : 4+9*v+9*d*(f+2^clocks w*k)=4+9*u := by dsimp [u];ring
      rw [next] at rz
      exact ⟨z,eq ▸ Replay.short rz⟩
    | true =>
      obtain ⟨e,he,v,ev⟩ := align a d 5 25 odd (by decide)
      obtain ⟨f,hf,good⟩ := ih (22+27*v) (27*d) ((by decide : Odd 27).mul odd)
      refine ⟨e+32*f,?_,fun k => ?_⟩
      · simp only [clocks,pow_add];norm_num at he ⊢;omega
      let u := v+d*(f+2^clocks w*k)
      obtain ⟨z,rz⟩ := good k
      have eq : a+d*(e+32*f+2^(clocks (true::w))*k)=25+32*u := by
        simp only [clocks,pow_add]
        calc
          _ = a+d*e+32*(d*(f+2^clocks w*k)) := by ring
          _ = _ := by rw [ev];dsimp [u];ring
      have next : 22+27*v+27*d*(f+2^clocks w*k)=22+27*u := by dsimp [u];ring
      rw [next] at rz
      exact ⟨z,eq ▸ Replay.long rz⟩

theorem adjacent (w : List Bool) (a d : ℕ) (odd : Odd d) :
    ∃ e < 2^(10+clocks w), ∀ k, let c:=a+d*(e+2^(10+clocks w)*k)
      ∃ z, Segment (c-1) (3*c-1) (10+clocks w) z z := by
  obtain ⟨e,he,v,ev⟩ := align a d 10 841 odd (by decide)
  obtain ⟨f,hf,good⟩ := place w (202+243*v) (243*d) ((by decide : Odd 243).mul odd)
  refine ⟨e+1024*f,?_,fun k => ?_⟩
  · rw [pow_add];norm_num at he ⊢;omega
  let u := v+d*(f+2^clocks w*k)
  have eq : a+d*(e+1024*f+2^(10+clocks w)*k)=841+1024*u := by
    rw [pow_add]
    calc
      _ = a+d*e+1024*(d*(f+2^clocks w*k)) := by ring
      _ = _ := by rw [ev];dsimp [u];ring
  obtain ⟨z,rz⟩ := good k
  have next : 202+243*v+243*d*(f+2^clocks w*k)=202+243*u := by dsimp [u];ring
  rw [next] at rz
  dsimp only
  rw [eq]
  exact ⟨z,exact rz⟩

/-- At every grade and in every prescribed unit class modulo a power of three,
both towers have a first ordinary meeting with the designated clock. -/
theorem every_grade (g m r : ℕ) (w : List Bool) :
    ∃ e < 2^(10+clocks w), ∀ k, let u:=r+3^m*(e+2^(10+clocks w)*k)
      ∃ z, Segment (3^g*u-1) (3^(g+1)*u-1) (10+clocks w) z z := by
  obtain ⟨e,he,all⟩ := adjacent w (3^g*r) (3^g*3^m)
    ((show Odd (3^g) from (by decide : Odd 3).pow).mul (show Odd (3^m) from (by decide : Odd 3).pow))
  refine ⟨e,he,fun k => ?_⟩
  dsimp only at all ⊢
  have eq : 3^g*r+3^g*3^m*(e+2^(10+clocks w)*k)=3^g*(r+3^m*(e+2^(10+clocks w)*k)) := by ring
  have h:=all k
  rw [eq] at h
  obtain ⟨z,seg⟩ := h
  refine ⟨z,?_⟩
  rw [show 3^(g+1)*(r+3^m*(e+2^(10+clocks w)*k))=3*(3^g*(r+3^m*(e+2^(10+clocks w)*k))) by rw [pow_succ];ring]
  exact seg


private theorem same_word_aux {w x z} (left : Replay w x z) :
    ∀ {v y t}, Replay v y t → x=y → w=v := by
  induction left with
  | stop k =>
    intro v y t right eq
    cases right <;> first | rfl | omega
  | @short w k z prev ih =>
    intro v y t right eq
    cases right with
    | stop u => omega
    | @short w' t' z' prev' =>
      have same : k=t' := by omega
      subst t'
      exact congrArg (List.cons false) (ih prev' rfl)
    | long _ => omega
  | @long w k z prev ih =>
    intro v y t right eq
    cases right with
    | stop u => omega
    | short _ => omega
    | @long w' t' z' prev' =>
      have same : k=t' := by omega
      subst t'
      exact congrArg (List.cons true) (ih prev' rfl)

/-- Distinct schedules cannot select the same cofactor. -/
theorem unique_word {w v x z t} (left : Replay w x z) (right : Replay v x t) : w=v :=
  same_word_aux left right rfl

/-- Input addresses retain both their prescribed schedule and its starting crest. -/
def Named (w : List Bool) (c : ℕ) : Prop := ∃ t z, c=841+1024*t ∧ Replay w (202+243*t) z

theorem named_unique {s w c} (hs : Named s c) (hw : Named w c) : s=w := by
  obtain ⟨i,z,hi,ri⟩ := hs
  obtain ⟨j,t,hj,rj⟩ := hw
  have eq : i=j := by omega
  subst j
  exact unique_word ri rj

theorem named_progression (w : List Bool) (g a d : ℕ) (odd : Odd d) :
    ∃ e < 2^(10+clocks w), ∀ k, Named w (3^g*(a+d*(e+2^(10+clocks w)*k))) := by
  obtain ⟨e,he,v,ev⟩ := align (3^g*a) (3^g*d) 10 841
    ((show Odd (3^g) from (by decide : Odd 3).pow).mul odd) (by decide)
  obtain ⟨f,hf,good⟩ := place w (202+243*v) (243*(3^g*d))
    ((by decide : Odd 243).mul ((show Odd (3^g) from (by decide : Odd 3).pow).mul odd))
  refine ⟨e+1024*f,?_,fun k => ?_⟩
  · rw [pow_add];norm_num at he ⊢;omega
  let u:=v+3^g*d*(f+2^clocks w*k)
  have eq : 3^g*(a+d*(e+1024*f+2^(10+clocks w)*k))=841+1024*u := by
    rw [pow_add]
    calc
      _ = (3^g*a+3^g*d*e)+1024*(3^g*d*(f+2^clocks w*k)) := by ring
      _ = _ := by rw [ev];dsimp [u];ring
  obtain ⟨z,rz⟩ := good k
  have next : 202+243*v+243*(3^g*d)*(f+2^clocks w*k)=202+243*u := by dsimp [u];ring
  exact ⟨u,z,eq,next ▸ rz⟩

#print axioms named_unique
#print axioms named_progression

#print axioms every_grade
end CollatzConjecture.TowerReturnWords
