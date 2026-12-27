import Collatz.Community.Ledger.HeightOneInverseWordLengthBound
import Collatz.Community.Ledger.HeightOneInverseWordPhysicalGap

namespace CollatzConjecture.HeightOneInverseWordPhysicalWord
open HeightOneInverseWordAffine HeightOneInverseWordTail HeightOneInverseWordLengthBound

def orbitWord : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,x => orbitWord k (shortcutStep x) ++ [decide (x%2=1)]

@[simp] theorem word_length (k x:ℕ) : (orbitWord k x).length=k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [orbitWord,ih]

theorem word_split (n j x:ℕ) :
    orbitWord (n+j) x=orbitWord n ((shortcutStep^[j]) x)++orbitWord j x := by
  induction j generalizing x with
  | zero => simp [orbitWord]
  | succ j ih =>
    simp only [Nat.add_succ,orbitWord,Function.iterate_succ_apply]
    change orbitWord (n+j) (shortcutStep x) ++ _ = _
    rw [ih,List.append_assoc]

theorem reverse_append (p q:List Bool) (x:ℚ) :
    reverseHead (p++q) x=reverseHead q (reverseHead p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons b p ih => exact ih _

theorem reverse_true_step (x:ℕ) :
    reverseStep (decide (x%2=1)) ((shortcutStep x:ℚ)+1) = (x:ℚ)+1 := by
  by_cases he:Even x
  · obtain ⟨k,rfl⟩:=he
    have even: (k+k)%2=0 := by omega
    have eq:shortcutStep (k+k)=k := by unfold shortcutStep;rw [if_pos ⟨k,rfl⟩];omega
    rw [eq,even];simp [reverseStep];ring
  · have odd:x%2=1 := by by_contra! hn;exact he ⟨x/2,by omega⟩
    have nx:2*shortcutStep x=3*x+1 := by
      unfold shortcutStep;rw [if_neg he];omega
    have cast : 2*(shortcutStep x:ℚ)=3*(x:ℚ)+1 := by exact_mod_cast nx
    simp [reverseStep,odd];linarith

theorem reverse_orbit (k x:ℕ) :
    reverseHead (orbitWord k x) (((shortcutStep^[k]) x:ℚ)+1)=(x:ℚ)+1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [orbitWord,reverse_append,Function.iterate_succ_apply,ih]
    exact reverse_true_step _

theorem cut_orbit (p t : List Bool) (h x : ℕ) (cut : orbitWord h x=p++t) :
    p=orbitWord p.length ((shortcutStep^[t.length]) x) ∧
      (shortcutStep^[p.length]) ((shortcutStep^[t.length]) x)=(shortcutStep^[h]) x := by
  have length:=congrArg List.length cut
  simp only [word_length,List.length_append] at length
  rw [length,word_split] at cut
  constructor
  · have get:=congrArg (List.take p.length) cut
    simpa using get.symm
  · rw [length,Function.iterate_add_apply]

theorem split_even (j:ℕ) (x y : List Bool) (t:List Bool) (same:x.length=y.length)
    (eq:ticks x y=List.replicate j false++t) :
    ∃ l r, x=List.replicate j false++l ∧ y=List.replicate j false++r := by
  induction j generalizing x y with
  | zero => exact ⟨x,y,by simp⟩
  | succ j ih =>
    cases x with
    | nil => cases y <;> simp [ticks,List.replicate_succ] at eq
    | cons a x =>
      cases y with
      | nil => simp at same
      | cons b y =>
        simp only [List.length_cons,Nat.succ.injEq] at same
        simp only [ticks,List.replicate_succ,List.cons_append,List.cons.injEq] at eq
        have ab : a=false ∧ b=false := by cases a <;> cases b <;> simp_all
        obtain ⟨l,r,hl,hr⟩:=ih x y same eq.2
        exact ⟨l,r,by simp [ab.1,hl,List.replicate_succ],by simp [ab.2,hr,List.replicate_succ]⟩

theorem split_tick_stretch (a t : List Bool) (j:ℕ) (x y:List Bool) (same:x.length=y.length)
    (eq:ticks x y=a++List.replicate j false++t) :
    ∃ p q l r, p.length=q.length ∧ x=p++(List.replicate j false++l)
        ∧ y=q++(List.replicate j false++r) := by
  induction a generalizing x y with
  | nil =>
    obtain ⟨l,r,hl,hr⟩:=split_even j x y t same (by simpa using eq)
    exact ⟨[],[],l,r,rfl,hl,hr⟩
  | cons b a ih =>
    cases x with
    | nil => cases y <;> simp [ticks] at eq
    | cons c x =>
      cases y with
      | nil => simp at same
      | cons d y =>
        simp only [List.length_cons,Nat.succ.injEq] at same
        simp only [List.cons_append,ticks,List.cons.injEq] at eq
        obtain ⟨p,q,l,r,h,hl,hr⟩:=ih x y same eq.2
        exact ⟨c::p,d::q,l,r,by simp [h],by simp [hl],by simp [hr]⟩

#print axioms reverse_orbit
#print axioms split_tick_stretch
end CollatzConjecture.HeightOneInverseWordPhysicalWord
