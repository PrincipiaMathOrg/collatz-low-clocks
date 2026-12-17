import Collatz.Community.Ledger.AffineMergeChecker
namespace CollatzConjecture.WalletSignedClockAlignment
local notation "T" => shortcutStep
open Function
set_option maxHeartbeats 1200000
def evens (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => evens n j + if Even (T^[j] n) then 1 else 0
def Reach (n x : ℕ) := ∃ j : ℕ,T^[j] n=x
private theorem even_eq {x : ℕ} (h : Even x) : x=2*T x :=by
  obtain ⟨a,ea⟩:=(show ∃ a,x=a+a from h)
  simp only [shortcutStep,if_pos h];omega
private theorem odd_eq {x : ℕ} (h : ¬Even x) : 3*x+1=2*T x :=by
  rw [Nat.even_iff] at h
  simp only [shortcutStep,if_neg (by rwa [Nat.even_iff] : ¬Even x)];omega

theorem lower (n j : ℕ) : n≤2^(evens n j)*T^[j] n :=by
  induction j with
  | zero => simp [evens]
  | succ j ih =>
    rw [evens,iterate_succ_apply']
    by_cases par : Even (T^[j] n)
    · rw [if_pos par,pow_succ]
      convert ih using 1 <;> rw [Nat.mul_assoc,←even_eq par]
    · rw [if_neg par,Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_left _ (by have:=odd_eq par;omega))

theorem gap_clock {n X L : ℕ} (small : n<X) (hit : T^[L] n=X) :
    ∃ z x k : ℕ,3*x+1=2^(z+1)*X ∧ T^[k] n=x ∧ k+1+z=L :=by
  subst X
  induction L with
  | zero => simp at small
  | succ j ih =>
    rw [iterate_succ_apply'] at small ⊢
    by_cases par : Even (T^[j] n)
    · have eq:=even_eq par
      obtain ⟨z,x,k,link,run,length⟩:=ih (by omega)
      exact ⟨z+1,x,k,by rw [link,pow_succ (2:ℕ) (z+1),Nat.mul_assoc,←eq],run,by omega⟩
    · exact ⟨0,_,j,by simpa using odd_eq par,rfl,by omega⟩

/-- The offset is scaled by the fixed denominator 2^E. The first index counts
the forward even steps already undone. -/
inductive State (E : ℕ) : ℕ → ℕ → ℤ → Prop
  | root : State E 0 E (2^E)
  | even {u s h} (a : State E u (s+1) h) (room : u<E) :
    State E (u+1) s (h-2^s)
  | odd {u s h z h'} (a : State E u s h) (eq : 3*h'=2^(z+1)*h+2^E) :
    State E u (s+z) h'

def bound (u : ℕ) : ℤ := 2^(u+1)-1
private theorem bound_pos (u : ℕ) : (2:ℤ)^u≤bound u :=by
  unfold bound;rw [pow_succ];have:=pow_pos (by decide : (0:ℤ)<2) u;omega
theorem enclosure {E u s : ℕ} {h : ℤ} (w : State E u s h) :
    E ≤ s+u ∧ -(2^s*bound u)≤h ∧ h≤2^s*bound u :=by
  induction w with
  | root => simp [bound]
  | @even u s h a room ih =>
    obtain ⟨idx,lo,hi⟩:=ih
    have new : bound (u+1)=2*bound u+1 :=by unfold bound;rw [pow_succ (2:ℤ) (u+1)];ring
    rw [pow_succ] at lo hi
    rw [new]
    exact ⟨by omega,by linarith,by have:=pow_pos (by decide : (0:ℤ)<2) s;linarith⟩
  | @odd u s h z h' a eq ih =>
    obtain ⟨idx,lo,hi⟩:=ih
    have ps : (2:ℤ)^E≤2^(s+u) := pow_le_pow_right₀ (by decide) idx
    have pos : (0:ℤ)≤2^s :=by positivity
    have zu : (1:ℤ)≤2^z :=one_le_pow₀ (by decide)
    have zz : (2:ℤ)^s≤2^(s+z) :=pow_le_pow_right₀ (by decide) (by omega)
    have bu : 0≤bound u :=(by positivity : (0:ℤ)≤2^u).trans (bound_pos u)
    have bz : (2:ℤ)^E≤2^(s+z)*bound u :=
      ps.trans (by rw [pow_add];exact mul_le_mul zz (bound_pos u) (by positivity) (by positivity))
    have monoHi:=mul_le_mul_of_nonneg_left hi (by positivity : 0≤(2:ℤ)^z)
    have monoLo:=mul_le_mul_of_nonneg_left lo (by positivity : 0≤(2:ℤ)^z)
    rw [pow_succ (2:ℤ) z] at eq
    rw [pow_add] at bz ⊢
    have pe : (0:ℤ)≤2^E :=by positivity
    exact ⟨by omega,by linarith,by linarith⟩

private theorem expensive {E u s Y q n X : ℕ} {H : ℤ} (st : State E u s H)
    (budget : evens Y q+u≤E) (clear : (2:ℤ)^E*((n:ℤ)+bound E)<Y)
    (eq : (2:ℤ)^E*X=2^s*((T^[q] Y:ℕ)+1:ℤ)-H) : n<X :=by
  let b:=evens Y q
  let U:=T^[q] Y
  obtain ⟨idx,_,hi⟩:=enclosure st
  have be : b≤E :=by dsimp [b];omega
  have bs : b ≤ s :=by dsimp [b];omega
  have ub : bound u≤bound E :=by
    unfold bound
    exact sub_le_sub_right (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by omega)) _
  have lower' : (Y:ℤ)≤2^b*(U:ℤ) := by exact_mod_cast lower Y q
  have e1 : (2:ℤ)^b≤2^E :=pow_le_pow_right₀ (by decide) be
  have e2 : (2:ℤ)^b≤2^s :=pow_le_pow_right₀ (by decide) bs
  have bp : (0:ℤ)≤bound E :=(by positivity : (0:ℤ)≤2^E).trans (bound_pos E)
  have beu : bound E≤(U:ℤ) :=by
    by_contra! h
    have m:=mul_le_mul e1 h.le (by positivity : (0:ℤ)≤U) (by positivity : (0:ℤ)≤2^E)
    have pos:=mul_nonneg (by positivity : (0:ℤ)≤2^E) (by positivity : (0:ℤ)≤n)
    linarith
  have hi': H≤2^s*bound E := hi.trans (mul_le_mul_of_nonneg_left ub (by positivity))
  have t : (2:ℤ)^E*n<2^E*X :=by
    calc
      _ < Y-2^E*bound E :=by linarith
      _ ≤ 2^b*((U:ℤ)-bound E) :=by
        have a:=mul_le_mul_of_nonneg_right e1 bp
        linarith
      _ ≤ 2^s*((U:ℤ)-bound E) :=mul_le_mul_of_nonneg_right e2 (by omega)
      _ ≤ _ :=by
        change (2:ℤ)^E*X=2^s*((U:ℤ)+1)-H at eq
        have p : (0:ℤ)≤2^s :=by positivity
        linarith
  by_contra! no
  have no' : (X:ℤ)≤n :=by exact_mod_cast no
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left no' (by positivity))) t

private theorem rewind {E Y n : ℕ} (clear : (2:ℤ)^E*((n:ℤ)+bound E)<Y)
    (j : ℕ) {u s X : ℕ} {H : ℤ} (st : State E u s H) (budget : evens Y j+u≤E)
    {L : ℕ} (run : T^[L] n=X) (eq : (2:ℤ)^E*X=2^s*(((T^[j] Y):ℤ)+1)-H) :
    ∃ s' z k : ℕ,∃ H' : ℤ, State E (u+evens Y j) s' H' ∧ T^[k] n=z ∧ k+j+s'=L+s ∧
      (2:ℤ)^E*z=2^s'*((Y:ℤ)+1)-H' :=by
  induction j generalizing u s H X L with
  | zero => exact ⟨s,X,L,H,by simpa [evens] using st,run,by omega,eq⟩
  | succ j ih =>
    let V:=T^[j] Y
    let U:=T V
    have small :=expensive st budget clear eq
    rw [evens] at budget
    rw [iterate_succ_apply'] at eq
    change (2:ℤ)^E*X=2^s*((U:ℤ)+1)-H at eq
    by_cases par : Even V
    · rw [if_pos par] at budget
      have room : u<E :=by omega
      have idx:=(enclosure st).1
      obtain ⟨l,rfl⟩ : ∃ l,s=l+1 :=⟨s-1,by omega⟩
      have e : (V:ℤ)=2*(U:ℤ) :=by exact_mod_cast even_eq par
      have chart : (2:ℤ)^E*X=2^l*((V:ℤ)+1)-(H-2^l) :=by rw [eq,e,pow_succ];ring
      obtain ⟨s',x',k,H',st',run',len',frame'⟩:=ih (State.even st room) (by omega) run chart
      refine ⟨s',x',k,H',?_,run',by omega,frame'⟩
      rw [evens,if_pos par,show u+(evens Y j+1)=u+1+evens Y j by omega];exact st' 
    · rw [if_neg par,Nat.add_zero] at budget
      obtain ⟨z,x,lk,rel,path,length⟩:=gap_clock small run
      let h':=(2:ℤ)^(s+z)*((V:ℤ)+1)-2^E*x
      have ex : (3:ℤ)*x=2^(z+1)*(X:ℤ)-1 :=by
        have t : (3:ℤ)*x+1=2^(z+1)*(X:ℤ) :=by exact_mod_cast rel
        omega
      have ev : (3:ℤ)*((V:ℤ)+1)=2*((U:ℤ)+1) :=by
        have t : (3:ℤ)*V+1=2*(U:ℤ) :=by exact_mod_cast odd_eq par
        omega
      have hc : (3:ℤ)*h'=2^(z+1)*H+2^E :=by
        calc
          _ = (2^s*2^z)*(3*((V:ℤ)+1))-2^E*(3*x) :=by dsimp [h'];rw [pow_add];ring
          _ = _ :=by rw [ev,ex,show H=2^s*((U:ℤ)+1)-2^E*X by linarith,pow_succ];ring
      have frame : (2:ℤ)^E*x=2^(s+z)*((V:ℤ)+1)-h' :=by dsimp [h'];ring
      obtain ⟨s',x',k,H',st',run',len',frame'⟩:=ih (State.odd st hc) budget path frame
      refine ⟨s',x',k,H',?_,run',by omega,frame'⟩
      rw [evens,if_neg par,Nat.add_zero];exact st'

/-- Every affordable contact anywhere along a forward prefix with at most E even steps
can be aligned to a member of one signed-state book, with no bound on either clock. -/
theorem align {E Y n j L : ℕ} (budget : evens Y j≤E)
    (clear : (2:ℤ)^E*((n:ℤ)+bound E)<Y) (run : T^[L] n=T^[j] Y) :
    ∃ s z k : ℕ,∃ H : ℤ, State E (evens Y j) s H ∧ T^[k] n=z ∧
      k+j+s=L+E ∧ (2:ℤ)^E*z=2^s*((Y:ℤ)+1)-H :=by
  have id : (2:ℤ)^E*(T^[j] Y:ℕ)=2^E*(((T^[j] Y):ℤ)+1)-2^E :=by ring
  simpa only [Nat.zero_add] using rewind clear j (State.root (E:=E)) (by omega) run id
#print axioms align
#print axioms enclosure
#print axioms gap_clock
end CollatzConjecture.WalletSignedClockAlignment
