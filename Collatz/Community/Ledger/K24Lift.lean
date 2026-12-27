import Collatz.Community.Ledger.K24Delta

/-! Refinement of normalized shortcut keys, affine port matches and whole path
certificates. A descendant may acquire further matches. -/
namespace CollatzConjecture.K24Lift
open Function K24Delta
open NativeUpperPathAPI (Form value Match check side Wallet)
set_option maxHeartbeats 1500000
set_option Elab.async false

/-- The second component records the cumulative exponent of 3. -/
def fast (x t k : ℕ) : ℕ × ℕ := (shortcutStep^[t] x,k+odds t x)

theorem shift_count (h x a : ℕ) : odds h (x+2^h*a) = odds h x := by
  apply Nat.pow_right_injective (by decide : 1<3)
  dsimp only
  rw [←slope,←slope,slope_shift]

theorem add_count (h t x : ℕ) :
    odds (h+t) x = odds h x + odds t (shortcutStep^[h] x) := by
  apply Nat.pow_right_injective (by decide : 1<3)
  dsimp only
  rw [pow_add,←slope,←slope,←slope,slope_add]

theorem compose (x h t k : ℕ) :
    fast x (h+t) k = fast (fast x h k).1 t (fast x h k).2 := by
  simp only [fast,add_count,add_assoc]
  rw [add_comm h t, iterate_add_apply]

theorem fast_refine {x k a h v K : ℕ}
    (found : fast (x+3^k*a) h k=(v,K)) (u b : ℕ) :
    fast (x+3^k*(a+2^h*u)) (h+b) k = fast (v+3^K*u) b K := by
  rw [compose,show x+3^k*(a+2^h*u) = x+3^k*a+2^h*(3^k*u) by ring]
  simp only [fast,Prod.mk.injEq] at found
  have eq : fast (x+3^k*a+2^h*(3^k*u)) h k=(v+3^K*u,K) := by
    rw [fast,shift_count,shortcutIterate_add_pow,slope,found.1,found.2]
    congr 2
    rw [←found.2,pow_add]
    ring
  rw [eq]

theorem fast_at {x k a h v K t s : ℕ}
    (found : fast (x+3^k*a) h k=(v,K)) (hs : h≤ s) {u : ℕ} (addr : t=a+2^h*u) :
    fast (x+3^k*t) s k = fast (v+3^K*u) (s-h) K := by
  subst t
  simpa only [Nat.add_sub_of_le hs] using fast_refine found u (s-h)

theorem same_key {x k y l h a : ℕ}
    (same : fast (x+3^k*a) h k=fast (y+3^l*a) h l) (u b : ℕ) :
    fast (x+3^k*(a+2^h*u)) (h+b) k=fast (y+3^l*(a+2^h*u)) (h+b) l := by
  obtain ⟨v,K,e⟩ : ∃ v K, fast (y+3^l*a) h l=(v,K) := ⟨_,_,rfl⟩
  rw [fast_refine (same.trans e),fast_refine e]

def Aligned (h : ℕ) (f : Form) : Prop :=
  2^(f.e+h)*(f.s*2^h/2^(f.e+h))=f.s*2^h

theorem quotient {h : ℕ} {f : Form} (hf : Aligned h f) (b : ℕ) :
    f.s*2^(h+b)/2^(f.e+(h+b))=f.s*2^h/2^(f.e+h) := by
  rw [←add_assoc f.e,pow_add (2:ℕ) h,←mul_assoc,←hf,pow_add _ (f.e+h),
    mul_right_comm (2^(f.e+h)) _ (2^b),Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel_left _ (by positivity)]

theorem aligned {h : ℕ} {f : Form} (hf : Aligned h f) (b : ℕ) :
    Aligned (h+b) f := by
  unfold Aligned
  rw [quotient hf,←add_assoc f.e,pow_add (2:ℕ) (f.e+h),mul_right_comm,hf,pow_add,mul_assoc]

theorem port {h : ℕ} {f : Form} (hf : Aligned h f) (a u b : ℕ) :
    intercept (a+2^h*u) (h+b) f =
      shortcutStep^[b] (intercept a h f+coeff a h f*u) ∧
    coeff (a+2^h*u) (h+b) f =
      coeff a h f * shortcutSlope b (intercept a h f+coeff a h f*u) := by
  have val : value f (a+2^h*u)=value f a+2^(f.e+h)*((f.s*2^h/2^(f.e+h))*u) := by
    rw [←mul_assoc,hf,value,value,mul_add,←mul_assoc,add_assoc]
  have x : shortcutStep^[f.e+h] (value f (a+2^h*u)) = intercept a h f+coeff a h f*u := by
    rw [val,shortcutIterate_add_pow,intercept,coeff,mul_assoc]
  constructor
  · rw [intercept,←add_assoc,add_comm (f.e+h),iterate_add_apply,x]
  · rw [coeff,quotient hf,←add_assoc f.e,slope_add,x]
    have e : shortcutSlope (f.e+h) (value f (a+2^h*u)) = shortcutSlope (f.e+h) (value f a) :=
      by rw [val,slope_shift]
    rw [e,coeff];ring

theorem match_refine {a h : ℕ} {f g : Form} (p : Match a h f g) (u b : ℕ) :
    Match (a+2^h*u) (h+b) f g := by
  have hf : Aligned h f := p.1
  have hg : Aligned h g := p.2.1
  have x : intercept a h f = intercept a h g := p.2.2.1
  have s : coeff a h f = coeff a h g := p.2.2.2
  refine ⟨aligned hf b,aligned hg b,?_⟩
  change intercept _ _ _ = intercept _ _ _ ∧ coeff _ _ _ = coeff _ _ _
  rw [(port hf a u b).1,(port hg a u b).1,(port hf a u b).2,(port hg a u b).2,x,s]
  exact ⟨rfl,rfl⟩

/-- Even the directed crossing codes stay unchanged. No extra condition on
unvisited forms, array ordering or the address being reduced. -/
theorem check_refine {pool : Array Form} {a h : ℕ} {f g : Form} {p : List ℕ}
    (ok : check pool a h g f p=true) (u b : ℕ) :
    check pool (a+2^h*u) (h+b) g f p=true := by
  induction p generalizing f with
  | nil =>
    have m : Match a h f g := of_decide_eq_true ok
    exact decide_eq_true (match_refine m u b)
  | cons i w ih =>
    by_cases hi : i/2<pool.size
    · simp only [check,dite_eq_left hi,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
      exact ⟨match_refine ok.1 u b,ih ok.2⟩
    · simp [check,hi] at ok

def Connected (pool : Array Form) (a h : ℕ) (f g : Form) :=
  ∃ p, check pool a h g f p=true

theorem connected {pool : Array Form} {a h : ℕ} {f g : Form}
    (ok : Connected pool a h f g) (u b : ℕ) :
    Connected pool (a+2^h*u) (h+b) f g := by
  obtain ⟨p,hp⟩:=ok
  exact ⟨p,check_refine hp u b⟩

theorem critical {pool : Array Form} {r h d : ℕ} {f g : Form}
    (fail : ¬Connected pool r d f g) (h0 : h≤d) :
    ¬Connected pool (r%2^h) h f g := by
  intro p
  have ok := connected p (r/2^h) (d-h)
  rw [Nat.mod_add_div,Nat.add_sub_of_le h0] at ok
  exact fail ok

def At (pool : Array Form) (f g : Form) (s t : ℕ) :=
  Connected pool (2048+4096*t) (12+s) f g

theorem prefix_at {pool : Array Form} {f g : Form} {h a : ℕ}
    (ok : At pool f g h a) (u b : ℕ) : At pool f g (h+b) (a+2^h*u) := by
  unfold At
  rw [show 2048+4096*(a+2^h*u)=2048+4096*a+2^(12+h)*u by rw [pow_add];ring,←add_assoc 12 h b]
  exact connected ok u b

theorem restrict {pool : Array Form} {f g : Form} {t s h : ℕ}
    (fail : ¬At pool f g s t) (le : h≤ s) : ¬At pool f g h (t%2^h) := by
  intro ok
  have p:=prefix_at ok (t/2^h) (s-h)
  rw [Nat.mod_add_div,Nat.add_sub_of_le le] at p
  exact fail p

/-- Exact refinement rule on finite critical sets. -/
def CriticalSet (pool : Array Form) (f g : Form) (h : ℕ) (S : Set ℕ) :=
  ∀ t, t∈S ↔ t<2^h ∧ ¬At pool f g h t

theorem children {pool : Array Form} {f g : Form} {h b : ℕ} {S : Set ℕ}
    (base : CriticalSet pool f g h S) :
    CriticalSet pool f g (h+b)
      {t | (∃ a∈S, ∃ u<2^b, t=a+2^h*u) ∧ ¬At pool f g (h+b) t} := by
  intro t
  constructor
  · rintro ⟨⟨a,ha,u,hu,rfl⟩,fail⟩
    refine ⟨?_,fail⟩
    have lt:=(base a).mp ha
    have bnd:=Nat.mul_le_mul_left (2^h) hu
    rw [pow_add]
    rw [Nat.mul_succ] at bnd
    omega
  · rintro ⟨bound,fail⟩
    have pos : 0<2^h := by positivity
    refine ⟨⟨t%2^h,(base _).mpr ⟨Nat.mod_lt _ pos,restrict fail (by omega)⟩,
      t/2^h,?_,(Nat.mod_add_div _ _).symm⟩,fail⟩
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm,←pow_add]
    exact bound

/-- A depth-12 key determines the actual data used by Match. -/
theorem from_key {f : Form} {x k : ℕ} (hf : Aligned 12 f)
    (hx : intercept 2048 12 f=x) (hk : coeff 2048 12 f=3^k) (s t : ℕ) :
    let y := fast (x+3^k*t) s k
    intercept (2048+4096*t) (12+s) f=y.1 ∧
    coeff (2048+4096*t) (12+s) f=3^y.2 := by
  have a:=port hf 2048 t s
  rw [hx,hk,slope s] at a
  simp only [fast,pow_add]
  exact a

theorem keys_iff {f g : Form} {x k y l : ℕ} (hf : Aligned 12 f) (hg : Aligned 12 g)
    (hx : intercept 2048 12 f=x) (hk : coeff 2048 12 f=3^k)
    (hy : intercept 2048 12 g=y) (hl : coeff 2048 12 g=3^l) (s t : ℕ) :
    Match (2048+4096*t) (12+s) f g ↔ fast (x+3^k*t) s k=fast (y+3^l*t) s l := by
  have ⟨e,a⟩:=from_key hf hx hk s t
  have ⟨d,b⟩:=from_key hg hy hl s t
  constructor
  · intro p
    apply Prod.ext
    · exact (e.symm.trans p.2.2.1).trans d
    · exact Nat.pow_right_injective (by decide : 1<3) ((a.symm.trans p.2.2.2).trans b)
  · intro eq
    rw [eq] at e a
    exact ⟨aligned hf s,aligned hg s,e.trans d.symm,a.trans b.symm⟩

theorem paid_refine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {pool : Array Form} {a h : ℕ} {f g : Form} {p : List ℕ} (ok : check pool a h g f p=true)
    (u b w : ℕ) (bud : Wallet pool P (a+2^h*u+2^(h+b)*w)) :
    P (value f (a+2^h*u+2^(h+b)*w)) ↔ P (value g (a+2^h*u+2^(h+b)*w)) :=
  NativeUpperPathAPI.chain inv (check_refine ok u b) w bud

#print axioms fast_at
#print axioms same_key
#print axioms match_refine
#print axioms check_refine
#print axioms children
#print axioms keys_iff
#print axioms paid_refine
end CollatzConjecture.K24Lift
