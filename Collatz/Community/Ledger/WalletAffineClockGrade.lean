import Collatz.Community.Ledger.AffineMergeChecker
namespace CollatzConjecture.WalletAffineClockGrade
open AffineMergeChecker
local notation "T" => shortcutStep

def Sync (a b : ℕ) : Prop := ∃ n,T^[n] a=T^[n] b
theorem sync_trans {a b c : ℕ} (h : Sync a b) (g : Sync b c) : Sync a c :=by
  obtain ⟨i,hi⟩:=h
  obtain ⟨j,hj⟩:=g
  refine ⟨i+j,?_⟩
  calc T^[i+j] a=T^[i+j] b :=by rw [Nat.add_comm,Function.iterate_add_apply,Function.iterate_add_apply,hi]
       _ = T^[i+j] c :=by rw [Function.iterate_add_apply,Function.iterate_add_apply,hj]

def rel : Setoid ℕ where
  r:=Sync
  iseqv:=⟨fun _=>⟨0,rfl⟩,fun ⟨n,e⟩=>⟨n,e.symm⟩,sync_trans⟩

def tag (s x : ℕ) : Quotient rel := Quotient.mk rel (T^[s.factorization 2] x)
theorem same {s x y : ℕ} : tag s x=tag s y ↔ Sync x y :=by
  constructor
  · intro h
    obtain ⟨n,eq⟩:=Quotient.exact h
    exact ⟨n+s.factorization 2,by simpa only [Function.iterate_add_apply] using eq⟩
  · rintro ⟨n,eq⟩
    apply Quotient.sound
    refine ⟨n,?_⟩
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply,Nat.add_comm,
      Function.iterate_add_apply,Function.iterate_add_apply,eq]

def observe (f : Aff) (z : ℕ) :=tag f.s (f.eval z)
private theorem two (s : ℕ) (sp : 0<s) :
    (2*s).factorization 2=s.factorization 2+1 :=by
  rw [Nat.factorization_mul (by decide) sp.ne',Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,Nat.add_comm]
private theorem three (s : ℕ) (sp : 0<s) :
    (3*s).factorization 2=s.factorization 2 :=by
  rw [Nat.factorization_mul (by decide) sp.ne',Finsupp.add_apply]
  rw [show (3:ℕ).factorization 2=0 by decide +kernel];omega
theorem nine (s : ℕ) (sp : 0<s) : (9*s).factorization 2=s.factorization 2 :=by
  rw [show 9*s=3*(3*s) by ring,three _ (by omega),three _ sp]

private theorem synced_step (a b : ℕ) : Sync (T a) (T b) ↔ Sync a b :=by
  constructor
  · rintro ⟨n,eq⟩;exact ⟨n+1,by simpa only [Function.iterate_succ_apply] using eq⟩
  · rintro ⟨n,eq⟩;exact ⟨n,by simpa only [←Function.iterate_succ_apply,Function.iterate_succ_apply'] using congrArg T eq⟩

theorem shift (x y s t : ℕ) (sp : 0<s) (tp : 0<t) :
    tag (2*s) x=tag (2*t) y ↔ tag s x=tag t y :=by
  unfold tag
  rw [two _ sp,two _ tp,Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact ⟨fun h=>Quotient.sound ((synced_step _ _).mp (Quotient.exact h)),
    fun h=>Quotient.sound ((synced_step _ _).mpr (Quotient.exact h))⟩

theorem sub (f g : Aff) (z b : ℕ) (fp : 0<f.s) (gp : 0<g.s) :
    observe (f.sub b) z=observe (g.sub b) z ↔ observe f (b+2*z)=observe g (b+2*z) :=by
  unfold observe
  rw [Aff.eval_sub,Aff.eval_sub]
  exact shift _ _ _ _ fp gp

theorem step_grade (f : Aff) (fp : 0<f.s) (even : f.s%2=0) :
    0<f.step.s ∧ f.s.factorization 2=f.step.s.factorization 2+1 :=by
  have half : 0<f.s/2 :=by omega
  have eq : f.s.factorization 2=(f.s/2).factorization 2+1 :=by
    calc f.s.factorization 2 = (2*(f.s/2)).factorization 2 :=congrArg (fun s : ℕ=>s.factorization 2) (by omega)
         _ = _ :=two _ half
  unfold Aff.step
  split
  · exact ⟨half,eq⟩
  · have res : 3*f.s/2=3*(f.s/2) :=by omega
    simp only [res,three _ half];exact ⟨by omega,eq⟩

theorem step (f : Aff) (fp : 0<f.s) (even : f.s%2=0) (z : ℕ) :
    observe f.step z=observe f z :=by
  unfold observe tag
  rw [←Aff.eval_step f even,(step_grade f fp even).2,Function.iterate_succ_apply]

#print axioms sub
#print axioms step
end CollatzConjecture.WalletAffineClockGrade
