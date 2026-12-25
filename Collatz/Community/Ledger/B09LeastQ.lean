import Collatz.Community.Ledger.B09QuarterStep

namespace CollatzConjecture.B09LeastQ
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09QuarterStep B09FixedHop

def Thin (c : ℕ) :=
  0<c ∧ c%3≠0 ∧ c%9≠8 ∧ (c%2=0 ∨ c%8=7) ∧ flag (4*c)=true ∧
    (c%2=1 → flag ((9*c+1)/2)=true)

def First (P : ℕ → Prop) (c : ℕ) :=
  Thin c ∧ ¬ Q P c ∧ ¬ Q P (2*c) ∧
  (∀ x, 0<x → x<4*c-1 → (P x ↔ P 1)) ∧
  (∀ d, 0<d → d<c → Q P d)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem twice {c : ℕ} (pos : 0<c) (long : flag (4*c)=true) :
    Q P (2*c) ↔ Q P c := by
  have a := (fork inv (by omega : (4*c-1)%2=1)).1 (by
    rw [show 4*c-1+1=4*c by omega];exact long)
  rw [show 2*(4*c-1)+1=8*c-1 by omega] at a
  unfold Q
  rw [double_label inv,←quarter inv (by omega : 0<4*c-1) (by omega : 4*c=4*c-1+1),
      ←quarter inv (by omega : 0<8*c-1) (by omega : 4*(2*c)=8*c-1+1),a]

theorem least {n : ℕ} (pos : 0<n) (bad : ¬ (P n ↔ P 1))
    (lower : ∀ x, 0<x → x<n → (P x ↔ P 1)) :
    ∃ c, 4*c=n+1 ∧ First P c := by
  have big : 1<n := by
    have h : n≠1 := by intro e;rw [e] at bad;exact bad Iff.rfl
    omega
  obtain ⟨a,b,_,f⟩ := fits big
  have r := alignQ inv big
  unfold MatchQ at r
  have nz : (choose n).2≠0 := by
    intro e
    rw [ite_eq_left e] at r
    exact bad (r.trans (lower _ a b))
  rw [ite_eq_right nz] at r
  have q : ¬ Q P (choose n).2 := fun u => bad ((r.mp u).trans (lower _ a b))
  obtain ⟨e,t,o,l,_⟩ := f nz
  let c := (choose n).2
  have eq : 4*c=n+1 := e
  have p : 0<c := by omega
  have fail : ∀ y, 0<y → y<n → (P n ↔ P y) → False :=
    fun y py h w => bad (w.trans (lower y py h))
  have ne : c%9≠8 := by
    intro u
    have z := B09AfterHop.center inv (n/9)
    rw [show 9*(n/9)+4=n by omega] at z
    exact fail _ (by omega) (by omega) z.symm
  have extra : c%2=1 → flag ((9*c+1)/2)=true := by
    intro oc
    have z := B09AfterHop.center inv (n/8)
    rw [show 8*(n/8)+3=n by omega] at z
    by_contra g
    have m : (9*(n/8)+4)%2=1 := by omega
    have u := (fork inv m).2 (by
      rw [show 9*(n/8)+4+1=(9*c+1)/2 by omega];simpa using g)
    exact fail _ (by omega) (by omega) (z.trans u)
  refine ⟨c,eq,⟨p,t,ne,o,l,extra⟩,q,fun u => q ((twice inv p l).mp u),?_,?_⟩
  · rwa [show 4*c-1=n by omega]
  intro d hd lt
  exact (lower d hd (by omega)).trans ((lower (4*d-1) (by omega) (by omega)).symm.trans
    (quarter inv (by omega) (by omega)))

theorem existsFirst {u : ℕ} (p : 0<u) (b : ¬ (P u ↔ P 1)) :
    ∃ c, 4*c≤u+1 ∧ First P c := by
  classical
  have ex : ∃ n, 0<n ∧ ¬ (P n ↔ P 1) := ⟨u,p,b⟩
  obtain ⟨a,f⟩ := Nat.find_spec ex
  have le := Nat.find_min' ex (show 0<u ∧ ¬(P u ↔ P 1) from ⟨p,b⟩)
  obtain ⟨c,e,z⟩ := least inv a f (fun x px h =>
    Classical.byContradiction fun neg => Nat.find_min ex h ⟨px,neg⟩)
  exact ⟨c,by omega,z⟩

theorem interval_iff (C : ℕ) :
    (∀ c, Thin c → c≤C → Q P c) ↔
      (∀ n, 0<n → n≤4*C+2 → (P n ↔ P 1)) := by
  constructor
  · intro all n p l
    by_contra b
    obtain ⟨c,e,z⟩ := existsFirst inv p b
    exact z.2.1 (all c z.1 (by omega))
  intro all c t h
  have := t.1
  exact (all c (by omega) (by omega)).trans ((all (4*c-1) (by omega) (by omega)).symm.trans
    (quarter inv (by omega) (by omega)))

#print axioms twice
#print axioms least
#print axioms existsFirst
#print axioms interval_iff
end CollatzConjecture.B09LeastQ
