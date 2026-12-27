import Collatz.Ledger.HLWindow
import Collatz.Ledger.HLScopeMali

/-!
# Integer block discrepancies at every retained comparison

For any d > 1 there is a progression of lengths H such that at a
comparison with gaps 1+d*c, two length-H sums of c must differ by at
least two. The same applies on every suffix. This holds at the same
witness as the packet, spacing and inverse-price restrictions.
-/

namespace CollatzConjecture.HLOscillation

open HLScopeFilter HLPriority HLRestartPrice HLAllPrimes HLWindow

variable {x y e f c : Seq} {L : List Test} {d r H j : ℕ}

def sums (c : Seq) (H i : ℕ) := date (fun n => c (i+n)) H

def Spread (c : Seq) (H : ℕ) := ∃ i k, sums c H i+2 ≤ sums c H k

def Allowed (d H : ℕ) :=
  0<H ∧ ∃ r j : ℕ, 0<r ∧ r<d ∧ 3^j*M r*3^H ≡ 3^j*M r*2^H [MOD M d]

theorem mult {a b t n : ℕ} (p : a*b ≡ a*t [MOD n]) (j : ℕ) :
    a*b^j ≡ a*t^j [MOD n] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    apply (ih.mul_right _).trans
    rw [Nat.mul_right_comm a (t^j) b,Nat.mul_right_comm a (t^j) t]
    exact p.mul_right _

theorem Allowed.multiple (h : Allowed d H) {k : ℕ} (hk : 0<k) : Allowed d (H*k) := by
  obtain ⟨a,r,j,b,q,p⟩ := h
  refine ⟨Nat.mul_pos a hk,r,j,b,q,?_⟩
  rw [pow_mul,pow_mul]
  exact mult p k

theorem progression (hd : 1<d) : ∃ H : ℕ, Allowed d H := by
  have mp : 0<M d := lt_of_le_of_lt (Nat.zero_le _) (M_lt hd)
  let F (n : ℕ) : Fin (M d) × Fin (M d) :=
    (⟨2^n%M d,Nat.mod_lt _ mp⟩,⟨3^n%M d,Nat.mod_lt _ mp⟩)
  obtain ⟨i,k,lt,eq⟩ : ∃ i k, i<k ∧ F i=F k := by
    obtain ⟨i,k,n,v⟩ := Finite.exists_ne_map_eq_of_infinite F
    rcases lt_or_gt_of_ne n with h|h
    · exact ⟨i,k,h,v⟩
    exact ⟨k,i,h,v.symm⟩
  have two : 2^(k-i) ≡ 1 [MOD M d] := by
    apply Nat.ModEq.cancel_left_of_coprime ((M_coprime (by omega : 0<d)).pow_right i)
    rw [← pow_add,Nat.add_sub_of_le lt.le,mul_one]
    exact congrArg (fun u => u.1.val) eq.symm
  refine ⟨k-i,by omega,1,i,by decide,hd,?_⟩
  rw [show M 1=1 by decide,mul_one,← pow_add,Nat.add_sub_of_le lt.le]
  have three : 3^k ≡ 3^i [MOD M d] := by
    exact congrArg (fun u => u.2.val) eq.symm
  exact three.trans (by simpa only [mul_one] using two.symm.mul_left (3^i))

private theorem from_sums (p : ∀ i, f i=1+d*c i) (i n : ℕ) :
    date f (i+n)=date f i+n+d*sums c n i := by
  induction n with
  | zero => simp [sums,date]
  | succ n ih =>
    unfold sums at *
    rw [← Nat.add_assoc i n 1,date,ih,p (i+n),date]
    ring

private theorem two_values (v : ¬ Spread c H) :
    ∃ q : ℕ, ∃ b : Seq, (∀ i, b i=0 ∨ b i=1) ∧ ∀ i, sums c H i=q+b i := by
  classical
  have s : ∃ q, ∃ i, sums c H i=q := ⟨_,0,rfl⟩
  let q := Nat.find s
  obtain ⟨t,a⟩ := Nat.find_spec s
  have lo (i : ℕ) : q ≤ sums c H i := Nat.find_min' s ⟨i,rfl⟩
  have hi (i : ℕ) : sums c H i<q+2 := by
    by_contra! k
    exact v ⟨t,i,by rw [a]; exact k⟩
  exact ⟨q,fun i => sums c H i-q,fun i => by dsimp only; have := lo i; have := hi i; omega,
    fun i => (Nat.add_sub_of_le (lo i)).symm⟩

theorem spread (h : Compared L x e) (s : Stable L) (mem : marker ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0)) (k : keep (tests L) e f)
    (p : ∀ i, f i=1+d*c i) (a : Allowed d H) : Spread c H := by
  by_contra v
  obtain ⟨q,b,bit,t⟩ := two_values v
  obtain ⟨pos,r,j,hr,lt,w⟩ := a
  have win : Window f b H (H+d*q) d := by
    refine ⟨pos,bit,?_⟩
    intro i
    rw [from_sums p i H,t]
    ring
  exact automatic h s mem hy u k win hr lt (fun i => ⟨_,p i⟩) w

#print axioms Allowed.multiple
#print axioms progression
#print axioms spread

structure Restrictions (y f : Seq) : Prop where
  opening : ∀ b H A d r j, Window f b H A d → 0<r → r<d →
    ¬ 3^j*M r*y H ≡ 3^j*M r*y 0 [MOD M d]
  oscillation : ∀ c d H, (∀ i, f i=1+d*c i) → Allowed d H → Spread c H

theorem Restrictions.both (v : Restrictions y f) (p : ∀ i, f i=1 ∨ f i=5) :
    (∃ i, f i=1 ∧ f (i+1)=1) ∧ ∃ i, f i=5 ∧ f (i+1)=5 := by
  let c (i : ℕ) := if f i=1 then 0 else 1
  have a : Allowed 4 2 := ⟨by decide,2,0,by decide,by decide,by decide⟩
  have t (i : ℕ) : f i=1+4*c i := by unfold c; have := p i; split <;> omega
  obtain ⟨i,k,q⟩ := v.oscillation _ _ _ t a
  have two (z : ℕ) : sums c 2 z=c z+c (z+1) := by
    change 0+c z+c (z+1)=_
    rw [zero_add]
  rw [two i,two k] at q
  have h (i : ℕ) : c i=0 ∨ c i=1 := by unfold c; split <;> simp
  have := h i
  have := h (i+1)
  have := h k
  have := h (k+1)
  exact ⟨⟨i,by rw [t i]; omega,by rw [t (i+1)]; omega⟩,
    ⟨k,by rw [t k]; omega,by rw [t (k+1)]; omega⟩⟩

theorem Restrictions.six (v : Restrictions y f) (p : ∀ i, f i=1+3*c i) :
    Spread c 6 :=
  v.oscillation c 3 6 p ⟨by decide,1,0,by decide,by decide,by decide⟩

noncomputable def suite (L : List Test) := HLScopeMali.suite (marker :: L)

theorem stable_suite (st : Stable L) : Stable (suite L) := by
  apply HLScopeMali.suite_stable
  intro t m
  rcases List.mem_cons.mp m with rfl|u
  · exact marker_stable
  exact st t u

theorem retained (h : Compared (suite L) x e) (st : Stable L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (k : keep (tests (suite L)) e f) : Restrictions y f := by
  have m : marker ∈ suite L := by simp [suite,HLScopeMali.suite,HLScopeMali.extra]
  exact ⟨fun _ _ _ _ _ j w hr lt => no_kept h (stable_suite st) m hy u k w hr lt j,
    fun _ _ _ p a => spread h (stable_suite st) m hy u k p a⟩

theorem restart (h : Compared (suite L) x e) (st : Stable L)
    (hy : Marks y f) {a b : ℕ} (r : Reach (suite L) x e (y 0) a b) (i : ℕ) :
    Restrictions (fun n => y (i+n)) (fun n => f (i+n)) :=
  retained h st (HLScopeCommon.shift hy i) (HLScopeCommon.unb_shift hy r.unb i)
    ((r.seen.of_odd hy).trans (keep_tail _ _ i))

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeMali.Remaining (marker :: L) x e
  visits : ∀ y f, Marks y f → HasUnboundedOrbit (y 0) →
    keep (tests (suite L)) e f → Restrictions y f

theorem Remaining.tail (h : Remaining L x e) (i : ℕ) :
    Restrictions (fun n => x (i+n)) (fun n => e (i+n)) := by
  have v := h.prior.prior.prior.first
  exact h.visits _ _ (HLScopeCommon.shift v.marks i)
    (HLScopeCommon.unb_shift v.marks v.escapes i) (keep_tail _ _ i)

theorem reduce (st : Stable L) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeMali.reduce (marker :: L) hp hu
  exact ⟨x,e,h,fun _ _ => retained h.prior.prior.first.compared st⟩

theorem noDivergentOrbit_iff (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeMali.noDivergentOrbit_iff (marker :: L)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms Restrictions.both
#print axioms Restrictions.six
#print axioms stable_suite
#print axioms retained
#print axioms restart
#print axioms Remaining.tail
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLOscillation
