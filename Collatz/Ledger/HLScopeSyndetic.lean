import Collatz.Ledger.HLScopeHull

/-!
# Reflected bursts with bounded waiting time

Both earlier barriers are used unchanged. A long low-density region
would supply a limiting pulse word, and the finite marks would make it
eventually periodic. Such a limit is impossible in a persistent supply.
-/

namespace CollatzConjecture.HLScopeScale

open Filter HLPriority HLScopeFilter HLScopeTies HLScopeTerminal HLRestartPrice
open HLScopeMirror (Model)
open HLScopeFactors (Limit)
open HLScopeHull

variable {x e f P X Q K A T : Seq} {m s r U C d j b h B k : ℕ}
variable {L : List Test}

def Calm (P : Seq) (B k h i : ℕ) :=
  P (i+h) ≤ P i+2*B*h ∧
    (P (i+1) ≤ P i+k*B ∨ k*P i+h ≤ k*P (i+1))

def Syndetic (a : ℕ → Prop) := ∃ M, ∀ i, ∃ t < M, a (i+t)

theorem calm_limit (a : Positions P T A)
    (v : ∀ N t, t<N → Calm P B k h (A N+t)) (i : ℕ) : Calm T B k h i := by
  have n : ∀ᶠ N in D, i<N :=
    (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨N,l,u,w,q⟩ := (n.and ((a i).and ((a (i+1)).and (a (i+h))))).exists
  have z := v N i l
  unfold Calm at *
  rw [Nat.add_assoc (A N) i h,Nat.add_assoc (A N) i 1,u,w,q,
    Nat.mul_add k (P (A N)),Nat.mul_add k (P (A N))] at z
  omega

theorem target_of_wait (c : Model f P X Q m r U C d j) (t : Floor P s)
    (mono : Monotone K) (pos : 0<h)
    (price : 4*B ≤ (K s+4)*s) (len : k*B ≤ K s*s)
    (aper : ∀ {p : ℕ}, 0<p → ¬ Limit p f)
    (v : ∀ M, ∃ i, ∀ n < M, Calm P B k h (i+n)) : Target K f := by
  choose A b using v
  obtain ⟨g,T,gf,aa,hg⟩ := positions c A
  have w := calm_limit aa b
  refine ⟨_,_,_,_,_,c.row,?_⟩
  intro x b hx u le marks
  have sb := Nat.le_of_mul_le_mul_right ((lower c hx u t).trans le) (c.pj.trans_le c.small)
  have h0 := price.trans (Nat.mul_le_mul (Nat.add_le_add_right (mono sb) _) sb)
  have l := len.trans (Nat.mul_le_mul (mono sb) sb)
  have k0 := l.trans (Nat.mul_le_mul_right b (Nat.le_add_right (K b) 4))
  have p : 4*k*B < 4*K b*b+1 := by
    rw [Nat.mul_assoc,Nat.mul_assoc 4]
    omega
  have gr : Growth T B h := ⟨hg.inc.monotone,fun i => (w i).1⟩
  have sep : Split T k B h := fun i => (w i).2
  obtain ⟨i,j,ij,a⟩ := decode hg gr pos sep h0 k0 p (gf.levels marks)
  obtain ⟨p,l,q⟩ := limit_of_pair hg ij a
  exact aper l (gf.period q)

theorem surge (h0 : Compared L x e) (st : Stable L) (mem : barrier (Target K) ∈ L)
    (thin : barrier HLScopeThin.Target ∈ L) (a : Above e f)
    (c : Model f P X Q m r U C d j) (t : Floor P s)
    (mono : Monotone K) (pos : 0<h)
    (price : 4*B ≤ (K s+4)*s) (len : k*B ≤ K s*s) :
    Syndetic (fun i => ¬ Calm P B k h i) := by
  have u : HLScopeThin.Supply e := HLScopeThin.supply h0 st thin a ⟨r,P,X,Q,m,U,C,d,j,c⟩
  by_contra bad
  unfold Syndetic at bad
  push Not at bad
  exact HLScopeTies.no_above h0 st mem a
    (target_of_wait c t mono pos price len (fun p => u.aperiodic a p) bad)

theorem bursts (h0 : Compared L x e) (st : Stable L) (mem : barrier (Target K) ∈ L)
    (thin : barrier HLScopeThin.Target ∈ L) (a : Above e f)
    (c : Model f P X Q m r U C d j) (t : Two P s r)
    (mono : Monotone K) (lo : s ≤ B)
    (price : 4*B ≤ (K s+4)*s) (len : B ≤ K s*s) :
    Syndetic (fun i => B < count P r i r) := by
  have b : Floor P s := by
    intro i
    have := t.2 i
    have := t.1
    omega
  obtain ⟨M,v⟩ := surge h0 st mem thin a c b mono c.pr price (k:=1) (by simpa)
  refine ⟨M,fun i => ?_⟩
  obtain ⟨l,q,h⟩ := v i
  refine ⟨l,q,lt_of_not_ge (fun no => h ⟨?_,?_⟩)⟩
  · have w := length_le t (i+l) r
    have g := Nat.mul_le_mul_right r no
    have m := Nat.mul_le_mul_right r lo
    rw [Nat.mul_comm r s] at w
    rw [Nat.mul_assoc]
    omega
  have := t.2 (i+l)
  simp only [one_mul]
  omega

#print axioms calm_limit
#print axioms target_of_wait
#print axioms surge
#print axioms bursts

end CollatzConjecture.HLScopeScale
