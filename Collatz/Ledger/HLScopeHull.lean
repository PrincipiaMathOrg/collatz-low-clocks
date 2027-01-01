import Collatz.Ledger.HLScopeThin
import Collatz.Ledger.HLScopeScale

/-!
# Limits of finite windows retain the field marks

The limiting gap word need not be an actual odd itinerary. An eventual
periodicity conclusion on it is pulled back to long finite windows
before using an obstruction on the original itinerary.
-/

namespace CollatzConjecture.HLScopeHull

open Filter HLPriority HLScopeTies HLScopeFactors
open HLScopeWide (Pulse)
open HLScopeMirror (Model)
open HLScopeRange (Bounded)
open HLScopeField (Light)

noncomputable abbrev D : Ultrafilter ℕ := Ultrafilter.of atTop

variable {e f P Q X A S : Seq} {m r U C d j p : ℕ}

theorem pick {T : Type} (v : ℕ → ℕ → T) (a : ℕ → Set T)
    (fin : ∀ i, (a i).Finite) (fits : ∀ n i, v n i ∈ a i) :
    ∃ w : ℕ → T, ∀ i, w i ∈ a i ∧ ∀ᶠ n in D, v n i=w i := by
  have t (i : ℕ) : ∃ x ∈ a i, ∀ᶠ n in D, v n i=x := by
    apply (Ultrafilter.eventually_exists_mem_iff (P:=fun x n => v n i=x) (fin i)).mp
    exact Eventually.of_forall (fun n => ⟨_,fits n i,rfl⟩)
  exact Classical.axiomOfChoice t

def Approx (e f S : Seq) := ∀ i, ∀ᶠ n in D, e (S n+i)=f i

theorem Approx.light (h : Approx e f S) {F : Type} [Field F] [CharZero F] {R : F}
    (a : Light R e) : Light R f := by
  obtain ⟨⟨B,b⟩,V,fin,t⟩ := a
  obtain ⟨W,v⟩ := pick (fun n i => V (S n+i)) (fun _ => Set.range V)
    (fun _ => fin) (fun n i => ⟨_,rfl⟩)
  refine ⟨⟨B,fun i => ?_⟩,W,fin.subset ?_,fun i => ?_⟩
  · obtain ⟨n,w⟩ := (h i).exists
    exact w ▸ b (S n+i)
  · rintro _ ⟨i,rfl⟩
    exact (v i).1
  obtain ⟨n,l,u,z⟩ := ((h i).and ((v i).2.and (v (i+1)).2)).exists
  have q := t (S n+i)
  rwa [l,u,Nat.add_assoc,z] at q

theorem Approx.levels (h : Approx e f S) {a k : ℕ}
    (t : Levels (Mark e) a k) : Levels (Mark f) a k := by
  apply t.mono
  rintro i _ ⟨z,b,w⟩
  exact ⟨z,b,h.light w⟩

theorem Approx.prefix (h : Approx e f S) (k : ℕ) :
    ∀ᶠ n in D, ∀ i < k, e (S n+i)=f i := by
  induction k with
  | zero => exact Eventually.of_forall (by intros; omega)
  | succ k ih =>
    exact (ih.and (h k)).mono (fun _ u i l => by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
      · exact u.1 i t
      exact u.2)

theorem Approx.period (h : Approx e f S) (t : Limit p f) : Limit p e := by
  intro n
  obtain ⟨i,u⟩ := t n
  obtain ⟨k,a⟩ := (h.prefix (i+p+n)).exists
  refine ⟨S k+i,agree (fun l v => ?_)⟩
  rw [show S k+i+p+l=S k+(i+p+l) by omega,Nat.add_assoc (S k) i l,
    a _ (by omega),a _ (by omega)]
  exact HLScopeFactors.get u _ v

def Positions (P Q A : Seq) := ∀ i, ∀ᶠ n in D, P (A n+i)=P (A n)+Q i

theorem positions (c : Model e P X S m r U C d j) (A : Seq) :
    ∃ f Q, Approx e f (fun n => P (A n)) ∧ Positions P Q A ∧ Pulse f Q := by
  obtain ⟨f,fv⟩ := pick (fun n i => e (P (A n)+i)) (fun _ => Set.range e)
    (fun _ => c.src.bounded.finite) (fun n i => ⟨_,rfl⟩)
  obtain ⟨Q,v⟩ := pick (fun n i => cut P (A n) i) (fun i => Set.Iic (r*i))
    (fun i => Set.finite_Iic _) (fun n i => by
      have := pulse_rise c (A n) i
      simp only [Set.mem_Iic,cut]
      omega)
  have a : Positions P Q A := by
    intro i
    exact (v i).2.mono (fun n g => by
      rw [eq_cut c.src.inc.monotone (A n) i,g])
  refine ⟨f,Q,fun i => (fv i).2,a,?_,?_,?_,?_⟩
  · intro i l lt
    obtain ⟨n,u,w⟩ := ((a i).and (a l)).exists
    have := c.src.inc (Nat.add_lt_add_left lt (A n))
    omega
  · obtain ⟨n,v⟩ := (a 0).exists
    rw [Nat.add_zero] at v
    omega
  · intro i
    obtain ⟨n,l,t⟩ := ((a i).and (fv (Q i)).2).exists
    rw [← t,← l,c.src.two]
  intro i k l t
  obtain ⟨n,a0,a1,u⟩ := ((a i).and ((a (i+1)).and (fv k).2)).exists
  rw [← u]
  apply c.src.one (A n+i)
  · omega
  rw [Nat.add_assoc]
  omega

theorem limit_of_pair (h : Pulse f Q) {I J : ℕ} (lt : I<J)
    (t : ∀ n, Q (I+n)+Q J=Q (J+n)+Q I) :
    ∃ p, 0<p ∧ Limit p f := by
  have l := h.inc lt
  refine ⟨Q J-Q I,by omega,fun n => ⟨Q I,agree (fun k _ => ?_)⟩⟩
  obtain ⟨u,v,w⟩ := h.cover (Q I+k)
  have ge : I ≤ u := by
    by_contra! bad
    have := h.inc.monotone (show u+1 ≤ I by omega)
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := t a
  have h1 := t (a+1)
  rw [← Nat.add_assoc I a 1,← Nat.add_assoc J a 1] at h1
  by_cases z : Q I+k=Q (I+a)
  · rw [z,show Q I+(Q J-Q I)+k=Q (J+a) by omega,h.two,h.two]
  rw [h.one (I+a) _ (by omega) w,h.one (J+a) _ (by omega) (by omega)]

#print axioms pick
#print axioms Approx.light
#print axioms Approx.levels
#print axioms Approx.period
#print axioms positions
#print axioms limit_of_pair

end CollatzConjecture.HLScopeHull
