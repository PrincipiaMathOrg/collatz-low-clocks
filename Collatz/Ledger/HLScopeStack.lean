import Collatz.Ledger.HLScopeSlopes

/-! # Joint collision of finitely many retained marks -/

namespace CollatzConjecture.HLScopeTies

open HLPriority HLScopeFilter
open HLScopeTwoRoot (F)
open HLScopeField (Light)
open HLScopeWide (Pulse)

variable {x e P : Seq} {a b A K c d i j n : ℕ} {z : F} {V : ℕ → F}

def cut (P : Seq) (i n : ℕ) := P (i+n)-P i

theorem cut_zero (P : Seq) (i : ℕ) : cut P i 0=0 := by simp [cut]

theorem eq_cut (h : Monotone P) (i n : ℕ) : P (i+n) = P i+cut P i n :=
  (Nat.add_sub_of_le (h (Nat.le_add_right _ _))).symm

theorem Growth.cut (h : Growth P b d) (i : ℕ) : Growth (HLScopeTies.cut P i) b d := by
  constructor
  · intro n m w
    exact Nat.sub_le_sub_right (h.1 (Nat.add_le_add_left w i)) _
  intro n
  have := h.2 (i+n)
  unfold HLScopeTies.cut
  rw [← Nat.add_assoc]
  omega

theorem Split.cut (h : Split P K b d) (m : Monotone P) (i : ℕ) :
    Split (HLScopeTies.cut P i) K b d := by
  intro n
  have t := h (i+n)
  rw [Nat.add_assoc,eq_cut m i (n+1),eq_cut m i n,Nat.mul_add,Nat.mul_add] at t
  omega

theorem Response.cut (h : Response z P V) (m : Monotone P) (i : ℕ) :
    Response z (HLScopeTies.cut P i) (fun n => V (i+n)) := by
  refine ⟨h.1.subset (by rintro _ ⟨k,rfl⟩; exact ⟨i+k,rfl⟩),fun k => ?_⟩
  have t := h.2 (i+k)
  rw [Nat.add_assoc,eq_cut m i (k+1),eq_cut m i k,Nat.add_sub_add_left] at t
  exact t

theorem Levels.mono {G H : ℕ → Prop} (w : Levels G A n)
    (h : ∀ a, A < a → G a → H a) : Levels H A n := by
  induction w with
  | nil => exact Levels.nil _
  | cons l p t ih => exact Levels.cons l (h _ l p) (ih (fun a u => h a (l.trans u)))

def Mark (e : Seq) (a : ℕ) := ∃ z : F, HLScopeTwoRoot.Unit a z ∧ Light (2*z) e

def Match (P : Seq) (i j a : ℕ) :=
  ∃ z : F, ∃ V, HLScopeTwoRoot.Unit a z ∧ Response z P V ∧ V i=V j

theorem Match.next (t : Match P i j a) (h : cut P i 1=cut P j 1) : Match P (i+1) (j+1) a := by
  obtain ⟨z,V,m,v,p⟩ := t
  rw [v.2 i,v.2 j] at p
  unfold cut at h
  rw [h] at p
  exact ⟨z,V,m,v,mul_left_cancel₀ (div_ne_zero two_ne_zero (pow_ne_zero _ m.nz))
    (add_left_cancel p)⟩

theorem Match.tie (t : Match P i j a) (v : Growth P b d) (pd : 0 < d) (gt : 4*b < a)
    (ne : cut P i 1≠cut P j 1) : Tie (cut P i) (cut P j) a d := by
  obtain ⟨z,V,m,w,p⟩ := t
  exact HLScopeTies.tie m (v.cut i) (v.cut j) pd gt (cut_zero _ _) (cut_zero _ _) ne
    (w.cut v.1 i) (w.cut v.1 j) p

theorem states (h : Pulse e P) (l : Levels (Mark e) A n) :
    ∃ (T : Type) (state : ℕ → T), Finite T ∧
      ∀ i j, state i=state j → Levels (Match P i j) A n := by
  induction l with
  | nil => exact ⟨Unit,fun _ => (),inferInstance,fun _ _ _ => Levels.nil _⟩
  | cons lt p u ih =>
    obtain ⟨z,m,g⟩ := p
    obtain ⟨V,f,t⟩ := HLScopeMirror.values h g m.nz
    have v : Response z P V := ⟨f,fun i =>
      t i _ (Nat.add_sub_of_le (h.inc (Nat.lt_succ_self _)).le).symm⟩
    obtain ⟨T,s,fin,p⟩ := ih
    have := f.to_subtype
    refine ⟨Set.range V × T,fun i => (⟨V i,i,rfl⟩,s i),inferInstance,fun i j a => ?_⟩
    exact Levels.cons lt ⟨z,V,m,v,congrArg (fun x : Set.range V × T => x.1.val) a⟩
      (p i j (congrArg Prod.snd a))

theorem decode (h : Pulse e P) (v : Growth P b d) (pd : 0 < d) (s : Split P K b d)
    (th : 4*b ≤ A) (k : K*b ≤ A) (len : 4*K*b < n) (l : Levels (Mark e) A n) :
    ∃ i j, i < j ∧ ∀ t, P (i+t)+P j=P (j+t)+P i := by
  obtain ⟨T,f,fin,q⟩ := states h l
  obtain ⟨i,j,ne,y⟩ := Finite.exists_ne_map_eq_of_infinite f
  have next {i j} (u : Levels (Match P i j) A n) : cut P i 1=cut P j 1 := by
    by_contra bad
    have g := u.mono (H:=fun a => Tie (cut P i) (cut P j) a d)
      (fun _ b t => t.tie v pd (th.trans_lt b) bad)
    exact (not_le_of_gt len) (budget (v.cut i) (v.cut j) pd (cut_zero _ _) (cut_zero _ _)
      (s.cut v.1 i) (s.cut v.1 j) k g)
  have t (r : ℕ) : Levels (Match P (i+r) (j+r)) A n ∧ P (i+r)+P j=P (j+r)+P i := by
    induction r with
    | zero => exact ⟨q i j y,Nat.add_comm _ _⟩
    | succ r ih =>
      have w := next ih.1
      rw [← Nat.add_assoc i r 1,← Nat.add_assoc j r 1]
      refine ⟨ih.1.mono (fun _ _ m => m.next w),?_⟩
      have := ih.2
      rw [eq_cut v.1 (i+r) 1,eq_cut v.1 (j+r) 1,w]
      omega
  rcases ne.lt_or_gt with a|a
  · exact ⟨i,j,a,fun r => (t r).2⟩
  exact ⟨j,i,a,fun r => (t r).2.symm⟩

theorem no_marks (h : Pulse e P) (v : Growth P b d) (pd : 0 < d) (s : Split P K b d)
    (th : 4*b ≤ A) (k : K*b ≤ A) (len : 4*K*b < n)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0)) : ¬ Levels (Mark e) A n := by
  intro l
  obtain ⟨I,J,lt,t⟩ := decode h v pd s th k len l
  apply (h.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,v,w⟩ := h.cover (P I+n)
  have ge : I ≤ k := by
    by_contra! bad
    have := h.inc.monotone (show k+1 ≤ I by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := t r
  have h1 := t (r+1)
  rw [← Nat.add_assoc I r 1,← Nat.add_assoc J r 1] at h1
  by_cases z : P I+n=P (I+r)
  · rw [z,show P J+n=P (J+r) by omega,h.two,h.two]
  rw [h.one (I+r) _ (by omega) w,h.one (J+r) _ (by omega) (by omega)]

#print axioms Match.tie
#print axioms states
#print axioms decode
#print axioms no_marks

end CollatzConjecture.HLScopeTies
