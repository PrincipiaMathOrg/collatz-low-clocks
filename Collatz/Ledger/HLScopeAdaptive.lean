import Collatz.Ledger.HLScopeStable

/-!
# Finite spectral lists chosen by an invariant of the input

For a bounded gap itinerary the odd dates change by a bounded amount
under any signed schedule, shift or finite prefix. The least k with
(k+1)n ≤ k t_n + O(1) is therefore unchanged. One priority test can
select every test in a finite list F(k), even for unbounded parameter k.
-/

namespace CollatzConjecture.HLScopeAdaptive

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice

variable {x y e f g : Seq} {p q : Terms} {d D : ℕ} {w : Seq}
variable {L : List Test} {F : ℕ → List Test}

def Drift (e f : Seq) : Prop :=
  ∃ B, ∀ i, date e i ≤ date f i+B ∧ date f i ≤ date e i+B

def Density (e : Seq) (k : ℕ) : Prop :=
  ∃ C, ∀ n, (k+1)*n ≤ k*date e n+C

open Classical in
noncomputable def index (P : ℕ → Prop) : ℕ :=
  if h : ∃ k, P k then Nat.find h else 0

noncomputable def radius (e : Seq) := index (Density e)

theorem density_radius {k : ℕ} (b : Density e k) : Density e (radius e) := by
  classical
  have t : ∃ k, Density e k := ⟨k,b⟩
  unfold radius index
  rw [dite_eq_left t]
  exact Nat.find_spec t

theorem Drift.symm (h : Drift e f) : Drift f e := by
  obtain ⟨B,b⟩ := h
  exact ⟨B,fun i => (b i).symm⟩

theorem Drift.density (h : Drift e f) (k : ℕ) (a : Density e k) : Density f k := by
  obtain ⟨B,b⟩ := h
  obtain ⟨C,c⟩ := a
  refine ⟨k*B+C,fun n => (c n).trans ?_⟩
  rw [← Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (b n).1) C

theorem Drift.same (h : Drift e f) : radius e = radius f :=
  congrArg index (funext (fun k => propext ⟨h.density k,h.symm.density k⟩))

private theorem shift_date (e : Seq) (i j : ℕ) :
    date e (i+j) = date e i + date (fun n => e (i+n)) j := by
  induction j with
  | zero => simp [date]
  | succ j ih => rw [← Nat.add_assoc,date,ih,date,Nat.add_assoc]

theorem shift_back {i : ℕ} (h : Bounded (fun n => e (i+n))) : Bounded e := by
  obtain ⟨B,b⟩ := h
  have g : (Set.range (fun j : Fin i => e j.val)).Finite := Set.finite_range _
  obtain ⟨C,c⟩ := g.bddAbove
  refine ⟨max B C,fun n => ?_⟩
  rcases lt_or_ge n i with t|t
  · exact (c (show e n ∈ Set.range (fun j : Fin i => e j.val) from ⟨⟨n,t⟩,rfl⟩)).trans
      (le_max_right _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  exact (b k).trans (le_max_left _ _)

theorem drift_shift (b : Bounded e) (i : ℕ) : Drift e (fun n => e (i+n)) := by
  obtain ⟨B,h⟩ := b
  have a (n k : ℕ) : date e n ≤ date e (n+k) ∧ date e (n+k) ≤ date e n+B*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc n k 1,date,Nat.mul_succ]
      have := h (n+k)
      omega
  refine ⟨date e i+B*i,fun n => ?_⟩
  have q := a n i
  rw [Nat.add_comm n i,shift_date] at q
  omega

theorem bounded_cons (b : Bounded e) (j : ℕ) : Bounded (cons j e) := by
  obtain ⟨B,h⟩ := b
  refine ⟨max j B,?_⟩
  rintro (_|n)
  · exact le_max_left _ _
  exact (h n).trans (le_max_right _ _)

theorem radius_cons (b : Bounded e) (j : ℕ) : radius (cons j e) = radius e := by
  have h : (fun n => cons j e (1+n)) = e := by
    funext n
    rw [Nat.add_comm]
    rfl
  exact (drift_shift (bounded_cons b j) 1).same.trans (congrArg radius h)

private theorem den_compare (s : Schedule x e p q d D w)
    {i j : ℕ} (h : den e p q i ≤ den e p q j) :
    w i + date e j ≤ w j + date e i := by
  have hd : 0 < D := by
    have a := s.oddD
    by_contra! bad
    rw [show D=0 by omega] at a
    exact (by decide : ¬Nat.Coprime 0 2) a
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have a : (D:ℝ)*2^(w i+date e j) ≤ (D:ℝ)*2^(w j+date e i) := by
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc,← den_eq s,← den_eq s]
    have b := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (2:ℝ)^date e i*2^date e j by positivity)
    linarith only [b]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (le_of_mul_le_mul_left a hd')

theorem drift_signed (s : Schedule x e p q d D w) (b : Bounded e) :
    Drift e (fun n => w (n+1)-w n) := by
  let f := den e p q
  have f0 : (Set.range f).Nonempty := ⟨f 0,0,rfl⟩
  obtain ⟨_,⟨i,rfl⟩,m⟩ := Set.exists_min_image _ id (finite_den b p q) f0
  obtain ⟨_,⟨j,rfl⟩,M⟩ := Set.exists_max_image _ id (finite_den b p q) f0
  have eq (n : ℕ) : w n = date (fun k => w (k+1)-w k) n + w 0 := by
    induction n with
    | zero => simp [date]
    | succ n ih =>
      rw [date]
      have v : w n < w (n+1) := s.inc (Nat.lt_succ_self n)
      omega
  refine ⟨date e i + w j + w 0,fun n => ?_⟩
  have a := den_compare s (i:=i) (j:=n) (m _ ⟨n,rfl⟩)
  have t := den_compare s (i:=n) (j:=j) (M _ ⟨n,rfl⟩)
  have := eq n
  omega

def Full (L : List Test) (F : ℕ → List Test) (e : Seq) : Prop :=
  Bounded e ∧ ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    Bounded f → radius f=radius e → keep (tests L) e f →
    keep (F (radius e)) e f → keep (F (radius e)) f e

theorem Full.transfer (h : Full L F e) (b : Bounded f) (q : radius f=radius e)
    (u : keep (tests L) e f) (v : keep (F (radius e)) e f) : Full L F f := by
  refine ⟨b,?_⟩
  intro y g a r bg j w t
  rw [q] at t ⊢
  exact (h.2 a r bg (j.trans q) (u.trans w) (v.trans t)).trans v

noncomputable def adaptive (L : List Test) (F : ℕ → List Test) : Test where
  holds := Full L F
  tail := by
    intro e h i
    obtain ⟨B,b⟩ := h.1
    exact h.transfer ⟨B,fun n => b (i+n)⟩ (drift_shift h.1 i).same.symm
      (keep_tail _ e i) (keep_tail _ e i)
  signed := by
    intro x e p q d D w s h
    exact h.transfer (output_bounded s h.1) (drift_signed s h.1).same.symm
      (keep_signed _ s) (keep_signed _ s)

theorem adaptive_stable (st : Stable L) (su : ∀ k, Stable (F k)) :
    Stable (adaptive L F :: L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · intro e h j
    change Full L F e at h
    exact h.transfer (bounded_cons h.1 j) (radius_cons h.1 j)
      (fun _ m b => stable_tests st _ m b j) (fun _ m b => su _ _ m b j)
  exact st _ m

private theorem maximize (K : List Test) {A : Seq → Prop} (h : Available A) :
    ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧ A e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → A f → keep K e f → keep K f e := by
  induction K generalizing A with
  | nil =>
    obtain ⟨x,e,hx,u,a⟩ := h
    exact ⟨x,e,hx,u,a,fun _ _ _ _ _ m => by simp at m⟩
  | cons t K ih =>
    let B (g : Seq) := A g ∧ (Available (fun f => A f ∧ t.holds f) → t.holds g)
    have ha : Available B := by
      by_cases r : Available (fun f => A f ∧ t.holds f)
      · obtain ⟨x,e,hx,u,a,b⟩ := r
        exact ⟨x,e,hx,u,a,fun _ => b⟩
      obtain ⟨x,e,hx,u,a⟩ := h
      exact ⟨x,e,hx,u,a,fun v => (r v).elim⟩
    obtain ⟨x,e,hx,u,⟨a,b⟩,k⟩ := ih ha
    refine ⟨x,e,hx,u,a,?_⟩
    intro y f hy uy ay r z hz q
    rcases List.mem_cons.mp hz with rfl|g
    · exact b ⟨y,f,hy,uy,ay,q⟩
    exact k hy uy ⟨ay,fun v => r t List.mem_cons_self (b v)⟩
      (fun w m => r w (List.mem_cons_of_mem _ m)) z g q

theorem force (h : Compared (adaptive L F :: L) x e) (b : Bounded e) : Full L F e := by
  let A (f : Seq) := Bounded f ∧ radius f=radius e ∧ keep (tests L) e f
  have z : Available A := ⟨x,e,h.marks,h.escapes,b,rfl,fun _ _ => id⟩
  obtain ⟨y,f,hy,u,⟨bf,q,k⟩,maxi⟩ := maximize (F (radius e)) z
  have a : Full L F f := by
    refine ⟨bf,?_⟩
    intro w g hw v bg r w0 t
    rw [q] at t ⊢
    exact maxi hw v ⟨bg,r.trans q,k.trans w0⟩ t
  have p : keep (tests (adaptive L F :: L)) e f := by
    intro t ht l
    rcases (show t=adaptive L F ∨ t ∈ tests L by
        simpa [tests,or_left_comm,or_assoc,or_comm] using ht) with rfl|m
    · exact a
    exact k t m l
  exact (h.compare hy u p).1 (adaptive L F) (by simp [tests]) a

theorem suffix (h : Compared (adaptive L F :: L) x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n))) :
    keep (F (radius (fun n => e (i+n)))) (fun n => w (n+1)-w n) (fun n => e (i+n)) := by
  have a := (force h (shift_back b)).transfer b
    (drift_shift (shift_back b) i).same.symm (keep_tail _ e i) (keep_tail _ e i)
  have u := HLScopeCommon.unb_shift h.marks h.escapes i
  have g := s.admissible (HLScopeCommon.pos_shift h.marks i) u
  exact a.2 g.output (g.unbounded u) (output_bounded s b) (drift_signed s b).same.symm
    (keep_signed _ s) (keep_signed _ s)

theorem root {K : Type} [Field K] [CharZero K] {R : K}
    (h : Compared (adaptive L F :: L) x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (m : fieldTest R ∈ F (radius (fun n => e (i+n))))
    (z : HLScopeField.eval R p=HLScopeField.eval R q) :
    HLScopeField.Light R (fun n => e (i+n)) :=
  suffix h i s b _ m (HLScopeField.entry s b z)

#print axioms adaptive_stable
#print axioms force
#print axioms suffix
#print axioms root
#print axioms density_radius
#print axioms drift_shift
#print axioms drift_signed

end CollatzConjecture.HLScopeAdaptive
