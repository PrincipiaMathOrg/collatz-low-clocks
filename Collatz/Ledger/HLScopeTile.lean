import Collatz.Ledger.HLScopeLink

/-! # Recovering two symbols from 2-adic contractions -/

namespace CollatzConjecture.HLScopeTile

open HLPriority HLScopeFilter IsUltrametricDist
open HLScopeTwoRoot (F rate norm_left)
open HLScopeMirror (Model)
open HLScopeWide (extra gap)
open HLScopeTwoAct (Trajectory act)
open HLScopeField (Light)

variable {e P X Q L A B : Seq} {m t u U r C d j : ℕ} {z : F}

theorem binary {c d a b : F} {tag : ℕ → Prop} {V : ℕ → F}
    (pa : a≠0) (pb : b≠0) (sa : ‖a‖<1) (sb : ‖b‖<1)
    (ne : c*(1-b)≠d*(1-a))
    (f : (Set.range V).Finite)
    (step : ∀ i, tag i ∧ V i=c+a*V (i+1) ∨ ¬tag i ∧ V i=d+b*V (i+1)) :
    ∃ i k, i < k ∧ ∀ n, tag (i+n) ↔ tag (k+n) := by
  let W (i : ℕ) := c-(1-a)*V i
  let D := c*(1-b)-d*(1-a)
  have pos : 0 < ‖D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have g (i : ℕ) : tag i ∧ W i=a*W (i+1) ∨ ¬tag i ∧ W i=D+b*W (i+1) := by
    rcases step i with ⟨h,q⟩|⟨h,q⟩
    · exact Or.inl ⟨h,by unfold W; rw [q]; ring⟩
    exact Or.inr ⟨h,by unfold W D; rw [q]; ring⟩
  have fin : (Set.range W).Finite := by
    apply (f.image (fun x => c-(1-a)*x)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  obtain ⟨_,⟨k,rfl⟩,top⟩ := Set.exists_max_image _ (fun z => ‖z‖) fin
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  have small (i : ℕ) {w : F} (h : ‖w‖<1) {s : ℝ} (p : 0 < s) (v : ‖W k‖ ≤ s) :
      ‖w*W (i+1)‖ < s := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((top _ ⟨i+1,rfl⟩).trans v) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left p h)
  have m : ‖W k‖ ≤ ‖D‖ := by
    by_contra! bad
    rcases g k with ⟨_,q⟩|⟨_,q⟩
    · have v := small k sa (pos.trans bad) le_rfl
      rw [← q] at v
      exact lt_irrefl _ v
    have v := (norm_add_le_max D _).trans_lt (max_lt bad (small k sb (pos.trans bad) le_rfl))
    rw [← q] at v
    exact lt_irrefl _ v
  have det (i : ℕ) : tag i ↔ ‖W i‖<‖D‖ := by
    rcases g i with ⟨h,q⟩|⟨h,q⟩
    · exact iff_of_true h (q.symm ▸ small i sa pos m)
    have e : ‖W i‖=‖D‖ := norm_left (by
      rw [q,show D-(D+b*W (i+1))= -(b*W (i+1)) by ring,norm_neg]
      exact small i sb pos m)
    exact iff_of_false h (not_lt_of_ge e.ge)
  have next {i k} (q : V i=V k) : (tag i ↔ tag k) ∧ V (i+1)=V (k+1) := by
    have h : tag i ↔ tag k := by rw [det,det]; unfold W; rw [q]
    refine ⟨h,?_⟩
    rcases step i with ⟨p,t⟩|⟨p,t⟩ <;> rcases step k with ⟨w,v⟩|⟨w,v⟩
    · rw [t,v] at q
      exact mul_left_cancel₀ pa (add_left_cancel q)
    · exact (w (h.mp p)).elim
    · exact (p (h.mpr w)).elim
    rw [t,v] at q
    exact mul_left_cancel₀ pb (add_left_cancel q)
  have := f.to_subtype
  obtain ⟨i,k,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨V n,n,rfl⟩ : Set.range V))
  have v (n : ℕ) : V (i+n)=V (k+n) := by
    induction n with
    | zero => exact congrArg Subtype.val h
    | succ n ih => exact (next ih).2
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,k,lt,fun n => (next (v n)).1⟩
  exact ⟨k,i,lt,fun n => (next (v n)).1.symm⟩

def Offset (Q A : Seq) (m i : ℕ) := ∀ t, t ≤ m → Q (m*i+t)=Q (m*i)+A t

def cumul (X Q : Seq) (k : ℕ) := X (Q k)

def Resp (Y X Q : ℕ → F) := ∀ k, Y k=X k-1+X k*Q k*Y (k+1)

theorem normalized {W : ℕ → F} 
    (f : (Set.range W).Finite)
    (h : Trajectory (rate r z) (gap Q) (fun i => z^extra X Q i) W) :
    ∃ Y : ℕ → F, (Set.range Y).Finite ∧ Resp Y
      (fun i => z^extra X Q i) (fun i => rate r z^gap Q i) := by
  let T := rate r z
  refine ⟨fun i => (1-T)*W i-1,?_,fun i => ?_⟩
  · apply (f.image (fun x => (1-T)*x-1)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  dsimp only
  rw [h i]
  have eq : (1-T)*act T (gap Q i) (W (i+1))-1 =
      T^gap Q i*((1-T)*W (i+1)-1) := by
    linear_combination (1-T)*HLScopeTwoAct.diff T (gap Q i) (W (i+1)) 0 -
      HLScopeTwoAct.affine T (gap Q i)
  change (1-T)*(z^extra X Q i*act T (gap Q i) (W (i+1)))-1 =
    z^extra X Q i-1+z^extra X Q i*T^gap Q i*((1-T)*W (i+1)-1)
  linear_combination z^extra X Q i * eq

variable {Y : ℕ → F}

theorem affine (c : Model e P X Q m r U C d j)
    (h : Resp Y (fun i => z^extra X Q i) (fun i => rate r z^gap Q i))
    {i : ℕ} (p : Offset Q A m i) :
    Y (m*i)=part z (rate r z) (cumul X Q) A m+z^C*(rate r z)^A m*Y (m*(i+1)) := by
  have t0 : cumul X Q 0=0 := by
    have t := c.grid 0
    rw [Nat.mul_zero] at t
    unfold cumul
    rw [c.start]
    omega
  have t1 : cumul X Q m=C := by
    have v := c.cycle 0
    change X (Q 0)=0 at t0
    simpa [cumul,t0] using v
  have d (n) (hn : n ≤ m) :
      Y (m*i)=part z (rate r z) (cumul X Q) A n+
        z^cumul X Q n*rate r z^A n*Y (m*i+n) := by
    induction n with
    | zero =>
      have t := p 0 (Nat.zero_le _)
      have : A 0=0 := by rw [Nat.add_zero] at t; omega
      simp [part,this,t0]
    | succ n ih =>
      have y := h (m*i+n)
      dsimp only at y
      have l : cumul X Q (n+1)=cumul X Q n+extra X Q n :=
        (Nat.add_sub_of_le (c.jump n).le).symm
      have v : A (n+1)=A n+gap Q (m*i+n) := by
        have b := p n (by omega)
        have a := p (n+1) hn
        rw [← Nat.add_assoc,c.gap_eq] at a
        omega
      rw [c.repeat_extra] at y
      rw [ih (by omega),y,← Nat.add_assoc (m*i) n 1]
      unfold part
      rw [Finset.sum_range_succ,l,v,pow_add,pow_add]
      ring
  simpa only [Nat.mul_succ,t1] using d m le_rfl

theorem small (h : HLScopeTwoRoot.Unit t z) (sum : U+C=r*d)
    (lt : U < t*d) : ‖z^C*(rate r z)^d‖ < 1 := by
  have e : z^C*rate r z^d=2^d/z^U := by
    have nz := h.nz
    rw [rate,div_pow,← pow_mul,← sum,pow_add]
    field_simp
  rw [e,norm_div,norm_pow,norm_pow,HLScopeTwoRoot.two,← h.eq,← pow_mul]
  exact (div_lt_one (pow_pos (norm_pos_iff.mpr h.nz) _)).mpr (h.inverse lt)

#print axioms binary
#print axioms normalized
#print axioms affine
#print axioms small

end CollatzConjecture.HLScopeTile
