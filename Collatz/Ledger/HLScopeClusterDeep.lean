import Collatz.Ledger.HLScopeClusterCode

/-! # A previous unit root separates both later blocks -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLPriority IsUltrametricDist
open HLScopeTwoRoot (F rate norm_left minus two)
open HLScopeTwoAct (act)
open HLScopeField (Light)

variable {x e P R A : Seq} {r p q j a B : ℕ} {z : F}

def Run (R : Seq) (p i : ℕ) := R (i+1)-(R i+p)

theorem Cluster.run (c : Cluster e P R A r p q j) (i : ℕ) :
    Run R p i=q ∨ Run R p i=q+j := by
  have := c.step i
  unfold Run
  omega

theorem Cluster.eq (c : Cluster e P R A r p q j) (i : ℕ) :
    R (i+1)=R i+p+Run R p i := by
  have := c.step i
  unfold Run
  omega

noncomputable def coeff (A : Seq) (z : F) (t : ℕ) := 2^t/z^(A t)
noncomputable def partialSum (A : Seq) (z : F) (t : ℕ) :=
  ∑ k ∈ Finset.range t, coeff A z k

def Protected (A : Seq) (r p q : ℕ) :=
  ∀ t, 0 < t → t ≤ p → A t*(p+q) ≤ 2*(A p+r*q)*t

theorem coeff_ne (A : Seq) (nz : z≠0) (t : ℕ) : coeff A z t ≠ 0 :=
  div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ nz)

private theorem ratio (h : HLScopeTwoRoot.Unit a z) {t k : ℕ} (b : k < a*t) :
    ‖(2:F)^t/z^k‖ < 1 := by
  rw [norm_div,norm_pow,two,← h.eq,← pow_mul,norm_pow]
  exact (div_lt_one (pow_pos (norm_pos_iff.mpr h.nz) _)).mpr (h.inverse b)

theorem Cluster.single (c : Cluster e P R A r p q j) (b : Protected A r p q)
    (le : A p+r*q ≤ B*(p+q)) (gt : 2*B < a) (h : HLScopeTwoRoot.Unit a z)
    {t : ℕ} (pt : 0 < t) (tp : t ≤ p) : ‖coeff A z t‖ < 1 := by
  apply ratio h
  have pd : 0 < p+q := Nat.add_pos_left c.pp _
  exact Nat.lt_of_mul_lt_mul_right
    (show A t*(p+q)<a*t*(p+q) by
      nlinarith only [b t pt tp, Nat.mul_le_mul_right t le,
        Nat.mul_lt_mul_of_pos_right gt (Nat.mul_pos pt pd)])

theorem Cluster.contract (c : Cluster e P R A r p q j)
    (le : A p+r*q ≤ B*(p+q)) (gt : 2*B < a) (h : HLScopeTwoRoot.Unit a z)
    (i : ℕ) : ‖coeff A z p * rate r z ^ Run R p i‖ < 1 := by
  rw [coeff,rate,div_pow,div_mul_div_comm,← pow_mul,← pow_add,← pow_add]
  refine ratio h ?_
  have v := Nat.mul_le_mul_left r (show Run R p i ≤ 2*q by
    have := c.run i
    have := c.small
    omega)
  have t := Nat.mul_lt_mul_of_pos_right gt (show 0<p+q by have := c.pp; omega)
  have g := Nat.mul_le_mul_left a (show q≤Run R p i by have := c.run i; omega)
  nlinarith only [le,v,t,g,Nat.zero_le (A p)]

noncomputable def anchor (T : F) := (1-T)⁻¹

theorem expanding (h : HLScopeTwoRoot.Unit a z) (lt : a < r) : 1 < ‖rate r z‖ := by
  rw [rate,norm_div,norm_pow,two,← h.eq]
  exact (one_lt_div (pow_pos (norm_pos_iff.mpr h.nz) _)).mpr (h.inverse lt)

theorem anchor_small {T : F} (t : 1 < ‖T‖) : ‖anchor T‖ < 1 := by
  have l : ‖T-1‖=‖T‖ := by
    have q : ‖T-(T-1)‖ < ‖T‖ := by rw [sub_sub_cancel,norm_one]; exact t
    exact norm_left q
  rw [anchor,norm_inv,norm_sub_rev,l]
  exact inv_lt_one_of_one_lt₀ t

theorem anchor_eq {T : F} (t : 1 < ‖T‖) (b : ℕ) (x : F) :
    act T b x=anchor T+T^b*(x-anchor T) := by
  have nz : 1-T≠0 := sub_ne_zero.mpr (fun h => by rw [← h,norm_one] at t; exact lt_irrefl _ t)
  have q : act T b (anchor T)=anchor T := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [HLScopeTwoAct.step,ih,anchor]
      field_simp
      ring
  rw [← HLScopeTwoAct.diff,q]
  ring

noncomputable def shift (A : Seq) (z : F) (p r : ℕ) :=
  partialSum A z p+coeff A z p*anchor (rate r z)-anchor (rate r z)

theorem Cluster.shift_ne (c : Cluster e P R A r p q j) (b : Protected A r p q)
    (le : A p+r*q ≤ B*(p+q)) (gt : 2*B < a) (lt : a < r)
    (h : HLScopeTwoRoot.Unit a z) : shift A z p r ≠ 0 := by
  have f {t : ℕ} (l : 0<t) (v : t≤p) := c.single b le gt h l v
  have m (t : ℕ) (pt : 0<t) (v : t≤p) : ‖partialSum A z t-1‖ < 1 := by
    induction t with
    | zero => omega
    | succ t ih =>
      cases t with
      | zero => simp [partialSum,coeff,c.empty]
      | succ t =>
        rw [partialSum,Finset.sum_range_succ,add_sub_right_comm]
        exact (norm_add_le_max _ _).trans_lt (max_lt (ih (by omega) (by omega))
          (f (by omega) (by omega)))
  have sm := anchor_small (expanding h lt)
  have g : ‖coeff A z p*anchor (rate r z)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) sm.le).trans_lt (f c.pp le_rfl)
  have t : ‖shift A z p r-1‖ < 1 := by
    rw [shift,sub_right_comm,add_sub_right_comm]
    exact (minus _ _).trans_lt (max_lt
      ((norm_add_le_max _ _).trans_lt (max_lt (m p c.pp le_rfl) g)) sm)
  intro zero
  rw [zero,zero_sub,norm_neg,norm_one] at t
  exact lt_irrefl _ t

variable {V Y : ℕ → F}

theorem Cluster.short_eq (c : Cluster e P R A r p q j)
    (v : ∀ i k : ℕ, P (i+1)=P i+k → V i=1+2/z^k*V (i+1))
    (i n : ℕ) (l : n≤p) :
    V (R i)=partialSum A z n+coeff A z n*V (R i+n) := by
  induction n with
  | zero => simp [partialSum,coeff,c.empty]
  | succ n ih =>
    have lt : A n < A (n+1) := by
      have y := c.src.inc (show R i+n<R i+(n+1) by omega)
      rw [c.short i _ (by omega),c.short i _ l] at y
      omega
    obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le lt.le
    have g : P (R i+n+1)=P (R i+n)+k := by
      rw [Nat.add_assoc,c.short i _ l,c.short i _ (by omega),t,Nat.add_assoc]
    have step : coeff A z (n+1)=coeff A z n*(2/z^k) := by
      rw [coeff,coeff,t,pow_succ,pow_add,div_mul_div_comm]
    rw [ih (by omega),v _ _ g,Nat.add_assoc,step]
    unfold partialSum
    rw [Finset.sum_range_succ]
    ring

theorem Cluster.long_eq (c : Cluster e P R A r p q j)
    (v : ∀ i k : ℕ, P (i+1)=P i+k → V i=1+2/z^k*V (i+1))
    (i n : ℕ) (l : R i+p+n ≤ R (i+1)) :
    V (R i+p)=act (rate r z) n (V (R i+p+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g : P (R i+p+n+1)=P (R i+p+n)+r := by
      rw [Nat.add_assoc,c.long i _ l,c.long i _ (by omega),Nat.mul_succ,Nat.add_assoc]
    rw [ih (by omega),← Nat.add_assoc (R i+p) n 1,v _ _ g]
    unfold act
    rw [Function.iterate_succ_apply]
    rfl

theorem Cluster.trajectory (c : Cluster e P R A r p q j) (l : Light (2*z) e)
    (nz : z≠0) (t : 1 < ‖rate r z‖) :
    ∃ Y : ℕ → F, (Set.range Y).Finite ∧ ∀ i,
      Y i=shift A z p r+coeff A z p*rate r z^Run R p i*Y (i+1) := by
  obtain ⟨V,f,v⟩ := values c.src l nz
  refine ⟨fun i => V (R i)-anchor (rate r z),?_,fun i => ?_⟩
  · apply (f.image (fun y => y-anchor (rate r z))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨R i,rfl⟩,rfl⟩
  have b := c.long_eq v i (Run R p i) (c.eq i).ge
  rw [← c.eq i,anchor_eq t] at b
  dsimp only
  rw [c.short_eq v i p le_rfl,b,shift]
  ring

theorem finite_norm {w : F} {D Y : ℕ → F} (f : (Set.range Y).Finite)
    (h : ∀ i, Y i=w+D i*Y (i+1)) (b : ∀ i, ‖D i‖<1) (nz : w ≠ 0)
    (i : ℕ) : ‖Y i‖=‖w‖ := by
  have pos := norm_pos_iff.mpr nz
  obtain ⟨_,⟨k,rfl⟩,m⟩ := Set.exists_max_image _ (fun z => ‖z‖) f
    (show (Set.range Y).Nonempty from ⟨Y 0,0,rfl⟩)
  have a (n : ℕ) {v : ℝ} (p : 0<v) (t : ‖Y k‖≤v) : ‖D n*Y (n+1)‖ < v := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((m _ ⟨n+1,rfl⟩).trans t) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left p (b n))
  have le : ‖Y k‖ ≤ ‖w‖ := by
    by_contra! big
    have g := (norm_add_le_max w _).trans_lt (max_lt big (a k (pos.trans big) le_rfl))
    rw [← h] at g
    exact lt_irrefl _ g
  apply norm_left
  rw [h i,show w-(w+D i*Y (i+1))= -(D i*Y (i+1)) by ring,norm_neg]
  exact a i pos le

theorem sequence {w T M : F} {Y : ℕ → F} {g : Seq}
    (f : (Set.range Y).Finite) (h : ∀ i, Y i=w+M*T^g i*Y (i+1))
    (b : ∀ i, ‖M*T^g i‖<1) (nz : w ≠ 0) (nm : M ≠ 0) (t : 1 < ‖T‖) :
    ∃ i k, i < k ∧ ∀ n, g (i+n)=g (k+n) := by
  have te : T ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans t)
  have v := finite_norm (D:=fun n => M*T^g n) f h b nz
  have next {i k} (a : Y i=Y k) : g i=g k ∧ Y (i+1)=Y (k+1) := by
    rw [h i,h k] at a
    have eq := add_left_cancel a
    have s := congrArg norm eq
    simp only [norm_mul,norm_pow,v] at s
    have r : g i=g k := by
      apply (pow_right_strictMono₀ t).injective
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr nm)
        (mul_right_cancel₀ (norm_ne_zero_iff.mpr nz) s)
    rw [r] at eq
    exact ⟨r,mul_left_cancel₀ (mul_ne_zero nm (pow_ne_zero _ te)) eq⟩
  have := f.to_subtype
  obtain ⟨i,k,d,t⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n => (⟨Y n,n,rfl⟩ : Set.range Y))
  have y (n) : Y (i+n)=Y (k+n) := by
    induction n with
    | zero => exact congrArg Subtype.val t
    | succ n ih => exact (next ih).2
  rcases lt_or_gt_of_ne d with a|a
  · exact ⟨i,k,a,fun n => (next (y n)).1⟩
  exact ⟨k,i,a,fun n => (next (y n)).1.symm⟩

theorem Cluster.replay (c : Cluster e P R A r p q j) {i k : ℕ}
    (h : ∀ n, Run R p (i+n)=Run R p (k+n)) (n : ℕ) :
    P (R i+n)+P (R k)=P (R k+n)+P (R i) := by
  have rep (m : ℕ) : R (i+m)+R k=R (k+m)+R i := by
    induction m with
    | zero => exact Nat.add_comm _ _
    | succ m ih =>
      rw [← Nat.add_assoc i m 1,← Nat.add_assoc k m 1,c.eq,c.eq,h]
      omega
  have st (i : ℕ) : stage R p (p*i)=R i := by simpa using stage_eq R c.pp i
  have t (m : ℕ) : stage R p (p*i+m)+stage R p (p*k)=stage R p (p*k+m)+stage R p (p*i) := by
    obtain ⟨v,a,b,rfl⟩ : ∃ v a, a < p ∧ m=p*v+a :=
      ⟨m/p,m%p,Nat.mod_lt _ c.pp,(Nat.div_add_mod m p).symm⟩
    rw [← Nat.add_assoc,← Nat.add_assoc (p*k) (p*v),← Nat.mul_add,← Nat.mul_add,
      stage_eq R b,stage_eq R b,st,st]
    have := rep v
    omega
  simpa only [st] using c.model.repeat_positions t n

theorem Cluster.separate (c : Cluster e P R A r p q j)
    (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (le : A p+r*q ≤ B*(p+q)) (gt : 2*B < a) (lt : a < r)
    (h : HLScopeTwoRoot.Unit a z) (nz : shift A z p r≠0) : ¬ Light (2*z) e := by
  intro l
  have t := expanding h lt
  obtain ⟨Y,f,v⟩ := c.trajectory l h.nz t
  obtain ⟨i,k,lt,b⟩ := sequence f v (c.contract le gt h) nz (coeff_ne A h.nz p) t
  have eq := c.replay b
  apply (c.src.inc (c.inc lt)).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨m,v,w⟩ := c.src.cover (P (R i)+n)
  have ge : R i ≤ m := by
    by_contra! bad
    have := c.src.inc.monotone (show m+1 ≤ R i by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := eq r
  have h1 := eq (r+1)
  rw [← Nat.add_assoc (R i) r 1,← Nat.add_assoc (R k) r 1] at h1
  by_cases z : P (R i)+n=P (R i+r)
  · rw [z,show P (R k)+n=P (R k+r) by omega,c.src.two,c.src.two]
  rw [c.src.one (R i+r) _ (by omega) w,c.src.one (R k+r) _ (by omega) (by omega)]

theorem Cluster.deep (c : Cluster e P R A r p q j) (b : Protected A r p q) :
    Deep e r (A p+r*q) (p+q) :=
  fun hx u le gt lt h => c.separate hx u le gt lt h (c.shift_ne b le gt lt h)

theorem Cluster.target (c : Cluster e P R A r p q j) (b : Protected A r p q) : Target e :=
  ⟨_,_,_,_,_,c.model.row,c.deep b⟩

#print axioms Cluster.separate
#print axioms Cluster.deep
#print axioms Cluster.target
#print axioms sequence
#print axioms Cluster.contract
#print axioms Cluster.shift_ne
#print axioms Cluster.trajectory

end CollatzConjecture.HLScopeMirror
