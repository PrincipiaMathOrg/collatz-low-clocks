import Collatz.Ledger.HLScopeWideEvent

/-! # The event recurrence determines the next separation -/

namespace CollatzConjecture.HLScopeWide

open HLScopeFilter HLPriority
open HLScopeField (Light)

variable {x e P X Q : Seq} {m s C d j : ℕ} {z : ℂ} {W : ℕ → ℂ}

theorem Model.near (c : Model e P X Q m s C d j) (a : 2 < ‖z‖^s)
    (f : (Set.range W).Finite) (u : State s X Q z W) (i : ℕ) :
    ‖W i-1‖ ≤ 2/3 := by
  obtain ⟨_,⟨k,rfl⟩,t⟩ := Set.exists_max_image _ (fun v => ‖v-1‖) f
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  apply le_trans (t (W i) ⟨i,rfl⟩)
  have h := t (W (k+1)) ⟨k+1,rfl⟩
  let w := 1/z^extra X Q k
  let p := rate s z
  have eq : W k-1=w*(p^gap Q k*W (k+1)-1) := by
    rw [u k]
    unfold w p
    ring
  have qb : ‖W (k+1)‖ ≤ ‖W k-1‖+1 := by
    calc
      _ = ‖W (k+1)-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖W (k+1)-1‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_one]; gcongr
  have b : ‖W k-1‖ ≤ 1/4*(‖W k-1‖+2) := by
    calc
      _ = ‖w‖ * ‖p^gap Q k*W (k+1)-1‖ := by rw [eq,norm_mul]
      _ ≤ 1/4*(‖p^gap Q k*W (k+1)‖+‖(1:ℂ)‖) :=
        mul_le_mul (quarter a (c.wide k)) (norm_sub_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
        rw [norm_one,norm_mul,norm_pow]
        have v : ‖p‖^gap Q k*‖W (k+1)‖ ≤ ‖W (k+1)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (rate_lt a).le)
        linarith only [v,qb]
  linarith only [b]

theorem separate (h : Good s j z) (a : ∀ i, ‖W i-1‖ ≤ 2/3)
    (i k : ℕ) : W i ≠ rate s z^j*W k := by
  intro eq
  let p := rate s z
  have e : 1-p^j = -(W i-1)+p^j*(W k-1) := by
    rw [eq]
    unfold p
    ring
  apply (not_lt_of_ge _ h.2)
  change ‖1-p^j‖ ≤ 2/3*(1+‖p‖^j)
  rw [e]
  apply le_trans (norm_add_le _ _)
  rw [norm_neg,norm_mul,norm_pow]
  have v := mul_le_mul_of_nonneg_left (a k) (show 0 ≤ ‖p‖^j by positivity)
  linarith only [v,a i]

theorem Model.next (c : Model e P X Q m s C d j) (h : Good s j z)
    (f : (Set.range W).Finite) (u : State s X Q z W)
    {i k : ℕ} (w : W i=W k) (b : extra X Q i=extra X Q k)
    (g : gap Q i=gap Q k ∨ gap Q i=gap Q k+j ∨ gap Q k=gap Q i+j) :
    gap Q i=gap Q k ∧ W (i+1)=W (k+1) := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans (large h.1))
  have pp : rate s z ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero _ nz)
  rw [u i,u k,b] at w
  replace w := add_left_cancel w
  rw [mul_assoc,mul_assoc] at w
  replace w := mul_left_cancel₀ (div_ne_zero one_ne_zero (pow_ne_zero _ nz)) w
  have no := separate h (c.near h.1 f u)
  rcases g with q|q|q
  · rw [q] at w
    exact ⟨q,mul_left_cancel₀ (pow_ne_zero _ pp) w⟩
  · rw [q,pow_add,mul_assoc] at w
    exact (no _ _ (mul_left_cancel₀ (pow_ne_zero _ pp) w.symm)).elim
  rw [q,pow_add,show rate s z^gap Q i*rate s z^j*W (k+1)=
    rate s z^gap Q i*(rate s z^j*W (k+1)) by ring] at w
  exact (no _ _ (mul_left_cancel₀ (pow_ne_zero _ pp) w)).elim

theorem Model.events (c : Model e P X Q m s C d j) (h : Good s j z)
    (f : (Set.range W).Finite) (u : State s X Q z W) :
    ∃ i k : ℕ, i < k ∧ ∀ n, Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i) := by
  let history (i : ℕ) (v : Fin m) : Fin (d+j+1) :=
    ⟨gap Q (m*i+v.val),Nat.lt_succ_of_le (c.small _)⟩
  let state (i : ℕ) : Set.range W × (Fin m → Fin (d+j+1)) :=
    (⟨W (m*i+m),m*i+m,rfl⟩,history i)
  have := f.to_subtype
  obtain ⟨i,k,ne,t⟩ := Finite.exists_ne_map_eq_of_infinite state
  have g (n : ℕ) (p : n < m) : gap Q (m*i+n)=gap Q (m*k+n) :=
    congrArg (fun y : Set.range W × (Fin m → Fin (d+j+1)) => (y.2 ⟨n,p⟩).val) t
  have q (n : ℕ) (p : n ≤ m) : Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i) := by
    induction n with
    | zero => exact Nat.add_comm _ _
    | succ n ih =>
      have := ih (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc (m*k) n 1,c.gap_eq,c.gap_eq,g n (by omega)]
      omega
  have v (n : ℕ) (p : m ≤ n) :
      W (m*i+n)=W (m*k+n) ∧
      ∀ a, a ≤ n → Q (m*i+a)+Q (m*k)=Q (m*k+a)+Q (m*i) := by
    induction n,p using Nat.le_induction with
    | base =>
      exact ⟨congrArg (fun y : Set.range W × (Fin m → Fin (d+j+1)) => y.1.val) t,q⟩
    | succ n le ih =>
      have old := ih.2 (n+1-m) (by have := c.pm; omega)
      have curr := ih.2 n le_rfl
      have y := c.spans (m*i+(n+1-m))
      have y' := c.spans (m*k+(n+1-m))
      rw [show m*i+(n+1-m)+m=m*i+n+1 by omega,c.gap_eq] at y
      rw [show m*k+(n+1-m)+m=m*k+n+1 by omega,c.gap_eq] at y'
      have b : extra X Q (m*i+n)=extra X Q (m*k+n) := by rw [c.repeat_extra,c.repeat_extra]
      obtain ⟨eg,ew⟩ := c.next h f u ih.1 b (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc (m*k) n 1]
      refine ⟨ew,fun a pa => ?_⟩
      rcases pa.eq_or_lt with e'|e'
      · rw [e',← Nat.add_assoc,← Nat.add_assoc (m*k) n 1,c.gap_eq,c.gap_eq,eg]
        omega
      exact ih.2 a (by omega)
  have r (n : ℕ) : Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i) :=
    (v (m+n) (by omega)).2 n (by omega)
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨i,k,a,r⟩
  exact ⟨k,i,a,fun n => (r n).symm⟩

theorem Model.decode (c : Model e P X Q m s C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (h : Good s j z) : ¬ Light (2*z) e := by
  intro l
  obtain ⟨W,f,w⟩ := c.state l (norm_pos_iff.mp (zero_lt_one.trans (large h.1)))
  obtain ⟨i,k,lt,b⟩ := c.events h f w
  let I := Q (m*i)
  let J := Q (m*k)
  have h (n : ℕ) : P (I+n)+P J=P (J+n)+P I := c.repeat_positions b n
  have lt : I < J := c.inc (Nat.mul_lt_mul_of_pos_left lt c.pm)
  apply (c.strict lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,v,w⟩ := c.pulse (P I+n)
  have ge : I ≤ k := by
    by_contra! z
    have := c.strict.monotone (show k+1 ≤ I by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h r
  have h1 := h (r+1)
  rw [← Nat.add_assoc I r 1,← Nat.add_assoc J r 1] at h1
  by_cases z : P I+n=P (I+r)
  · rw [z,show P J+n=P (J+r) by omega,c.two,c.two]
  rw [c.one (I+r) (P I+n) (by omega) w,c.one (J+r) (P J+n) (by omega) (by omega)]

theorem Model.candidate (c : Model e P X Q m s C d j) : Candidate e s C d j where
  ps := c.ps
  pc := by have := c.width; have := c.ps; omega
  pd := c.pd
  pj := c.pj
  width := c.width
  odd := c.odd
  win := c.window
  decode := fun hx u h => c.decode hx u h

open HLRestartPrice HLScopeTerminal

theorem no_model {L : List Test} (h : Compared L x e) (st : Stable L)
    (t : barrier Target ∈ L) (i : ℕ) (c : Model (fun n => e (i+n)) P X Q m s C d j) : False :=
  no_tail h st t i ⟨_,_,_,_,c.candidate⟩

def more (L : List Test) := barrier Target :: L

noncomputable def allTests (L : List Test) := HLScopeHoles.suite (more L)

theorem more_stable {L : List Test} (st : Stable L) : Stable (more L) := by
  intro t m
  rcases List.mem_cons.mp m with rfl|n
  · exact barrier_stable _
  exact st _ n

theorem all_stable {L : List Test} (st : Stable L) : Stable (allTests L) :=
  HLScopeHoles.stable (more_stable st)

theorem mem (L : List Test) : barrier Target ∈ allTests L := by
  simp [allTests,HLScopeHoles.suite,HLScopeHoles.extra,HLScopePhases.suite,HLScopePhases.extra,HLScopeBands.suite,HLScopeBands.extra,
    HLScopeMali.suite,HLScopeMali.extra,more]

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : HLScopeHoles.Remaining (more L) x e
  dichotomy : ∀ i, ¬ Target (fun n => e (i+n))
  spacings : ∀ i P X Q m s C d j, ¬ Model (fun n => e (i+n)) P X Q m s C d j

theorem reduce {L : List Test} (st : Stable L) {n : ℕ}
    (hp : 0 < n) (hu : HasUnboundedOrbit n) : ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := HLScopeHoles.reduce (more_stable st) hp hu
  have t : Compared (allTests L) x e := h.prior.prior.prior.prior.prior.first.compared
  exact ⟨x,e,h,HLScopeWide.no_tail t (all_stable st) (mem L),
    fun i _ _ _ _ _ _ _ _ c => no_model t (all_stable st) (mem L) i c⟩

theorem noDivergentOrbit_iff {L : List Test} (st : Stable L) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (HLScopeHoles.noDivergentOrbit_iff (more_stable st)).mp h ⟨x,e,r.prior⟩
  intro h n hp
  by_contra bad
  exact h (reduce st hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms all_stable
#print axioms reduce
#print axioms noDivergentOrbit_iff
#print axioms Model.decode
#print axioms Model.candidate
#print axioms no_model
#print axioms Model.near
#print axioms Model.next
#print axioms Model.events

end CollatzConjecture.HLScopeWide
