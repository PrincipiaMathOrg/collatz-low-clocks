import Collatz.Ledger.HLScopeMirrorCode

/-! # Finite responses on a reflected jump row -/

namespace CollatzConjecture.HLScopeMirror

open HLScopeFilter HLPriority
open HLScopeWide (Pulse extra gap)
open HLScopeTwoRoot (F rate)
open HLScopeTwoAct (Trajectory act)
open HLScopeField (Light)

variable {x e P X Q : Seq} {m r U C d j : ℕ} {z : F}

theorem values (q : Pulse e P) (h : Light (2*z) e) (nz : z≠0) :
    ∃ V : ℕ → F, (Set.range V).Finite ∧
      ∀ i g : ℕ, P (i+1)=P i+g → V i=1+2/z^g*V (i+1) := by
  have b (n : ℕ) (p : 0 < n) : 2/z*(1/z)^(n-1)=2/z^n := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [Nat.succ_sub_one,div_pow,one_pow,pow_succ]
    field_simp
  obtain ⟨V,f,t⟩ := q.compress (HLScopeHoles.response h nz) (fun g => by
    have v := (div_left_inj₀ nz).mp g
    norm_num at v)
  refine ⟨V,f,fun i g eq => ?_⟩
  have l : P i < P (i+1) := q.inc (Nat.lt_succ_self i)
  rw [eq] at l
  rw [← b g (by omega)]
  exact t _ _ eq


theorem Model.short (c : Model e P X Q m r U C d j) (i : ℕ) :
    ∃ b, b + extra X Q i=r ∧ P (Q i+1)=P (Q i)+b := by
  have l := c.grid (Q i+1)
  have a := c.grid (Q i)
  rw [Nat.mul_succ,c.flat i _ (by omega) (c.inc (Nat.lt_succ_self _))] at l
  have t : P (Q i)<P (Q i+1) := c.src.inc (Nat.lt_succ_self _)
  have q := c.jump i
  unfold extra
  exact ⟨P (Q i+1)-P (Q i),by omega,by omega⟩

theorem Model.long (c : Model e P X Q m r U C d j) {i n : ℕ}
    (a : Q i < n) (b : n < Q (i+1)) : P (n+1)=P n+r := by
  have p := c.grid n
  have q := c.grid (n+1)
  rw [c.flat i _ a b.le] at p
  rw [c.flat i _ (by omega) b,Nat.mul_succ] at q
  omega

theorem Model.state (c : Model e P X Q m r U C d j)
    (l : Light (2*z) e) (nz : z≠0) :
    ∃ W : ℕ → F, (Set.range W).Finite ∧
      Trajectory (rate r z) (gap Q) (fun i => z^extra X Q i) W := by
  obtain ⟨V,f,t⟩ := values c.src l nz
  let p := rate r z
  have np : p ≠ 0 := div_ne_zero two_ne_zero (pow_ne_zero _ nz)
  have rep (i k : ℕ) (a : Q i+1+k ≤ Q (i+1)) :
      V (Q i+1)=act p k (V (Q i+1+k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (by omega),← Nat.add_assoc (Q i+1) k 1,
        t _ r (c.long (i:=i) (by omega) (by omega))]
      unfold act
      rw [Function.iterate_succ_apply]
      rfl
  refine ⟨fun i => (V (Q i)-1)/p,?_,fun i => ?_⟩
  · apply (f.image (fun y => (y-1)/p)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨Q i,rfl⟩,rfl⟩
  obtain ⟨b,w,h⟩ := c.short i
  have q : V (Q i)=1+p*z^extra X Q i*V (Q i+1) := by
    rw [t _ _ h]
    unfold p rate
    rw [← w,pow_add]
    field_simp
  have hq := c.gap_eq i
  have t0 : Q i < Q (i+1) := c.inc (Nat.lt_succ_self i)
  have v := rep i (gap Q i-1) (by omega)
  rw [show Q i+1+(gap Q i-1)=Q (i+1) by omega] at v
  let Z := (V (Q (i+1))-1)/p
  have f0 : V (Q (i+1))=act p 1 Z := by
    change V (Q (i+1))=1+p*((V (Q (i+1))-1)/p)
    field_simp
    ring
  have step : V (Q i+1)=act p (gap Q i) Z := by
    rw [v,f0,← HLScopeTwoAct.add,show gap Q i-1+1=gap Q i by omega]
  change (V (Q i)-1)/p=z^extra X Q i*act p (gap Q i) Z
  rw [q,step]
  field_simp
  ring

theorem Model.repeat_gap (c : Model e P X Q m r U C d j) (k n : ℕ) :
    Nat.ModEq j (gap Q (m*k+n)) (gap Q n) := by
  have step (i : ℕ) : Nat.ModEq j (gap Q (i+m)) (gap Q i) := by
    have t := c.spans i
    have v := c.spans (i+1)
    rw [show i+1+m=i+m+1 by omega,c.gap_eq,c.gap_eq] at v
    have : gap Q (i+m)=gap Q i ∨ gap Q (i+m)=gap Q i+j ∨ gap Q i=gap Q (i+m)+j := by
      omega
    rcases this with a|a|a
    · rw [a]
    · unfold Nat.ModEq
      rw [a,Nat.add_mod_right]
    unfold Nat.ModEq
    rw [a,Nat.add_mod_right]
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ,show m*k+m+n=m*k+n+m by omega]
    exact (step _).trans ih

variable {W : ℕ → F}

theorem Model.events (c : Model e P X Q m r U C d j) (h : Good r j z)
    (f : (Set.range W).Finite) (u : Trajectory (rate r z) (gap Q) (fun i => z^extra X Q i) W) :
    ∃ i k : ℕ, i < k ∧ ∀ n, Q (m*i+n)+Q (m*k)=Q (m*k+n)+Q (m*i) := by
  let history (i : ℕ) (v : Fin m) : Fin (d+j+1) :=
    ⟨gap Q (m*i+v.val),Nat.lt_succ_of_le (c.dist _)⟩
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
      have b (a : ℕ) : z^extra X Q (m*i+n+a)=z^extra X Q (m*k+n+a) := by
        rw [Nat.add_assoc,Nat.add_assoc,c.repeat_extra,c.repeat_extra]
      have g (a : ℕ) : Nat.ModEq j (gap Q (m*i+n+a)) (gap Q (m*k+n+a)) := by
        rw [Nat.add_assoc,Nat.add_assoc]
        exact (c.repeat_gap i _).trans (c.repeat_gap k _).symm
      have sm (a : ℕ) : ‖z^extra X Q a‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) h.1.sm (c.pos a).ne'
      obtain ⟨eg,ew⟩ := u.next h.1.rate sm (fun a => pow_ne_zero _ h.1.nz) f
        (HLScopeTwoAct.positive c.pj h.2) b g (by omega) ih.1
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

theorem Model.decode (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (h : Good r j z) : ¬ Light (2*z) e := by
  intro l
  obtain ⟨W,f,w⟩ := c.state l h.1.nz
  obtain ⟨i,k,lt,b⟩ := c.events h f w
  let I := Q (m*i)
  let J := Q (m*k)
  have h (n : ℕ) : P (I+n)+P J=P (J+n)+P I := c.repeat_positions b n
  have lt : I < J := c.inc (Nat.mul_lt_mul_of_pos_left lt c.pm)
  apply (c.src.inc lt).ne
  apply HLScopeLift.distinct hx u
  intro n
  obtain ⟨k,v,w⟩ := c.src.cover (P I+n)
  have ge : I ≤ k := by
    by_contra! z
    have := c.src.inc.monotone (show k+1 ≤ I by omega)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  have h0 := h r
  have h1 := h (r+1)
  rw [← Nat.add_assoc I r 1,← Nat.add_assoc J r 1] at h1
  by_cases z : P I+n=P (I+r)
  · rw [z,show P J+n=P (J+r) by omega,c.src.two,c.src.two]
  rw [c.src.one (I+r) (P I+n) (by omega) w,c.src.one (J+r) (P J+n) (by omega) (by omega)]

theorem Model.row (c : Model e P X Q m r U C d j) : Row e r U C d j where
  pr := c.pr
  pu := c.pu
  pc := c.pc
  pj := c.pj
  small := c.small
  grid := c.size
  win := c.win
  unit := fun hx u t => c.decode hx u t

theorem Model.compact (c : Model e P X Q m r U C d j) (small : r*d ≤ 2*U) : Target e :=
  ⟨_,_,_,_,_,c.row,HLScopeMirror.compact (c.pj.trans_le c.small) small⟩

#print axioms Model.state
#print axioms Model.events
#print axioms Model.decode
#print axioms Model.row
#print axioms Model.compact

end CollatzConjecture.HLScopeMirror
