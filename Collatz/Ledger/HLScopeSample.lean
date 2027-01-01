import Collatz.Ledger.HLScopePhases
import Collatz.Ledger.HLScopeSeparate

/-!
# A separate renewal decoder for each phase of the spacing sequence

The forcing gᵢ−gᵢ₊₁/z cancels at all ordinary positions. At positions
of 2, its residual is zero except at the selected phase. Successive
returns to this phase admit the real two-contraction decoder.
-/

namespace CollatzConjecture.HLScopePhases

open HLScopeFilter HLPriority HLScopeRange HLScopePeriodic

variable {e P X Q : Seq} {m D H C : ℕ} {z : ℝ} {g W : Data}

def delta (X : Seq) (n : ℕ) := X (n+1)-X n

noncomputable def base (z : ℝ) (H : ℕ) := z^H/2

def Counter (P X : Seq) (z : ℝ) (H : ℕ) (g W : Data) : Prop :=
  ∀ n, W (n+1) = base z H*z^delta X n*W n +
    base z H*(g (P (n+1)+1)-z^delta X n*g (P n+1))

theorem Model.step (c : Model e P X Q m D H C) (n : ℕ) :
    P (n+1)=P n+H+delta X n := by
  have a : X n ≤ X (n+1) := c.mono (by omega)
  rw [c.grid,c.grid,Nat.mul_succ,delta]
  omega

private theorem bridge {L : Data}
    (v : ∀ i, e i=1 → L (i+1)=z*L i) {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k=1) :
    L j=z^(j-i)*L i := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [v j (ones j le (by omega)),ih (fun k h g => ones k h (by omega)),
      show j+1-i=j-i+1 by omega,pow_succ',mul_assoc]

theorem Model.counter (c : Model e P X Q m D H C) (a : 1 < z) (u : Period m g)
    (l : Holds m (2*z) e) :
    ∃ W : Data, (Set.range W).Finite ∧ Counter P X z H g W := by
  have p : 0 < z := zero_lt_one.trans a
  let b (i : ℕ) := g i-g (i+1)/z
  have pb : Period m b := by
    intro i
    unfold b
    rw [u,show i+m+1=i+1+m by omega,u]
  obtain ⟨U,f,t⟩ := l.2 b pb
  let L (i : ℕ) := 2*(U i-g i)
  have one (i : ℕ) (h : e i=1) : L (i+1)=z*L i := by
    have v := t i
    rw [h,pow_one] at v
    unfold b at v
    field_simp at v
    unfold L
    linarith
  have two (n : ℕ) : L (P n+1) = z/2*L (P n)-g (P n+1) := by
    have v := t (P n)
    rw [c.two] at v
    unfold b at v
    field_simp at v
    unfold L
    linarith
  let W (n : ℕ) := (1-base z H)*L (P n+1)+g (P n+1)
  refine ⟨W,?_,fun n => ?_⟩
  · apply (combine f (u.finite c.pm)
      (fun x y => (1-base z H)*(2*(x-y))+y)).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨P i+1,rfl⟩
  have h : P n+1 ≤ P (n+1) := c.strict (Nat.lt_succ_self n)
  have v := bridge one h (fun k w b => c.one n k w b)
  have r := two (n+1)
  have e0 : z/2*z^(P (n+1)-(P n+1))=base z H*z^delta X n := by
    have := c.step n
    have := c.ph
    unfold base
    rw [div_mul_eq_mul_div,← pow_succ',show P (n+1)-(P n+1)+1=H+delta X n by omega,
      pow_add]
    ring
  rw [v,← mul_assoc,e0] at r
  unfold W
  rw [r]
  ring

theorem Model.seam (c : Model e P X Q m D H C) (n : ℕ) :
    X (Q n+1)=X (Q (n+1)) :=
  c.flat n _ (Nat.lt_succ_self _) (c.inc (Nat.lt_succ_self n))

theorem Model.after (c : Model e P X Q m D H C) (j t : ℕ) :
    X (Q (j+m*t)+1)=X (Q (j+1))+C*t := by
  rw [c.seam,show j+m*t+1=j+1+m*t by omega,c.lap]

theorem Model.charge (c : Model e P X Q m D H C) (j : ℕ) (u : Period m g)
    (v : ∀ i, j < i → i ≤ j+m → g (P (Q i)+1)=z^X (Q i)) (t : ℕ) :
    let n := Q (j+m*t)
    g (P (n+1)+1)-z^delta X n*g (P n+1)=z^X (Q (j+1))*(1-z^C) := by
  have p := c.pm
  have r : g (P (Q (j+m*t))+1)=z^X (Q (j+m)) := by
    rw [period_eq u (i:=P (Q (j+m*t))+1) (j:=P (Q (j+m))+1) ?_,v _ (by omega) le_rfl]
    rw [c.residue,c.residue,c.lap,c.cycle]
    rw [show X (Q j)+C*t+1=X (Q j)+1+C*t by omega,
      show X (Q j)+C+1=X (Q j)+1+C by omega]
    simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd c.mc,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left c.mc t)]
  have s : g (P (Q (j+m*t)+1)+1)=z^X (Q (j+1)) := by
    rw [period_eq u (i:=P (Q (j+m*t)+1)+1) (j:=P (Q (j+1))+1) ?_,v _ (by omega) (by omega)]
    rw [c.residue,c.residue,c.after,show X (Q (j+1))+C*t+1=X (Q (j+1))+1+C*t by omega,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left c.mc t)]
    simp
  have eq : delta X (Q (j+m*t))+X (Q (j+m))=X (Q (j+1))+C := by
    have := c.jump j
    rw [delta,c.after,c.lap,c.cycle]
    omega
  dsimp only
  rw [s,r,← pow_add,eq,pow_add]
  ring

theorem Model.interval (c : Model e P X Q m D H C) (j : ℕ) (p : 1 < z)
    (u : Period m g) (v : ∀ i, j < i → i ≤ j+m → g (P (Q i)+1)=z^X (Q i))
    (w : Counter P X z H g W) (t b : ℕ)
    (l : Q (j+m*t)+1 ≤ b) (r : b ≤ Q (j+m*(t+1))) :
    let a := Q (j+m*t)+1
    W b=base z H^(b-a)*z^(X b-X a)*W a := by
  dsimp only
  induction b,l using Nat.le_induction with
  | base => simp
  | succ n l ih =>
    have a := c.arc j u v t n l (by omega)
    have h := c.arc j u v t (n+1) (by omega) r
    have z0 : 0 < z := zero_lt_one.trans p
    have f : g (P (n+1)+1)=z^delta X n*g (P n+1) := by
      apply mul_right_cancel₀ (show z^(C*t)≠0 by positivity)
      rw [h,mul_assoc,a,← pow_add,delta,Nat.sub_add_cancel (c.mono (by omega))]
    have le : X (Q (j+m*t)+1) ≤ X n := c.mono l
    have le' : X n ≤ X (n+1) := c.mono (by omega)
    rw [w,f,sub_self,mul_zero,add_zero,ih (by omega),
      show n+1-(Q (j+m*t)+1)=n-(Q (j+m*t)+1)+1 by omega,pow_succ,
      show X (n+1)-X (Q (j+m*t)+1)=delta X n+(X n-X (Q (j+m*t)+1)) by
        unfold delta; omega,pow_add]
    ring

def FirstStep (Q : Seq) (m D n : ℕ) := Q (n+m)=Q n+D

theorem Model.sample (c : Model e P X Q m D H C) (j : ℕ) (p : 1 < z)
    (l : Holds m (2*z) e) :
    ∃ (Y : Data) (S : ℝ), (Set.range Y).Finite ∧ S ≠ 0 ∧ ∀ t,
      Y (t+1)=base z H^(Q (j+m*t+m)-Q (j+m*t))*z^C*Y t+S := by
  obtain ⟨g,u,v⟩ := c.interpolate z j
  obtain ⟨W,f,w⟩ := c.counter p u l
  let Y (t : ℕ) := W (Q (j+m*t)+1)
  let s := z^X (Q (j+1))*(1-z^C)
  have pos : 0 < z := zero_lt_one.trans p
  have bp : 0 < base z H := by unfold base; positivity
  have ne : s ≠ 0 := mul_ne_zero (pow_ne_zero _ pos.ne')
    (sub_ne_zero.mpr (one_lt_pow₀ p c.pc.ne').ne)
  refine ⟨Y,base z H*s,?_,mul_ne_zero bp.ne' ne,fun t => ?_⟩
  · apply f.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨Q (j+m*i)+1,rfl⟩
  let n := Q (j+m*t)
  let k := Q (j+m*(t+1))
  have eq : j+m*(t+1)=j+m*t+m := by rw [Nat.mul_succ,Nat.add_assoc]
  have a : n+1 ≤ k := by
    have pm := c.pm
    exact c.inc (show j+m*t < j+m*(t+1) by omega)
  have b : W k=base z H^(k-(n+1))*z^(X k-X (n+1))*W (n+1) :=
    c.interval j p u v w t k a le_rfl
  have d : delta X k+(X k-X (n+1))=C := by
    have h0 : X (n+1) ≤ X k := c.mono a
    have h1 : X k ≤ X (k+1) := c.mono (by omega)
    have h2 : X (n+1)=X (Q (j+1))+C*t := c.after j t
    have h3 : X (k+1)=X (Q (j+1))+C*(t+1) := c.after j (t+1)
    rw [Nat.mul_succ] at h3
    unfold delta
    omega
  have b0 : g (P (k+1)+1)-z^delta X k*g (P k+1)=s :=
    c.charge j u v (t+1)
  rw [← eq]
  change W (k+1)=base z H^(k-n)*z^C*W (n+1)+base z H*s
  rw [w,b0,b,show k-n=k-(n+1)+1 by omega,pow_succ,← d,pow_add]
  ring

theorem Model.choices (c : Model e P X Q m D H C) (j : ℕ) (p : 1 < z)
    (cap : z^(width D H C)/2^D + z^(width D H C+H)/2^(D+1) ≤ 1)
    (l : Holds m (2*z) e) :
    ∃ i k : ℕ, i < k ∧ ∀ n, FirstStep Q m D (j+m*(i+n)) ↔ FirstStep Q m D (j+m*(k+n)) := by
  obtain ⟨Y,S,f,s,v⟩ := c.sample j p l
  let a := base z H^D*z^C
  let b := base z H^(D+1)*z^C
  have h : a+b ≤ 1 := by
    have e1 : a=z^(width D H C)/2^D := by
      unfold a base width
      rw [div_pow,← pow_mul,Nat.mul_comm H D,pow_add]
      ring
    have e2 : b=z^(width D H C+H)/2^(D+1) := by
      unfold b base width
      rw [div_pow,← pow_mul,Nat.mul_succ,Nat.mul_comm H D,pow_add,pow_add,pow_add]
      ring
    rwa [e1,e2]
  have zp : 0 < z := zero_lt_one.trans p
  have bp : 0 < base z H := by unfold base; positivity
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have lt : base z H < 1 := by
    by_contra! t
    have v : 1 ≤ a := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ t) (one_le_pow₀ p.le)
    linarith
  have ne : a ≠ b := by
    have t : b=base z H*a := by unfold a b; rw [pow_succ']; ring
    exact (t.trans_lt (mul_lt_of_lt_one_left pa lt)).ne'
  apply HLScopeSeparate.decode (F:=fun y => a*y+S) (G:=fun y => b*y+S)
    (B:=fun n => FirstStep Q m D (j+m*n)) pa pb h
    (fun _ _ => by ring) (fun _ _ => by ring) _ f
  · intro t
    by_cases d : FirstStep Q m D (j+m*t)
    · refine Or.inl ⟨d,?_⟩
      unfold FirstStep at d
      rw [v,d,Nat.add_sub_cancel_left]
    refine Or.inr ⟨d,?_⟩
    rw [v,(c.spans _).resolve_left d,Nat.add_sub_cancel_left]
  intro y g1 g2
  have d : (a-b)*y=0 := by linarith
  have e0 := (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr ne)
  rw [e0,mul_zero,zero_add] at g1
  exact s g1

#print axioms Model.sample
#print axioms Model.choices
#print axioms Model.counter
#print axioms Model.charge
#print axioms Model.interval

end CollatzConjecture.HLScopePhases
