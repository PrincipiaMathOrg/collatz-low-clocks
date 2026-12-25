import Collatz.Community.Ledger.CofactorLowRelayNow

namespace CollatzConjecture.CofactorTerminalPaymentNow
open Function TriplingNineStackedThree
open UniversalIntegerRelay (A F W)
open CofactorIntegerRelayNow (M C tower)
open CofactorLowRelayNow (floor floor_le tail exact_price)
open PureIntegerRelayTail (a B parent_fee)
open private power_split sameLabel from Collatz.Community.Ledger.PureIntegerRelayTail
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private theorem phases (n : ℕ) : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega

theorem cost_value : EvenCoverActualParent.cost=144861005349740271207513956810752000 := by decide +kernel

theorem defect_bounds (n : ℕ) : 12<F n ∧ F n≤2741 := by
  rcases phases n with ph|ph|ph|ph|ph|ph <;> simp [F,ph]

theorem coef_bounds (n : ℕ) : 3072≤A n ∧ A n≤2^20 := by
  rcases phases n with ph|ph|ph|ph|ph|ph <;> simp [A,ph] <;> decide

/-- Relative fee comparison needs no particular terminal trajectory. -/
theorem terminal_fee (c s h j : ℕ) (hc : 0<c) (hj : 1≤j) (hij : j≤h)
    (margin : EvenCoverActualParent.cost≤81000*A (h+s)*2^(h-j)) :
    EvenCoverActualParent.cost*M c j≤81000*(A (h+s)*(c*2^h)-F (h+s)) := by
  let n := c*2^j
  let l := A (h+s)*(c*2^h)
  let f := F (h+s)
  let k := EvenCoverActualParent.cost
  have nn : 1≤n := by
    dsimp [n]
    exact Nat.mul_pos hc (Nat.two_pow_pos _)
  have pw : c*2^h=n*2^(h-j) := by
    rw [power_split hij]
    dsimp [n]
    ring
  have lm : k*n≤81000*l := calc
    _ ≤ (81000*A (h+s)*2^(h-j))*n := Nat.mul_le_mul_right n margin
    _ = _ := by dsimp [l];rw [pw];ring
  have df : 81000*f≤k := by
    have := (defect_bounds (h+s)).2
    dsimp [f,k]
    rw [cost_value]
    omega
  have ell : f≤l := by
    have p : k≤81000*l := by
      have e' : k≤k*n := by simpa only [mul_one] using Nat.mul_le_mul_left k nn
      exact e'.trans lm
    omega
  have nsub : k*(n-1)+k=k*n := calc
    _ = k*(n-1)+k*1 := by simp
    _ = k*((n-1)+1) := by rw [Nat.mul_add]
    _ = _ := by rw [Nat.sub_add_cancel nn]
  have lsub : 81000*(l-f)+81000*f=81000*l := by
    rw [←Nat.mul_add,Nat.sub_add_cancel ell]
  change k*(n-1)≤81000*(l-f)
  omega

theorem margin91 (c s h j : ℕ) (gap : 91≤h-j) :
    EvenCoverActualParent.cost≤81000*A (h+s)*2^(h-j) := by
  have b : EvenCoverActualParent.cost≤81000*A (h+s)*2^91 := by
    rw [cost_value]
    rcases phases (h+s) with ph|ph|ph|ph|ph|ph <;>
      simp only [A,ph] <;> decide +kernel
  exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) gap))

theorem margin84 (s h j : ℕ) (gap : 84≤h-j)
    (ph : 1≤(h+s)%6 ∧ (h+s)%6≤4) :
    EvenCoverActualParent.cost≤81000*A (h+s)*2^(h-j) := by
  have b : EvenCoverActualParent.cost≤81000*A (h+s)*2^84 := by
    rw [cost_value]
    rcases phases (h+s) with p|p|p|p|p|p
    · omega
    · simp only [A,p];decide +kernel
    · simp only [A,p];decide +kernel
    · simp only [A,p];decide +kernel
    · simp only [A,p];decide +kernel
    · omega
  exact b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) gap))

/-- Reusable endpoint closure: any certified relay, and its actual terminal
within the original X budget. No finite orbit convergence assumptions. -/
theorem terminal_label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c h j : ℕ) (hc : 0<c) (hj : 1≤j)
    (edge : P (M c h) ↔ P (M c j))
    (cash : EvenCoverActualParent.cost*M c j≤W X) :
    P (c*3^h-1) ↔ P 1 := by
  have pp : 2≤(2:ℕ)^j := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) hj)
  have nm := Nat.mul_le_mul_right ((2:ℕ)^j) (show 1≤c by omega)
  simp only [one_mul] at nm
  have mp : 0<M c j := by unfold M;omega
  exact (sameLabel inv (j:=0) (b:=c*3^h-1) (tower c h hc)).symm.trans
    (edge.trans (EvenCoverActualParent.small_label inv below mp cash))

/-- Checked low baseline33. The exact gap is a multiple of 7,
so 117 suffices uniformly. -/
theorem paid_high {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hc : 0<c) (phase : c%9=(2:ℕ)^s%9)
    (high : 117≤h ∨ (110≤h ∧ 1≤(h+s)%6 ∧ (h+s)%6≤4))
    (paid : W (C c s h)<W X) :
    P (c*3^h-1) ↔ P 1 := by
  have hh : 33≤h := by rcases high with x|x <;> omega
  obtain ⟨j,jl,ju,jm,edge⟩ := tail inv below c s h hc (by omega) phase (fun _ => paid)
  have margin : EvenCoverActualParent.cost≤81000*A (h+s)*2^(h-j) := by
    rcases high with hi|⟨hi,pl,pu⟩
    · exact margin91 c s h j (by omega)
    · exact margin84 s h j (by omega) ⟨pl,pu⟩
  have fee := terminal_fee c s h j hc (by omega) (by omega) margin
  rw [←exact_price c s h (by have := floor_le (h+s);omega) phase] at fee
  exact terminal_label inv below c h j hc (by omega) edge (fee.trans paid.le)

theorem paid_absolute {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (c s h : ℕ) (hc : 0<c) (phase : c%9=(2:ℕ)^s%9) (hh : 33≤h)
    (paid : W (C c s h)<W X)
    (terminal : ∀ j, 26≤j → j≤32 → j%7=h%7 →
      EvenCoverActualParent.cost*M c j≤W X) : P (c*3^h-1) ↔ P 1 := by
  obtain ⟨j,jl,ju,jm,edge⟩ := tail inv below c s h hc (by omega) phase (fun _ => paid)
  exact terminal_label inv below c h j hc (by omega) edge (terminal j jl ju jm)

/-- An arbitrary cofactor can be obtained from an actual endpoint by
moving the whole dyadic/ternary part of y+1 into a tower. -/
theorem smooth_tower (y c u v : ℕ) (hc : 0<c) (shape : y+1=c*2^u*3^v) :
    shortcutStep^[u] y=c*3^(u+v)-1 := by
  have cc : 0<c*3^v := Nat.mul_pos hc (by positivity)
  have e : y=M (c*3^v) u := by
    unfold M
    have z : c*3^v*2^u=y+1 := by rw [shape];ring
    omega
  rw [e,tower _ _ cc,pow_add]
  rw [show c*3^v*3^u=c*(3^u*3^v) by ring]

theorem pure_cash (c s h t : ℕ)
    (price : W (C c s h)=81000*(A (h+s)*(c*2^h)-F (h+s)))
    (budget : A (h+s)*(c*2^h)≤2^a t) : W (C c s h)<W (B t) := by
  rw [price]
  change _ < EvenCoverActualParent.W (B t)
  rw [parent_fee]
  have d := (defect_bounds (h+s)).1
  have big : 12<(2:ℕ)^a t := by
    have pp : (2:ℕ)^4≤2^a t :=
      Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    omega
  unfold B
  omega

theorem smooth_pure {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (t y c s u v : ℕ) (below : TriplingAgreementBelowWith W P (B t))
    (hc : 0<c) (phase : c%9=(2:ℕ)^s%9) (shape : y+1=c*2^u*3^v)
    (hi : 117≤u+v ∨ (110≤u+v ∧ 1≤(u+v+s)%6 ∧ (u+v+s)%6≤4))
    (budget : 2^(20+v)*(y+1)≤2^a t*3^v) :
    P y ↔ P 1 := by
  have hh : 33≤u+v := by rcases hi with x|x <;> omega
  have b0 : 2^20*(c*2^(u+v))≤2^a t := by
    have m : (2:ℕ)^20*(c*2^(u+v))*3^v=2^(20+v)*(y+1) := by
      rw [shape,pow_add,pow_add]
      ring
    rw [←m] at budget
    by_contra! bad
    exact (not_lt_of_ge budget) (Nat.mul_lt_mul_of_pos_right bad (by positivity))
  have cash := pure_cash c s (u+v) t (exact_price c s (u+v) (by have := floor_le (u+v+s);omega) phase)
    ((Nat.mul_le_mul_right _ (coef_bounds (u+v+s)).2).trans b0)
  exact (sameLabel inv (j:=0) (b:=c*3^(u+v)-1) (smooth_tower y c u v hc shape)).trans
    (paid_high inv below c s (u+v) hc phase hi cash)

/-- A terminal at the low height can instead be purchased absolutely. -/
theorem absolute_cash (c j t : ℕ) (hc : 0<c)
    (budget : c*2^(j+101)≤2^a t) :
    EvenCoverActualParent.cost*M c j≤W (B t) := by
  let n := c*2^j
  have hn : 1≤n := by dsimp [n];exact Nat.mul_pos hc (Nat.two_pow_pos _)
  have k : EvenCoverActualParent.cost≤81000*(2:ℕ)^101 := by rw [cost_value];decide +kernel
  have h : EvenCoverActualParent.cost*n≤81000*2^a t := calc
    _ ≤ (81000*2^101)*n := Nat.mul_le_mul_right _ k
    _ = 81000*(c*2^(j+101)) := by rw [pow_add];dsimp [n];ring
    _ ≤ _ := Nat.mul_le_mul_left _ budget
  have eq : EvenCoverActualParent.cost*(n-1)+EvenCoverActualParent.cost=
      EvenCoverActualParent.cost*n := calc
    _ = EvenCoverActualParent.cost*(n-1)+EvenCoverActualParent.cost*1 := by simp
    _ = EvenCoverActualParent.cost*((n-1)+1) := by rw [Nat.mul_add]
    _ = _ := by rw [Nat.sub_add_cancel hn]
  change _ ≤ EvenCoverActualParent.W (B t)
  rw [parent_fee]
  change EvenCoverActualParent.cost*(n-1)≤81000*(2^a t-12)
  have room : 12≤(2:ℕ)^a t := by
    have p : (2:ℕ)^4≤2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    omega
  rw [cost_value] at h eq ⊢
  omega

theorem smooth_pure_absolute {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (t y c s u v : ℕ) (below : TriplingAgreementBelowWith W P (B t))
    (hc : 0<c) (phase : c%9=(2:ℕ)^s%9) (shape : y+1=c*2^u*3^v)
    (hh : 33≤u+v) (budget : A (u+v+s)*(c*2^(u+v))≤2^a t)
    (terminal : ∀ j, 26≤j → j≤32 → j%7=(u+v)%7 →
      c*2^(j+101)≤2^a t) : P y ↔ P 1 := by
  have cash := pure_cash c s (u+v) t
    (exact_price c s (u+v) (by have := floor_le (u+v+s);omega) phase) budget
  exact (sameLabel inv (j:=0) (b:=c*3^(u+v)-1) (smooth_tower y c u v hc shape)).trans
    (paid_absolute inv below c s (u+v) hc phase hh cash
      (fun j jl ju jm => absolute_cash c j t hc (terminal j jl ju jm)))

#print axioms cost_value
#print axioms terminal_fee
#print axioms margin91
#print axioms margin84
#print axioms terminal_label
#print axioms paid_high
#print axioms paid_absolute
#print axioms smooth_tower
#print axioms pure_cash
#print axioms smooth_pure
#print axioms absolute_cash
#print axioms smooth_pure_absolute
end CollatzConjecture.CofactorTerminalPaymentNow
