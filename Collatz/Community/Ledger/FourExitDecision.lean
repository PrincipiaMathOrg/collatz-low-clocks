import Collatz.Community.Ledger.ExitThreshold
import Collatz.Community.Ledger.FiveHalvingBarrier

/- Two isolated halvings followed by an arbitrary odd run and the
   first adjacent pair. Exact decision for the entire odd-step budget. -/
namespace CollatzConjecture.FourExitDecision
open Function FirstForkClock DoubleExitBarrier TwoHalvingBarrier ExitThreshold
set_option autoImplicit false
set_option maxHeartbeats 2300000

private theorem window {n k f U b v z X : ℕ} (hn : 15≤n) (hn3 : 3 ∣ n)
    (hfk : f=k+2) (hc : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Exit U b v z X) (hbig : 2*n≤U) :
    ReservedWindow.Window n (k+b) b v (2*z) := by
  have h4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hsafe
  have hp := ThreeHalvingBarrier.cap (by omega : 9≤n) (by omega : f ≤ shortcutOddCount f n+3) hsafe
  rw [hu,hc,show f-k=2 by omega,show ThreeHalvingBarrier.allowance 2=1341 by rfl] at hp
  have hk : 5≤k := by
    have hh := (Nat.mul_le_mul_left 729 (Nat.mul_le_mul_left (2^f)
      (show 2*n+1 ≤ U+1 by omega))).trans hp
    rw [hfk] at hh
    by_contra! h
    interval_cases k <;> norm_num at hh <;> omega
  have hs := FourHalvingBarrier.strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt,hc,hu] at hs
  have heq : 2^(k+b+3)*(2*z+1) = 3^b*(2^f*(U+1)) := by
    rw [w.parent,w.start,show k+b+3=f+(b+1) by omega,pow_add (2:ℕ) f]
    ring
  have lo : 3^k*(n+1)<2^f*(U+1) := by linarith only [hs,Nat.zero_le (2^f)]
  have hi : 3*(2^f*(U+1)) ≤ 3^k*(3*n+10) := by linarith only [hp,Nat.zero_le (3^k)]
  have hun := w.start
  rw [pow_succ',mul_assoc] at hun
  refine ⟨?_,?_,w.parent,(unit w).1,by omega,by omega,h4,
    FiveHalvingBarrier.early (by omega : 4≤f) hsafe,?_,hn3,hn⟩
  · rw [heq,add_comm k b,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lo (by positivity)
  · rw [heq,add_comm k b,pow_add,mul_assoc,mul_left_comm 3 (3^b)]
    exact Nat.mul_le_mul_left _ hi
  · rw [Nat.add_sub_cancel,←hc]
    exact SeparatedRuns.short (by omega) hsep

/-- The prefix to U has two separated halvings, followed by b+1 odds
    and two more halvings. All times on the competing path are allowed.
    The start U of the odd run is immediately after an isolated halving. -/
theorem classified {n K f U b v z X : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+2) (hu : shortcutStep^[f] n=U) (w : Exit U b v z X)
    (hsep : Separated (f+(b+2)) n)
    (hsafe : ∀ i, 0 < i → i ≤ f+(b+3) → n<shortcutStep^[i] n) :
    Within n K (f+(b+3)) ↔ z<n ∨ U<2*n := by
  obtain ⟨h2,h3,hc2,hc3⟩ := ExitThreshold.original w
  have hX2 : shortcutStep^[f+(b+2)] n=2*X := by rw [add_comm,iterate_add_apply,hu,h2]
  have hX : shortcutStep^[f+(b+3)] n=X := by rw [add_comm,iterate_add_apply,hu,h3]
  have hC2 : shortcutOddCount (f+(b+2)) n=shortcutOddCount f n+(b+1) := by
    rw [shortcutOddCount_iterate_add,hu,hc2]
  have hC : shortcutOddCount (f+(b+3)) n=shortcutOddCount f n+(b+1) := by
    rw [shortcutOddCount_iterate_add,hu,hc3]
  have hlt : n<X := by rw [←hX];exact hsafe _ (by omega) le_rfl
  have ht := w.target
  have hz3 := (unit w).2.1
  unfold Within
  rw [hX,hC]
  constructor
  · rintro ⟨m,j,hm,hmn,hs,hq⟩
    by_contra! h
    have h3d := (dvd_pow_self 3 hk.ne').trans hd
    have hn3 : 3 ∣ n := by omega
    have hsafe' : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n :=
      fun i a d => hsafe i a (by omega)
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hsafe'
    obtain ⟨i,rfl,hp⟩ := peel hs (by omega)
    rw [shortcutOddCount_succ_last] at hq
    rcases hp with he|he
    · have := ThreeHalvingBarrier.all_visits hn hk hd (by omega) hsep
        (fun i a d => hsafe i a (by omega)) hm hmn (he.trans hX2.symm)
      omega
    · have hz : shortcutStep^[i] m=z := by omega
      obtain ⟨l,rfl,hl⟩ := peel hz (by omega)
      have h2z : shortcutStep^[l] m=2*z := by omega
      have hw := window (by omega : 15≤n) hn3 hc rfl hu (fun i a => hsep i (by omega)) hsafe' w h.2
      have := ReservedWindow.projection hw hd hmn h2z
      rw [shortcutOddCount_succ_last] at hq
      omega
  · intro h
    obtain ⟨m,j,hm,hmn,hs,_,hq⟩ := visitor w h
    exact ⟨m,j,hm,hmn,hs,by omega⟩

/-- Each positive case gives the actual descent predicate of the project.
    Here the prefix before U is completely arbitrary. -/
theorem smaller {n f U b v z X : ℕ} (hu : shortcutStep^[f] n=U)
    (w : Exit U b v z X) (h : z<n ∨ U<2*n) : MeetsSmaller n := by
  obtain ⟨m,j,hm,hmn,hs,_,_⟩ := visitor w h
  have hx : shortcutStep^[b+3+f] n=X := by
    rw [iterate_add_apply,hu,(ExitThreshold.original w).2.1]
  by_contra hno
  exact not_le_of_gt hmn (CommonContinuation.Linked.floor ⟨hm,b+3+f,j,hx.trans hs.symm⟩ hno)

private theorem exp_le {k t : ℕ} (h : k≤t) : 3^k*2^t ≤ 3^t*2^k := by
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [pow_succ,pow_succ 3];linarith only [ih,Nat.zero_le (3^k*2^t)]

/-- Eliminate both intermediate heights. If k odd steps have
    elapsed at the second halving, the answer is exactly k≤5 or k+b≤6. -/
theorem counts {n f U b v z X : ℕ} (hn : 15≤n) (ht : 3 ∣ n)
    (hfk : f=shortcutOddCount f n+2) (hu : shortcutStep^[f] n=U)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Exit U b v z X) :
    (z<n ∨ U<2*n) ↔ shortcutOddCount f n≤5 ∨ shortcutOddCount f n+b≤6 := by
  let k := shortcutOddCount f n
  have h4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hsafe
  have hn' : 27≤n := by
    by_contra! h
    have hn15 : n=15 := by omega
    have hf : 6≤f := by
      by_contra! h'
      apply SeparatedRuns.short (by omega : shortcutOddCount f n+2≤f) hsep
      exact (pow_dvd_pow 2 (by omega : shortcutOddCount f n≤4)).trans
        (by rw [hn15];decide)
    have ha := hsep 4 hf
    rw [hn15] at ha
    exact (by decide : ¬ (shortcutStep^[4] 15%2=0 → shortcutStep^[4+1] 15%2=1)) ha
  have hp := ThreeHalvingBarrier.cap (by omega : 9≤n) (by omega : f ≤ shortcutOddCount f n+3) hsafe
  have hl := (shortcutIterate_add_one_bounds f n).1
  rw [hu,show f-shortcutOddCount f n=2 by omega,show ThreeHalvingBarrier.allowance 2=1341 by rfl] at hp
  rw [hu,shortcutSlope_eq_three_pow] at hl
  change 729*(2^f*(U+1)) ≤ 3^k*(729*n+1341) at hp
  change 3^k*(n+1) ≤ 2^f*(U+1) at hl
  change f=k+2 at hfk
  have heq : 2^(k+b+3)*(2*z+1) = 3^b*(2^f*(U+1)) := by
    rw [w.parent,w.start,show k+b+3=f+(b+1) by omega,pow_add (2:ℕ) f];ring
  have lz : 3^(k+b)*(n+1) ≤ 2^(k+b+3)*(2*z+1) := by
    rw [heq,add_comm k b,pow_add,mul_assoc];exact Nat.mul_le_mul_left _ hl
  have hz : 2^(k+b+3)*(2*z+1) ≤ 3^(k+b)*(n+2) := by
    rw [heq,add_comm k b,pow_add,mul_assoc]
    apply Nat.mul_le_mul_left
    linarith only [hp,Nat.zero_le (3^k)]
  change _ ↔ k≤5 ∨ k+b≤6
  rw [hfk,pow_add (2:ℕ) k 2] at hl hp
  rw [pow_add (2:ℕ) (k+b)] at lz hz
  constructor
  · rintro (h|h)
    · right
      by_contra! h'
      have h3 := Nat.mul_le_mul_right (n+1) (exp_le (show 7≤k+b by omega))
      have h2 := Nat.mul_le_mul_left (2^(k+b)) (show 2*z+1≤2*(n+1) by omega)
      linarith only [lz,h3,h2,show 0<2^(k+b)*(n+1) by positivity]
    · left
      by_contra! h'
      have h3 := Nat.mul_le_mul_right (n+1) (exp_le (show 6≤k by omega))
      have h2 := Nat.mul_le_mul_left (2^k) (show U+1≤2*(n+1) by omega)
      linarith only [hl,h3,h2,show 0<2^k*(n+1) by positivity]
  · rintro (h|h)
    · right
      have h3 := Nat.mul_le_mul_right (729*n+1341) (exp_le h)
      by_contra! hh
      have h2 := Nat.mul_lt_mul_of_pos_left (show 243*(729*n+1341)<32*729*4*(U+1) by omega)
        (by positivity : 0<2^k)
      linarith only [hp,h3,h2]
    · left
      have h3 := Nat.mul_le_mul_right (n+2) (exp_le h)
      by_contra! hh
      have h2 := Nat.mul_lt_mul_of_pos_left (show 729*(n+2)<64*8*(2*z+1) by omega)
        (by positivity : 0<2^(k+b))
      linarith only [hz,h3,h2]

/-- After four even steps, a further odd step out of residue 2
    preserves the answer even if the original halvings were adjacent. -/
theorem persist {n K f : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+4) (hr : shortcutStep^[f] n%3=2)
    (ho : shortcutStep^[f] n%2=1) (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n) :
    Within n K (f+1) ↔ Within n K f := by
  refine ⟨?_,fun h => carry h 1⟩
  rintro ⟨m,j,hm,hmn,hs,hq⟩
  have hx : 2*shortcutStep^[f+1] n=3*shortcutStep^[f] n+1 := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hh := hsafe _ (by omega) le_rfl
  obtain ⟨l,rfl,hp⟩ := peel hs (by omega)
  rcases hp with he|he
  · obtain ⟨i,rfl,hi⟩ := peel he (by omega)
    have h4 : shortcutStep^[i] m=4*shortcutStep^[f+1] n := by omega
    have hd3 := (dvd_pow_self 3 hk.ne').trans hd
    have hn3 : 3 ∣ n := by omega
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    let k := shortcutOddCount (f+1) n
    have hcf : k=shortcutOddCount f n+1 := by unfold k;rw [shortcutOddCount_succ_last,ho]
    have ht := SeparatedRuns.prior (f:=f) hn9 (by omega) (fun i a d => hsafe i a (by omega))
    have hlow := FourHalvingBarrier.strict_slack f n (by omega)
    rw [Nat.lt_sub_iff_add_lt] at hlow
    have hhigh := FourHalvingBarrier.cap hn9 (by omega : f+1 ≤ shortcutOddCount (f+1) n+4) hsafe
    have hpow : 2^f=2^(k+2)*2 := by rw [←pow_succ,show k+2+1=f by omega]
    have lo : 3^k*(n+1)<2^(k+2)*(4*shortcutStep^[f+1] n+1) := by
      have hx' := congrArg (fun t => 2^f*t) hx
      have hp3 : 3^k=3*3^shortcutOddCount f n := by rw [hcf,pow_succ']
      rw [hp3]
      rw [hpow] at hx' hlow
      linarith only [hx',hlow]
    have hu : 2^(k+2)*(4*shortcutStep^[f+1] n+1) ≤ 3^k*(n+4) := by
      change 3*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(3*n+8) at hhigh
      rw [pow_succ (2:ℕ) f,hpow] at hhigh
      linarith only [hhigh,Nat.zero_le (2^(k+2)),Nat.zero_le (3^k)]
    have h₀ := WideVisitorCut.projection (k:=k) (b:=1) (v:=2*shortcutStep^[f] n+1)
      (by omega) hn hn4 hn3 hd (by rw [pow_one];omega)
      (by rw [show (2:ℕ)^(1+1)=4 by rfl];omega) lo hu hmn h4
    rw [shortcutOddCount_succ_last (i+1),shortcutOddCount_succ_last i] at hq
    change _ ≤ k+K at hq
    omega
  · have hp' : shortcutStep^[l] m=shortcutStep^[f] n := by omega
    rw [shortcutOddCount_succ_last l,hp',shortcutOddCount_succ_last f] at hq
    exact ⟨m,l,hm,hmn,hp',by omega⟩

/-- Exact count criterion through an arbitrary final odd run. -/
theorem throughout {n K f U b v z X t : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+2) (hu : shortcutStep^[f] n=U) (w : Exit U b v z X)
    (hsep : Separated (f+(b+2)) n)
    (hsafe : ∀ i, 0 < i → i ≤ f+(b+3)+t → n<shortcutStep^[i] n)
    (ht : AllOddShortcutPrefix t X) :
    Within n K (f+(b+3)+t) ↔ shortcutOddCount f n≤5 ∨ shortcutOddCount f n+b≤6 := by
  let g := f+(b+3)
  have hX : shortcutStep^[g] n=X := by
    unfold g;rw [add_comm,iterate_add_apply,hu,(ExitThreshold.original w).2.1]
  have hC : g=shortcutOddCount g n+4 := by
    unfold g
    rw [shortcutOddCount_iterate_add,hu,(ExitThreshold.original w).2.2.2]
    omega
  have ht3 := w.target
  have hx : X%3=2 := by omega
  have hp (s : ℕ) (hh : s≤t) : (Within n K (g+s) ↔ Within n K g) ∧
      g+s=shortcutOddCount (g+s) n+4 ∧ shortcutStep^[g+s] n%3=2 := by
    induction s with
    | zero => exact ⟨Iff.rfl,hC,by rwa [add_zero,hX]⟩
    | succ s ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      have ho : shortcutStep^[g+s] n%2=1 := by
        rw [add_comm,iterate_add_apply,hX];exact Nat.not_even_iff.mp (ht s hh)
      rw [←add_assoc g s 1]
      refine ⟨(persist hn hk hd h₂ h₃ ho (fun i a d => hsafe i a (by unfold g at d;omega))).trans h₁,?_,?_⟩
      · rw [shortcutOddCount_succ_last,ho];omega
      · rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  have hf : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n := fun i a d => hsafe i a (by omega)
  have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hf
  exact (hp t le_rfl).1.trans ((classified hn hk hd hc hu w hsep
    (fun i a d => hsafe i a (by omega))).trans
    (counts (by omega) hn3 hc hu (fun i d => hsep i (by omega)) hf w))

#print axioms persist
#print axioms throughout
#print axioms smaller
#print axioms counts
#print axioms classified
end CollatzConjecture.FourExitDecision
