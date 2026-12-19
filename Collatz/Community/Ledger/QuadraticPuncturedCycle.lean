import Collatz.Community.Ledger.QuadraticWalshSquare
import Collatz.Community.Ledger.QuadraticClockCycle

namespace CollatzConjecture.QuadraticPuncturedCycle
open Function QuadraticWalshSquare QuadraticClockCycle
open scoped BigOperators

private theorem card_bits (W : Type*) [AddCommGroup W] [Module Bit W] [Fintype W]
    [Module.Finite Bit W] : Fintype.card W = 2^(Module.finrank Bit W) := by
  classical
  simpa [ZMod.card] using Fintype.card_congr (Module.finBasis Bit W).equivFun.toEquiv

private theorem sum_scaled {ι : Type*} (s : Finset ι) (w : ι → ℤ) (t N : ℕ)
    (h : ∀ i, w i=0 ∨ (w i).natAbs*t=N) :
    ∃ j : ℤ, (∑ i ∈ s, w i)*(t:ℤ) = j*(N:ℤ) ∧ j.natAbs ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨j,eq,le⟩ := ih
    have one : ∃ z : ℤ, w i*(t:ℤ)=z*(N:ℤ) ∧ z.natAbs≤1 := by
      rcases h i with e | e
      · exact ⟨0,by simp [e],by decide⟩
      · have absEq : (w i*(t:ℤ)).natAbs = (N:ℤ).natAbs := by simpa [Int.natAbs_mul] using e
        rcases Int.natAbs_eq_natAbs_iff.mp absEq with hp | hn
        · exact ⟨1,by simpa using hp,by decide⟩
        · exact ⟨-1,by simpa using hn,by decide⟩
    obtain ⟨z,hz,hle⟩ := one
    refine ⟨z+j,?_,?_⟩
    · simp only [Finset.sum_insert hi,add_mul,hz,eq]
    · rw [Finset.card_insert_of_notMem hi]
      have := Int.natAbs_add_le z j
      omega

private theorem numeric {r q n M b K N F : ℕ} (hM : M=2^r-1) (hb : b=2*q-n)
    (hN : 0<N) (freq : M*b*N=K*n) (kf : K≤F+N) (fk : F≤K+N)
    (full : F=0 ∨ ∃ s, F*2^s=(M+1)*N)
    (punct : ∃ s j : ℕ, j≤M ∧ K*2^s=j*N) : WalshCounts r q n := by
  unfold WalshCounts
  dsimp only
  rw [←hM,←hb]
  constructor
  · rcases full with zero | ⟨s,hs⟩
    · left
      have kn : K≤N := by omega
      apply Nat.le_of_mul_le_mul_right _ hN
      rw [freq, Nat.mul_comm n N]
      exact Nat.mul_le_mul_right n kn
    · right; refine ⟨s,?_,?_⟩
      · apply Nat.le_of_mul_le_mul_right _ hN
        have rough := Nat.mul_le_mul_right n kf
        have bound : (M*b-n)*N ≤ F*n := by
          rw [Nat.sub_mul,freq]
          rw [Nat.sub_le_iff_le_add]; nlinarith only [rough]
        have enlarged := Nat.mul_le_mul_left (2^s) bound
        have common := congrArg (fun v : ℕ => v*n) hs
        nlinarith only [enlarged,common]
      · apply Nat.le_of_mul_le_mul_right _ hN
        have bound : F*n ≤ (M*b+n)*N := by
          rw [Nat.add_mul,freq]
          nlinarith only [Nat.mul_le_mul_right n fk]
        have enlarged := Nat.mul_le_mul_left (2^s) bound
        have common := congrArg (fun v : ℕ => v*n) hs
        nlinarith only [enlarged,common]
  · obtain ⟨s,j,hj,h⟩ := punct
    refine ⟨s,j,hj,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hN
    have scaled := congrArg (fun u : ℕ => u*2^s) freq
    have rhs := congrArg (fun u : ℕ => u*n) h
    nlinarith only [scaled,rhs]

variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y] [Fintype Y]

/-- The actual sum of the signs on the punctured register and full binary clock. -/
noncomputable def punctured (Q : X×Y → Bit) : ℤ := by
  classical
  exact ∑ x ∈ (Finset.univ : Finset X).erase 0, walsh (fun y => Q (x,y))

/-- Converts the physical parity frequency on a punctured Cartesian phase space
    to both exact Walsh count inequalities. -/
theorem counts {q n : ℕ} (Q : X×Y → Bit) (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit)
    (hQ : HasPolar Q B)
    (frequency : (2^Module.finrank Bit X-1)*(2*q-n)*Fintype.card Y = (punctured Q).natAbs*n) :
    WalshCounts (Module.finrank Bit X) q n := by
  classical
  let : Module.Finite Bit X := Module.Finite.of_finite
  let : Module.Finite Bit Y := Module.Finite.of_finite
  let M := 2^Module.finrank Bit X-1
  let N := Fintype.card Y
  let g := fun x : X => walsh (fun y => Q (x,y))
  let I := (Finset.univ : Finset X).erase 0
  have ic : I.card=M := by simp [I,M,card_bits X]
  have cp : Fintype.card X = M+1 := by
    have := Fintype.card_pos (α:=X)
    rw [card_bits X] at this ⊢; dsimp [M]; omega
  have split : walsh Q=punctured Q+g 0 := by
    rw [walsh,Fintype.sum_prod_type]
    exact (Finset.sum_erase_add (Finset.univ : Finset X) g (Finset.mem_univ 0)).symm
  have bound (x:X) : (g x).natAbs ≤ N := by
    dsimp [g,walsh,N]
    have small : ∀ s : Finset Y, (∑ y ∈ s, sign (Q (x,y))).natAbs ≤ s.card := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
        have t := Int.natAbs_add_le (sign (Q (x,a))) (∑ y ∈ s,sign (Q (x,y)))
        have one : (sign (Q (x,a))).natAbs=1 := (show ∀b:Bit, (sign b).natAbs=1 by decide) _
        omega
    exact small Finset.univ
  apply numeric (M:=M) (K:=(punctured Q).natAbs) (N:=N) (F:=(walsh Q).natAbs) rfl rfl Fintype.card_pos frequency
  · have e : punctured Q=walsh Q+ -(g 0) := by omega
    have hi := Int.natAbs_add_le (walsh Q) (-(g 0))
    rw [←e,Int.natAbs_neg] at hi
    exact hi.trans (Nat.add_le_add_left (bound 0) _)
  · have hi := Int.natAbs_add_le (punctured Q) (g 0)
    rw [←split] at hi
    exact hi.trans (Nat.add_le_add_left (bound 0) _)
  · obtain ⟨s,_,hs⟩ := common_exponent B
    rcases hs Q hQ with e | e
    · left; simp [e]
    · right; refine ⟨s,?_⟩
      rw [←card_bits (X×Y),Fintype.card_prod,cp] at e
      exact e
  · obtain ⟨s,_,hs⟩ := cartesian_slices Q B hQ
    have h (i:X) : g i=0 ∨ (g i).natAbs*2^s=N := by
      simpa only [←card_bits Y] using hs i
    obtain ⟨j,eq,le⟩ := sum_scaled I g (2^s) N h
    refine ⟨s,j.natAbs,le.trans_eq ic,?_⟩
    simpa [punctured,I,g,Int.natAbs_mul] using congrArg Int.natAbs eq

/-- Physical sign at time i on the ordinary shortcut trajectory. -/
def physicalSign (μ i : ℕ) : ℤ := if Even (shortcutStep^[i] μ) then 1 else -1

private theorem physicalSum (n μ : ℕ) :
    (∑ i : Fin n, physicalSign μ i.val) = (n:ℤ)-2*(oddCount n μ:ℤ) := by
  induction n generalizing μ with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have shift (i : Fin n) : physicalSign μ i.succ.val = physicalSign (shortcutStep μ) i.val := by
      simp only [physicalSign,Fin.val_succ,iterate_succ_apply]
      rfl
    simp_rw [shift]
    rw [ih]
    by_cases even : Even μ <;> simp [physicalSign,oddCount,even] <;> ring

private theorem periodic_total (w : ℕ → ℤ) (p : ℕ) (per : ∀i,w (i+p)=w i) (k : ℕ) :
    (∑ i ∈ Finset.range (k*p), w i) = (k:ℤ)*(∑ i ∈ Finset.range p,w i) := by
  have shift (j i : ℕ) : w (j*p+i)=w i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,show j*p+p+i=j*p+i+p by omega,per,ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp_rw [shift]
    push_cast;ring

/-- One complete phase-clock traversal, expressed as an actual bijection. -/
theorem enumerated_minimum {μ n D : ℕ} (hr : 0<Module.finrank Bit X) (hp : 0<μ) (hn : 0<n)
    (close : shortcutStep^[n] μ=μ) (min : ∀ i<n,μ ≤ shortcutStep^[i] μ)
    (Q : X×Y → Bit) (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit) (hQ : HasPolar Q B)
    (reg : ℕ → ({x : X // x≠0}×Y))
    (clock : Fin D ≃ ({x : X // x≠0}×Y)) (first : ∀i, reg i.val=clock i)
    (period : ∀i,reg (i+D)=reg i)
    (parity : ∀ i<n*D,physicalSign μ i=sign (Q ((reg i).1.val,(reg i).2))) : μ=1 := by
  classical
  let u := fun p : {x : X // x≠0}×Y => sign (Q (p.1.val,p.2))
  have dcard : D = (2^Module.finrank Bit X-1)*Fintype.card Y := by
    have h := Fintype.card_congr clock
    simpa [Fintype.card_prod,Fintype.card_subtype_compl,card_bits X] using h
  have all : (∑ i : Fin D,u (reg i.val))=punctured Q := by
    calc
      _ = ∑ i : Fin D, u (clock i) := by
        apply Finset.sum_congr rfl; intro i _; simp only [first,u]
      _ = ∑ p, u p := Equiv.sum_comp clock u
      _ = _ := by
        rw [Fintype.sum_prod_type,punctured]
        symm
        apply Finset.sum_subtype
        intro x; simp
  have pn (i:ℕ) : physicalSign μ (i+n)=physicalSign μ i := by simp [physicalSign,iterate_add_apply,close]
  have pd (i:ℕ) : u (reg (i+D))=u (reg i) := by rw [period]
  have a := periodic_total (physicalSign μ) n pn D
  have b := periodic_total (fun i => u (reg i)) D pd n
  have every (f : ℕ→ℤ) (p:ℕ) : (∑ i : Fin p,f i.val) = ∑ i ∈ Finset.range p,f i := Fin.sum_univ_eq_sum_range _ _
  rw [←every _ n, physicalSum, Nat.mul_comm D n] at a
  rw [←every _ D, all] at b
  have same : (∑i ∈ Finset.range (n*D),physicalSign μ i)=∑i ∈ Finset.range (n*D),u (reg i) := by
    apply Finset.sum_congr rfl; intro i hi
    exact parity i (Finset.mem_range.mp hi)
  have equ := a.symm.trans (same.trans b)
  apply minimum_eq_one hr hp hn close min
  by_cases contrary : 2*oddCount n μ ≤ n
  · unfold WalshCounts; dsimp only
    rw [Nat.sub_eq_zero_of_le contrary]
    refine ⟨Or.inl (by simp),0,0,by omega,by simp⟩
  · have eqneg : (n:ℤ)-2*↑(oddCount n μ)= -((2*oddCount n μ-n : ℕ):ℤ) := by omega
    rw [eqneg] at equ
    have eq := congrArg Int.natAbs equ
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at eq
    apply counts Q B hQ
    rw [dcard] at eq
    nlinarith only [eq]

private theorem fin_equiv_val {d : ℕ} [NeZero d] (i : Fin d) : (ZMod.finEquiv d) i=(i.val : ZMod d) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    apply Fin.ext
    exact (Nat.mod_eq_of_lt i.isLt).symm

private theorem mul_clock_coprime {r a : ℕ} (hr : 0<r) : Nat.Coprime (2^r-1) (2^a) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [hs,pow_succ]
  have p := Nat.two_pow_pos s
  omega

/-- Full Cartesian clock driven by simultaneous unit steps in the two cyclic
    phase groups. The two bijections encode register and binary clock states. -/
theorem quadratic_register_minimum {μ n : ℕ} (hr : 0<Module.finrank Bit X) (hp : 0<μ)
    (hn : 0<n) (close : shortcutStep^[n] μ=μ) (min : ∀i<n, μ ≤ shortcutStep^[i] μ)
    (register : ZMod (2^Module.finrank Bit X-1) ≃ {x : X // x≠0})
    (phase : ZMod (2^Module.finrank Bit Y) ≃ Y)
    (Q : X×Y → Bit) (B : (X×Y) →ₗ[Bit] (X×Y) →ₗ[Bit] Bit) (hQ : HasPolar Q B)
    (parity : ∀i < n*((2^Module.finrank Bit X-1)*2^Module.finrank Bit Y), physicalSign μ i = sign (Q ((register (i : ZMod _)).val,phase (i : ZMod _)))) :
    μ=1 := by
  classical
  let M := 2^Module.finrank Bit X-1
  let N := 2^Module.finrank Bit Y
  have posM : 0<M := by
    have h := Nat.one_lt_two_pow (n:=Module.finrank Bit X) (by omega); dsimp [M]; omega
  let : NeZero M := ⟨Nat.ne_of_gt posM⟩
  let : NeZero N := ⟨Nat.ne_of_gt (Nat.two_pow_pos _)⟩
  let : NeZero (M*N) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let crt := ZMod.chineseRemainder (mul_clock_coprime (a:=Module.finrank Bit Y) hr)
  let clk : Fin (M*N) ≃ _ := (ZMod.finEquiv (M*N)).toEquiv.trans (crt.toEquiv.trans (register.prodCongr phase))
  let reg := fun i : ℕ => (register (i : ZMod M),phase (i : ZMod N))
  apply enumerated_minimum hr hp hn close min Q B hQ reg clk _ _ parity
  · intro i
    change (register (i.val : ZMod M),phase (i.val : ZMod N)) =
      (register (crt ((ZMod.finEquiv (M*N)) i)).1,phase (crt ((ZMod.finEquiv (M*N)) i)).2)
    rw [fin_equiv_val i,map_natCast crt i.val]; rfl
  · intro i
    dsimp [reg]; push_cast; simp

end CollatzConjecture.QuadraticPuncturedCycle
