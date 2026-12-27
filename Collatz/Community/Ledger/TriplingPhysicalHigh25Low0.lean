import Collatz.Community.Ledger.TriplingPhysical214Boundary


/-! Positive complete ternary phase orbits for multiplication by 2^324.
The elementary natural-number trit lift adapts the local OddMersenneTrits
proof (source 11a1a79ebc06786a42de3270cee9d90f0a24d43189e0a3bb8a3ee866bb9b213a),
without importing its unrelated inverse-run results. -/
namespace CollatzConjecture.TriplingTernaryPhaseOrbit
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
private def A : ℕ := 2^324

private theorem base : ∃ u : ℕ, A=1+3^5*(2+3*u) := by
  refine ⟨((2^324-1)/243-2)/3,?_⟩
  decide +kernel

private theorem base_mod : A%243=1 := by decide +kernel
private theorem base_mod3 : A%3=1 := by decide +kernel
private theorem base_large : 2≤A := by decide +kernel

private theorem power_mod (i : ℕ) : A^i%243=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,Nat.mul_mod,ih,base_mod]
private theorem power_mod3 (i : ℕ) : A^i%3=1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ,Nat.mul_mod,ih,base_mod3]

private theorem power_large (i : ℕ) : i≤A^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ap : 1≤A^i := by
      have apos : 0<A := lt_of_lt_of_le (by decide : 0<2) base_large
      exact pow_pos apos i
    calc
      i+1 ≤ A^i+1 := Nat.add_le_add_right ih 1
      _ ≤ A^i+A^i := Nat.add_le_add_left ap _
      _ = A^i*2 := by ring
      _ ≤ A^i*A := Nat.mul_le_mul_left _ base_large
      _ = A^(i+1) := (pow_succ A i).symm

/-- Cubing adds exactly one digit to the ternary period. -/
theorem period (e : ℕ) : ∃ u : ℕ, A^(3^e)=1+3^(5+e)*(2+3*u) := by
  induction e with
  | zero => simpa using base
  | succ e ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+3^(e+4)*(2+3*u)^2+(3^(e+4))^2*(2+3*u)^3,?_⟩
    rw [show 3^(e+1)=3^e*3 by ring,pow_mul,hu]
    simp only [pow_add,pow_one]
    norm_num
    ring

private theorem source_mod3 (f : ℕ) (hf : f%243=17) : f%3=2 := by
  have h := Nat.mod_mod_of_dvd f (by decide : 3∣243)
  rw [hf] at h
  exact h.symm

private theorem advance (e i j f : ℕ) (hf : f%3=2) : ∃ k : ℕ,
    A^(i+j*3^e)*f=A^i*f+j*3^(5+e)+3*3^(5+e)*k := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨u,hu⟩ := period e
    let X : ℕ := A^(i+j*3^e)*f
    have hx : X=A^i*f+j*3^(5+e)+3*3^(5+e)*k := hk
    have xm : X%3=2 := by dsimp [X]; rw [Nat.mul_mod,power_mod3,hf]
    let v := X/3
    have xv : X=2+3*v := by have h := Nat.mod_add_div X 3; rw [xm] at h; exact h.symm
    refine ⟨k+1+2*v+X*u,?_⟩
    calc
      A^(i+(j+1)*3^e)*f=X*A^(3^e) := by
        dsimp [X]
        rw [show i+(j+1)*3^e=(i+j*3^e)+3^e by ring,pow_add]
        ring
      _ = X+3^(5+e)+3*3^(5+e)*(1+2*v+X*u) := by rw [hu,xv]; ring
      _ = _ := by rw [hx]; ring

private theorem at_phase (m f target : ℕ) (hf : f%243=17) (ht : target%243=17) :
    ∃ i b : ℕ, 0 < i ∧ A^i*f=target+3^(5+m)*b := by
  induction m with
  | zero =>
    have fp : 1≤f := calc
      1≤17 := by decide
      _ = f%243 := hf.symm
      _ ≤ f := Nat.mod_le _ _
    have tp : 0<target := calc
      0<17 := by decide
      _ = target%243 := ht.symm
      _ ≤ target := Nat.mod_le _ _
    have bound : target≤A^target*f := (power_large target).trans (by simpa using Nat.mul_le_mul_left (A^target) fp)
    have xm : (A^target*f)%243=17 := by rw [Nat.mul_mod,power_mod,hf]
    have xb := Nat.mod_add_div (A^target*f) 243
    have tb := Nat.mod_add_div target 243
    rw [xm] at xb
    rw [ht] at tb
    let b := (A^target*f)/243-target/243
    have qb : target/243+b=(A^target*f)/243 := by
      dsimp [b]
      rw [Nat.add_comm,Nat.sub_add_cancel (Nat.div_le_div_right bound)]
    refine ⟨target,b,tp,?_⟩
    calc
      A^target*f = 17+243*((A^target*f)/243) := xb.symm
      _ = 17+243*(target/243+b) := by rw [qb]
      _ = (17+243*(target/243))+243*b := by ring
      _ = target+3^(5+0)*b := by rw [tb]; norm_num
  | succ m ih =>
    obtain ⟨i,b,ip,ib⟩ := ih
    obtain ⟨k,hk⟩ := advance m i (2*b) f (source_mod3 f hf)
    refine ⟨i+2*b*3^m,b+k,lt_of_lt_of_le ip (Nat.le_add_right _ _),?_⟩
    rw [hk,ib,show 5+(m+1)=(5+m)+1 by omega,pow_succ]
    ring

/-- Every compatible target is reached on a full positive exponent ray;
there is no finite ternary-depth bound in this statement. -/
theorem phase_series (m f target : ℕ) (hf : f%243=17) (ht : target%243=17) :
    ∃ t : ℕ, 0<t ∧ ∀ j : ℕ, ∃ b : ℕ,
      2^(324*(t+j*3^m))*f=target+3^(5+m)*b := by
  obtain ⟨t,b,tp,tb⟩ := at_phase m f target hf ht
  refine ⟨t,tp,fun j=>?_⟩
  obtain ⟨k,hk⟩ := advance m t j f (source_mod3 f hf)
  refine ⟨b+j+3*k,?_⟩
  rw [pow_mul]
  change A^(t+j*3^m)*f=target+3^(5+m)*(b+j+3*k)
  rw [hk,tb]
  ring

/-- The whole multiplicative orbit covers every additional ternary coordinate. -/
theorem phase_congruence (m f target : ℕ) (hf : f%243=17) (ht : target%243=17) :
    ∃ t : ℕ, 0<t ∧ ∀ j : ℕ,
      (2^(324*(t+j*3^m))*f)%3^(5+m)=target%3^(5+m) := by
  obtain ⟨t,tp,h⟩ := phase_series m f target hf ht
  refine ⟨t,tp,fun j=>?_⟩
  obtain ⟨b,hb⟩ := h j
  rw [hb,Nat.add_mod,Nat.mul_mod]
  simp

#print axioms period
#print axioms phase_series
#print axioms phase_congruence
end CollatzConjecture.TriplingTernaryPhaseOrbit

namespace CollatzConjecture.PhysicalHigh25Low0
open TriplingAffineRoute TriplingTowerForkRoute
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger
open private words881 from Collatz.Community.Ledger.TriplingPositiveGrowth881
open private lower_entry upper_entry from Collatz.Community.Ledger.TriplingPhysicalHigh25
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096
abbrev Q := PositiveCycleGrowth881.Q
abbrev Low0 := PositiveCycleGrowth881.Low0
theorem old881_one_helper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low0 : Low0 P) (t : ℕ) (paid : Q P (584963051737114+633318697598976*t)) : Q P (624665133861850+676302730297344*t) := by
  have a := plain hp _ _ _ words881.1 t
  have b := plain hp _ _ _ words881.2.1 t
  have c := plain hp _ _ _ words881.2.2.1 t
  have d := plain hp _ _ _ words881.2.2.2 t
  simp only [value] at a b c d
  have h := PositiveCycleGrowth881.halves_from_25 hp low0 0 6 (490864+531441*t)
  norm_num at h
  have he : P (131765301673985+142657607172096*t) ↔ P (2058832838657+2229025112064*t) := by
    have e1 : 1+268435456*(490864+531441*t)=131765301673985+142657607172096*t := by ring
    have e2 : 1+4194304*(490864+531441*t)=2058832838657+2229025112064*t := by ring
    rw [e1,e2] at h
    exact h
  unfold Q PositiveCycleGrowth881.Q at paid ⊢
  have e1 : 9*(624665133861850+676302730297344*t)-1=5621986204756649+6086724572676096*t := by omega
  have e2 : 9*(584963051737114+633318697598976*t)-1=5264667465634025+5699868278390784*t := by omega
  rw [e1]
  rw [e2] at paid
  exact a.trans (he.trans (b.symm.trans (paid.trans (d.trans c.symm))))

theorem old881_residues_one_helper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0 P) (k : ℕ) (phase : k%2187=881)
    (height : 2^31 ∣ 17+243*k)
    (paid : Q P (10+144*((2048*k-13)/2187))) : Q P (10+144*k) := by
  obtain ⟨v,hv⟩ := height
  have kr : k=881+2187*(k/2187) := by omega
  have iv : v+531441*(624855791*v)=
      490864+531441*(62296+154634*(k/2187)) := by
    rw [kr] at hv
    norm_num at hv
    omega
  have im := congrArg (fun x : ℕ => x%531441) iv
  have vr : v%531441=490864 := by
    simpa [Nat.add_mod,Nat.mul_mod] using im
  have ve : v=490864+531441*(v/531441) := by omega
  have ke : k=4337952318485+4696546738176*(v/531441) := by
    rw [ve] at hv
    norm_num at hv
    omega
  have numerator : 2048*k-13=2187*(4062243414841+4398046511104*(v/531441)) := by
    have e : 2048*k=13+2187*(4062243414841+4398046511104*(v/531441)) := by rw [ke]; ring
    rw [e,Nat.add_sub_cancel_left]
  have helper : 10+144*((2048*k-13)/2187)=584963051737114+633318697598976*(v/531441) := by
    rw [numerator,Nat.mul_div_cancel_left _ (by decide)]
    ring
  rw [helper] at paid
  have target := old881_one_helper hp low (v/531441) paid
  have ee : 10+144*k=624665133861850+676302730297344*(v/531441) := by rw [ke]; ring
  rwa [ee]

/-- All physical214 parents at height at least25 follow from height zero alone. -/
theorem high25_low0 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (low : Low0 P)
    (k : ℕ) (height : 2^25∣17+243*k) : Q P (10+144*k) := by
  let f := 17+243*k
  have fp : f%243=17 := by dsimp [f]; rw [Nat.add_mod,Nat.mul_mod]; norm_num
  have fu : f%3≠0 := by dsimp [f]; rw [Nat.add_mod,Nat.mul_mod]; norm_num
  obtain ⟨s,spos,phases⟩ := TriplingTernaryPhaseOrbit.phase_congruence 17 f 8105752232 fp (by decide)
  let F := 2^(324*s)*f
  have phase : F%31381059609=8105752232 := by simpa [F] using phases 0
  let z := F/31381059609
  let k' := 33357005+129140163*z
  have eqF : F=17+243*k' := by
    have eq := Nat.mod_add_div F 31381059609
    rw [phase] at eq
    calc
      F = 8105752232+31381059609*z := eq.symm
      _ = 17+243*k' := by dsimp [k']; ring
  have hF : 2^31∣17+243*k' := by
    rw [←eqF]
    dsimp [F]
    have bound : 31≤324*s := (by decide : 31≤324).trans (by simpa using Nat.mul_le_mul_left 324 spos)
    have e : 324*s=31+(324*s-31) := (Nat.add_sub_of_le bound).symm
    rw [e,pow_add]
    exact ⟨2^(324*s-31)*f,by ring⟩
  have kp : k'%2187=881 := by dsimp [k']; rw [Nat.add_mod,Nat.mul_mod]; norm_num
  let t := 529+2048*z
  have cofee : (2048*k'-13)/2187=59049*t := by
    have num : 2048*k'-13=2187*(59049*t) := by
      have e : 2048*k'=13+2187*(59049*t) := by dsimp [k',t]; ring
      rw [e,Nat.add_sub_cancel_left]
    rw [num,Nat.mul_div_cancel_left _ (by decide)]
  have paidReset : TernaryHeightReset.Q P (TernaryHeightReset.B (TernaryHeightReset.F t)) := by
    apply low
    · norm_num [TernaryHeightReset.B,TernaryHeightReset.F,TernaryHeightReset.A,Nat.add_mod,Nat.mul_mod]
    · norm_num [TernaryHeightReset.B,TernaryHeightReset.F,TernaryHeightReset.A,Nat.add_mod,Nat.mul_mod]
  have reset := (TernaryHeightReset.transfer hp t).mpr paidReset
  have paid : Q P (10+144*((2048*k'-13)/2187)) := by
    rw [cofee]
    exact reset
  have target := old881_residues_one_helper hp low k' kp hF paid
  have left := lower_entry hp k (dvd_trans (by decide : 8∣2^25) height)
  have lower := PhysicalHigh25.lower_expansion hp low f s height
  have targetLeft := lower_entry hp k' (dvd_trans (by decide : 8∣2^31) hF)
  rw [←eqF] at targetLeft
  have upper := PhysicalHigh25.upper_expansion hp low f (324*s)
    (dvd_trans (by decide : 2^20∣2^25) height) fu
  have targetRight := upper_entry hp k'
  rw [←eqF] at targetRight
  have right := upper_entry hp k
  unfold Q PositiveCycleGrowth881.Q at target ⊢
  exact left.trans (lower.trans (targetLeft.symm.trans (target.trans
    (targetRight.trans (upper.symm.trans right.symm)))))

#print axioms old881_one_helper
#print axioms old881_residues_one_helper
#print axioms high25_low0
end CollatzConjecture.PhysicalHigh25Low0
