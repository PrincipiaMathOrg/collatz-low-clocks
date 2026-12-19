import Collatz.Community.Ledger.OneFamilyRetainedSource
import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.OneFamilySmallerPredecessorSourceBypass
import Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass

namespace CollatzConjecture.OneFamilyCofinalRetainedSource
open OneFamilyRetainedSource Function
set_option maxRecDepth 150000
set_option maxHeartbeats 4000000

/-- Binary exponentiation of 2 with a modulus applied after every squaring.
The fuel is only the bit length of the exponent. -/
private def binaryPower (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel+1, e =>
    let a := binaryPower m fuel (e/2)
    (a*a*(if e%2=0 then 1 else 2))%m

private theorem binaryPower_spec (m f e : ℕ) (bits : e<2^f) :
    binaryPower m f e ≡ 2^e [MOD m] := by
  induction f generalizing e with
  | zero =>
    have hz : e=0 := by simpa using bits
    subst e
    simp [binaryPower,Nat.ModEq]
  | succ f ih =>
    have less : e/2<2^f := by rw [pow_succ] at bits; omega
    have h := ih (e/2) less
    let b : ℕ := if e%2=0 then 1 else 2
    have hb : b=2^(e%2) := by
      by_cases he : e%2=0
      · simp [b,he]
      · simp [b,show e%2=1 by omega]
    have equiv : binaryPower m (f+1) e ≡
        binaryPower m f (e/2)*binaryPower m f (e/2)*b [MOD m] := by
      simp [binaryPower,b,Nat.ModEq]
    apply equiv.trans
    have q : 2^(e/2)*2^(e/2)*b = 2^e := by
      rw [hb,←pow_add,←pow_add]
      congr 1
      omega
    rw [←q]
    exact (h.mul h).mul (Nat.ModEq.refl b)

private abbrev modulus : ℕ := 19383245667680019896796723
private abbrev target : ℕ := 18167906450368729672300615
private abbrev firstExponent : ℕ := 581530081860051383304692
private abbrev period : ℕ := 12922163778453346597864482

/-- The small modular residues certify the stated firstExponent and period. -/
private theorem exponents (k : ℕ) : 2^(firstExponent+period*k) ≡ target [MOD modulus] := by
  have startCert := binaryPower_spec modulus 79 firstExponent (by decide)
  have periodCert := binaryPower_spec modulus 84 period (by decide)
  rw [show binaryPower modulus 79 firstExponent=target by decide +kernel] at startCert
  rw [show binaryPower modulus 84 period=1 by decide +kernel] at periodCert
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using startCert.symm.mul (periodCert.symm.pow k)

/-- Cofinal original parameters with the exact power-of-two factorization. -/
private theorem cofinal (M : ℕ) :
    ∃ j h : ℕ, M≤j ∧
      54503719351106189016901844+58149737003040059690390169*j+1=3*2^h := by
  let k := target+modulus*M
  let h := firstExponent+period*k
  have eq := exponents k
  change 2^h % modulus=target % modulus at eq
  rw [show target%modulus=target by decide] at eq
  have decomposition := Nat.mod_add_div (2^h) modulus
  rw [eq] at decomposition
  have bound : k ≤ 2^h := by
    apply le_trans (b:=h) _ (Nat.lt_two_pow_self.le)
    dsimp [h,firstExponent,period]
    omega
  refine ⟨2^h/modulus,h,?_,?_⟩
  · dsimp [k,target,modulus] at bound
    dsimp [target,modulus] at decomposition ⊢
    omega
  · dsimp [target,modulus] at decomposition ⊢
    omega

open Function
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

private theorem affine_run (k a s j : ℕ) (hd : 2^k ∣ s) :
    shortcutStep^[k] (a+s*j) = shortcutStep^[k] a + shortcutSlope k a*(s/2^k)*j := by
  obtain ⟨z,hz⟩ := hd
  have he : s/2^k=z := by rw [hz,Nat.mul_comm,Nat.mul_div_cancel]; exact Nat.two_pow_pos k
  rw [he,show a+s*j=a+2^k*(z*j) by rw [hz]; ring,shortcutIterate_add_pow]
  ring

private def Prefix (k a s : ℕ) : Prop :=
  ∀ i : Fin (k+1), 2^i.val ∣ s ∧ a ≤ shortcutStep^[i.val] a ∧ s ≤ shortcutSlope i.val a*(s/2^i.val)
private instance (k a s : ℕ) : Decidable (Prefix k a s) := by unfold Prefix; infer_instance

private theorem prefix_ge {k a s : ℕ} (good : Prefix k a s) (j i : ℕ) (hi : i≤k) :
    a+s*j ≤ shortcutStep^[i] (a+s*j) := by
  obtain ⟨div,base,slope⟩ := good ⟨i,by omega⟩
  rw [affine_run i a s j div]
  exact Nat.add_le_add base (Nat.mul_le_mul_right j slope)

private theorem odd_run (i v : ℕ) (pos : 0<v) :
    shortcutStep^[i] (2^i*v-1) = 3^i*v-1 := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, Nat.pow_succ]
    have e : 2^i*2*v=2*(2^i*v) := by ring
    have pv : 0<2^i*v := Nat.mul_pos (by positivity) pos
    rw [e,show shortcutStep (2*(2^i*v)-1)=2^i*(3*v)-1 by
      unfold shortcutStep; rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      have : 2^i*(3*v)=3*(2^i*v) := by ring
      omega, ih (3*v) (by omega)]
    rw [Nat.pow_succ]
    ring_nf

private abbrev ub : ℕ := 54503719351106189016901844
private abbrev us : ℕ := 58149737003040059690390169

private theorem live_prefix {k a s j h : ℕ} (good : Prefix k a s) (depth : 2≤k)
    (base : shortcutStep^[k] a=ub) (slope : shortcutSlope k a*(s/2^k)=us)
    (shape : ub+us*j+1=3*2^h) :
    ∀ i ≤ Nat.size (a+s*j), a+s*j ≤ shortcutStep^[i] (a+s*j) := by
  let n := a+s*j
  let u := ub+us*j
  have at_k : shortcutStep^[k] n = u := by
    rw [show n=a+s*j by rfl,affine_run k a s j (good ⟨k,by omega⟩).1,base,slope]
  have low : n≤u := at_k ▸ prefix_ge good j k le_rfl
  have horizon : Nat.size n ≤ h+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    change n < 2^h*4
    change u+1=3*2^h at shape
    omega
  intro i hi
  by_cases early : i≤k
  · exact prefix_ge good j i early
  set z := i-k
  have hz : z≤h := by change i-k≤h; change i≤Nat.size n at hi; omega
  have clock : i=z+k := by dsimp [z]; omega
  have hp : 2^z*(3*2^(h-z))=3*2^h := by
    have eq : z+(h-z)=h := by omega
    rw [←eq] at ⊢
    rw [show z+(h-z)-z=h-z by omega,pow_add]
    ring
  have positive : 0<3*2^(h-z) := by positivity
  have hu : u=2^z*(3*2^(h-z))-1 := by rw [hp]; change u+1=3*2^h at shape; omega
  change n ≤ shortcutStep^[i] n
  rw [clock,Function.iterate_add_apply,at_k,hu,odd_run z _ positive]
  have ge := Nat.mul_le_mul_right (3*2^(h-z)) (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

/-- Both original starts survive their own full inclusive binary-size horizon. -/
private theorem both (j h : ℕ) (shape : ub+us*j+1=3*2^h) :
    (∀ i ≤ Nat.size (46517696427253848676864671+49629490343711156465565696*j),
      46517696427253848676864671+49629490343711156465565696*j ≤
        shortcutStep^[i] (46517696427253848676864671+49629490343711156465565696*j)) ∧
    (∀ i ≤ Nat.size (49006297470687182145174303+52284565958806815041912832*j),
      49006297470687182145174303+52284565958806815041912832*j ≤
        shortcutStep^[i] (49006297470687182145174303+52284565958806815041912832*j)) := by
  constructor
  · exact live_prefix (k:=60) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) shape
  · exact live_prefix (k:=68) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) shape

private theorem row_member : (28347,3399,3456) ∈ rows := by
  apply List.mem_flatMap.mpr
  exact ⟨(1+4*138258,15,24),by decide +kernel,by decide +kernel⟩

private theorem row_term : term (28347,3399,3456) = some (26031,13122) := by decide +kernel

private theorem survives (n f x : ℕ) (bound : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    TriplingOneFamilySparseRequests.drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have h := bound 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h]
  | succ f ih =>
    have h := bound 0 (by omega)
    simp only [Function.iterate_zero, id_eq] at h
    have tail := ih (shortcutStep x) (fun i hi => by
      have q := bound (i+1) (by omega)
      rwa [Function.iterate_succ_apply] at q)
    simp [TriplingOneFamilySparseRequests.drops, Nat.not_lt.mpr h, tail]

/-- Cofinal original owner parameters on the newly paid 27 mod 64 phase.
The positive terminal and its particular row-166 start both survive their
full binary-size horizons. The source avoids both prior source exclusions. -/
theorem cofinal_live_keep (M : ℕ) : ∃ j : ℕ, M<j ∧
    let m := 539+576*j
    let n := 76211539649138025927327+86162309624498535530496*m
    m%64=27 ∧ live n ∧ Keep n ∧
      (∀ k : ℕ, n ≠ 1079428281107955455+2^60*k) ∧
      (∀ r : ℕ, n ≠ 8520117882849994507915935+49629490343711156465565696*r) := by
  obtain ⟨j,h,large,shape⟩ := cofinal (M+1)
  refine ⟨j,by omega,?_⟩
  dsimp only
  let m := 539+576*j
  let n := 76211539649138025927327+86162309624498535530496*m
  let e : Leaf := (28347,3399,3456)
  let i := 5807921021882184568+6566248256706183168*m
  change m%64=27 ∧ live n ∧ Keep n ∧ _ ∧ _
  have ns : n=46517696427253848676864671+49629490343711156465565696*j := by dsimp [n,m]; ring
  have xs : start e+stride e*i=49006297470687182145174303+52284565958806815041912832*j := by
    dsimp [start,stride,e,i,m]; ring
  obtain ⟨nsafe,xsafe⟩ := both j h shape
  have hn : live n := by unfold live; rw [ns]; exact survives _ _ _ nsafe
  have hx : live (start e+stride e*i) := by unfold live; rw [xs]; exact survives _ _ _ xsafe
  refine ⟨by dsimp [m]; omega,hn,Or.inr (Or.inr ?_),?_,?_⟩
  · refine ⟨e,row_member,26031,13122,row_term,i,?_,hx,?_⟩
    · dsimp [i,n,m]; ring
    · rw [xs,ns]; omega
  · intro k h
    change n=1079428281107955455+2^60*k at h
    rw [ns] at h
    have eq := congrArg (fun q : ℕ => q%2^54) h
    omega
  · intro r h
    change n=8520117882849994507915935+49629490343711156465565696*r at h
    rw [ns] at h
    omega


open TriplingOneFamilySparseRequests
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

private def requestBlock := TriplingMersenneSupport.chunks[3]!
private def retainedRequest : RequestRay := ⟨232095, 165888, 618922, 442368⟩

private theorem request_member : retainedRequest ∈ TriplingMersenneSupport.paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨requestBlock, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

private theorem new_phase (j : ℕ) : SparseOwnerReturns.Covered (539+576*j) := by
  refine ⟨(27,6), by simp [SparseOwnerReturns.phases], 8+9*j, ?_⟩
  norm_num
  ring

private theorem prior_phase (r : ℕ) : SparseOwnerReturns.Covered (98+576*r) := by
  refine ⟨(34,6), by simp [SparseOwnerReturns.phases], 1+9*r, ?_⟩
  norm_num
  ring

/-- Inclusion and cofinal strict witnesses for the actual same-request support.
This makes no assertion about the separate ForwardPaid filter. -/
theorem support_strictly_smaller :
    (∀ c : ℕ, OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c →
      OneFamilySmallerPredecessorSourceBypass.SStarAvoidPredecessor c) ∧
    ∀ M : ℕ, ∃ j : ℕ, M < j ∧
      let c := 203230772397701402472874 + 229766158998662761414656*(539+576*j)
      OneFamilySmallerPredecessorSourceBypass.SStarAvoidPredecessor c ∧
        ¬OneFamilyOwnerReturnSourceBypass.SStarAvoidOwnerReturns c := by
  constructor
  · intro c hit
    obtain ⟨q,mem,t,stride,eq,row,live,keep,offset,uncovered⟩ := hit
    refine ⟨q,mem,t,stride,eq,row,live,keep,offset,?_⟩
    rintro ⟨r,source_eq⟩
    apply uncovered
    refine ⟨98+576*r,prior_phase r,?_⟩
    rw [source_eq]
    unfold SparseOwnerReturns.source
    ring
  · intro M
    obtain ⟨j,large,phase,alive,kept,offset,prior⟩ := cofinal_live_keep M
    refine ⟨j,large,?_,OneFamilyOwnerReturnSourceBypass.owner11400_covered_not_requested _ (new_phase j)⟩
    let m := 539+576*j
    let t := 459415627707477489+519400496868360192*m
    have src : source retainedRequest t =
        76211539649138025927327+86162309624498535530496*m := by
      dsimp [source,retainedRequest,t]
      ring
    refine ⟨retainedRequest,request_member,t,by decide,?_,?_,?_,?_,?_,?_⟩
    · dsimp [parent,retainedRequest,t]
      ring
    · omega
    · rw [src]; exact alive
    · rw [src]; exact kept
    · rintro ⟨k,eq⟩
      exact offset k (src.symm.trans eq)
    · rintro ⟨r,eq⟩
      exact prior r (src.symm.trans eq)

#print axioms cofinal_live_keep
#print axioms support_strictly_smaller
end CollatzConjecture.OneFamilyCofinalRetainedSource
