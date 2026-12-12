import Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

namespace CollatzConjecture.OneFamilyRowThreeRetainedVisitor
open Function OneFamilyRetainedSource
open private affine_run Prefix prefix_ge survives odd_run binaryPower binaryPower_spec from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

private def owner (j : ℕ) := 53135+59049*j
private def n (j : ℕ) := SparseOwnerReturns.source (owner j)
private def X (j : ℕ) := 6867465800156068235158248431+7631697331525521036810387456*j
private def v (j : ℕ) := 3341921402196181485968975871+3713820117856140824697372672*j
private def x (j : ℕ) := 5012882103294272228953463807+5570730176784211237046059008*j
private def ep (j : ℕ) := 12715381521638403886211920949+14130386091738734504764811067*j

private theorem step_pos (a : ℕ) (pos : 0<a) : 0<shortcutStep a := by
  unfold shortcutStep
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    omega
  · omega

private theorem safe (bound f a : ℕ) (pos : 0<a)
    (noDrop : TriplingOneFamilySparseRequests.drops bound f a = false) :
    ∀ i ≤ f, bound ≤ shortcutStep^[i] a := by
  induction f generalizing a with
  | zero =>
    have lower : bound≤a := by simpa [TriplingOneFamilySparseRequests.drops,pos] using noDrop
    intro i hi
    have : i=0 := by omega
    simpa [this] using lower
  | succ f ih =>
    have both : bound≤a ∧ TriplingOneFamilySparseRequests.drops bound f (shortcutStep a)=false := by
      simpa [TriplingOneFamilySparseRequests.drops,pos] using noDrop
    intro i hi
    cases i with
    | zero => exact both.1
    | succ i =>
      rw [iterate_succ_apply]
      exact ih _ (step_pos _ pos) both.2 i (by omega)

private theorem row_mem : (4490,11,12) ∈ rows := by
  apply List.mem_flatMap.mpr
  exact ⟨(1+4*16365,11,12),by decide +kernel,by decide +kernel⟩
private theorem row_term : term (4490,11,12) = some (63,32) := by decide +kernel

private theorem run (k a s y b j : ℕ) (hd : 2^k ∣ s)
    (base : shortcutStep^[k] a=y) (slope : shortcutSlope k a*(s/2^k)=b) :
    shortcutStep^[k] (a+s*j)=y+b*j := by rw [affine_run k a s j hd,base,slope]

private theorem zeros (j : ℕ) : shortcutStep^[53] (X j)=ep j ∧
    shortcutStep^[89] (x j)=ep j ∧ shortcutStep^[90] (v j)=ep j ∧
    shortcutStep^[54] (n j)=ep j := by
  refine ⟨?_,?_,?_,?_⟩
  · exact run 53 _ _ _ _ j (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact run 89 _ _ _ _ j (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact run 90 _ _ _ _ j (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have eq : n j=4578310533437378823438832287+5087798221017014024540258304*j := by
      unfold n owner SparseOwnerReturns.source
      ring
    rw [eq]
    exact run 54 _ _ _ _ j (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem visitor_live (j : ℕ) (original : live (X j)) : live (x j) := by
  have xx : x j ≤ X j := by dsimp [x,X]; omega
  have size : Nat.size (x j) ≤ Nat.size (X j) := by
    apply Nat.size_le.mpr
    exact lt_of_le_of_lt xx (Nat.size_le.mp (le_refl (Nat.size (X j))))
  have geometry : Prefix 89 5012882103294272228953463807 5570730176784211237046059008 := by decide +kernel
  apply survives
  intro i within
  by_cases early : i≤89
  · exact prefix_ge geometry j i early
  · let z := i-89
    have step : i=z+89 := by dsimp [z]; omega
    have price : z+53 ≤ Nat.size (X j) := by dsimp [z]; omega
    have lifted := safe (X j) _ _ (by dsimp [X]; omega) original (z+53) price
    rw [iterate_add_apply,(zeros j).1] at lifted
    rw [step,iterate_add_apply,(zeros j).2.1]
    exact xx.trans lifted

/-- The smaller donor is an odd multiple of three. The very same canonical row witnesses its retention. -/
private theorem kept_core (j : ℕ) (original : live (X j)) :
    0<v j ∧ v j<n j ∧ v j%3=0 ∧ Keep (v j) ∧ shortcutStep^[90] (v j)=shortcutStep^[54] (n j) := by
  have alive := visitor_live j original
  have keep : Keep (v j) := by
    right; right
    let t := 104435043818630671436530494+116056878683004400771792896*j
    refine ⟨(4490,11,12),row_mem,63,32,row_term,t,?_,?_,?_⟩
    · dsimp [v,t]; omega
    · change live (95+48*t)
      convert alive using 1
      dsimp [x,t]; omega
    · dsimp [start,stride,t,v]; omega
  have hit := ((zeros j).2.2.1).trans ((zeros j).2.2.2).symm
  exact ⟨by dsimp [v]; omega,by dsimp [v,n,owner,SparseOwnerReturns.source]; omega,
    by dsimp [v]; omega,keep,hit⟩

/-- The original restricted induction pays the entire row-3 witness fibre on this parameter progression. -/
private theorem label_core {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ)
    (original : live (X j)) (earlier : ∀ y, 0<y → y<n j → Keep y → (P y ↔ P 1)) : P (n j) ↔ P 1 := by
  obtain ⟨pos,less,_,keep,hit⟩ := kept_core j original
  have transport (k a : ℕ) : P a ↔ P (shortcutStep^[k] a) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have fromN := transport 54 (n j)
  rw [←hit] at fromN
  exact fromN.trans ((transport 90 (v j)).symm.trans (earlier _ pos less keep))


/-- The premise is itself a genuine row-3 witness at the original source. -/
private theorem original_fibre (j : ℕ) (alive : live (X j)) : live (n j) ∧ Keep (n j) := by
  have smaller : n j≤X j := by dsimp [n,owner,SparseOwnerReturns.source,X]; omega
  have sz : Nat.size (n j) ≤ Nat.size (X j) :=
    Nat.size_le.mpr (lt_of_le_of_lt smaller (Nat.size_le.mp (le_refl _)))
  have first : shortcutStep (n j)=X j := by
    unfold shortcutStep
    have odd : ¬Even (n j) := by rw [Nat.even_iff]; dsimp [n,owner,SparseOwnerReturns.source]; omega
    rw [ite_eq_right odd]
    dsimp [n,owner,SparseOwnerReturns.source,X]; omega
  constructor
  · apply survives
    intro i time
    cases i with
    | zero => rfl
    | succ i =>
      rw [iterate_succ_apply,first]
      exact smaller.trans (safe (X j) _ _ (by dsimp [X];omega) alive i (by omega))
  · right; right
    let t := 143072204169918088232463507+158993694406781688266883072*j
    refine ⟨(4490,11,12),row_mem,63,32,row_term,t,?_,?_,?_⟩
    · dsimp [n,owner,SparseOwnerReturns.source,t];omega
    · change live (95+48*t)
      convert alive using 1
      dsimp [X,t];omega
    · dsimp [start,stride,n,owner,SparseOwnerReturns.source,t];omega

private abbrev modulus : ℕ := 4710128697246244834921603689
private abbrev period : ℕ := 3140085798164163223281069126
private abbrev exponent : ℕ := 2091755506355161879753789900
private abbrev target : ℕ := 4238460507212801295403973650

private theorem shape (L : ℕ) : ∃ j h : ℕ, L<j ∧ 9≤h ∧ ep j+1=3*2^h := by
  have cert (a b : ℕ) (bits : a<2^92) (value : binaryPower modulus 92 a=b) :
      2^a ≡ b [MOD modulus] := by
    have spec := (binaryPower_spec modulus 92 a bits).symm
    rwa [value] at spec
  have initial := cert exponent target (by decide) (by decide +kernel)
  have cycle := cert period 1 (by decide) (by decide +kernel)
  let k := 9+target+modulus*(L+1)
  let h := exponent+period*k
  have eq : 2^h ≡ target [MOD modulus] := by
    simpa only [h,pow_add,pow_mul,one_pow,mul_one] using initial.mul (cycle.pow k)
  have enough : k≤h := by
    exact (Nat.le_mul_of_pos_left k (by decide : 0 < period)).trans (Nat.le_add_left _ _)
  change 2^h%modulus=target%modulus at eq
  rw [show target % modulus = target by decide] at eq
  let j := 2^h/modulus
  have dec := Nat.mod_add_div (2^h) modulus
  rw [eq] at dec
  change target+modulus*j=2^h at dec
  have growing := Nat.lt_two_pow_self (n:=h)
  dsimp only [k,target,modulus] at enough
  dsimp only [target,modulus] at dec
  refine ⟨j,h,?_,?_,?_⟩
  · omega
  · omega
  · dsimp only [ep];omega

private theorem shape_live (j h : ℕ) (aligned : ep j+1=3*2^h) : live (X j) := by
  have geometric : Prefix 53 6867465800156068235158248431 7631697331525521036810387456 := by decide +kernel
  have low : X j≤ep j := (zeros j).1 ▸ prefix_ge geometric j 53 le_rfl
  have horizon : Nat.size (X j)≤h+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    change X j < 2^h*4
    omega
  apply survives
  intro i within
  by_cases early : i≤53
  · exact prefix_ge geometric j i early
  let z:=i-53
  have hz : z≤h := by dsimp [z];omega
  have split : i=z+53 := by dsimp [z];omega
  have mult : 2^z*(3*2^(h-z))=3*2^h := by
    rw [show 2^z*(3*2^(h-z))=3*(2^z*2^(h-z)) by ac_rfl,←pow_add,show z+(h-z)=h by omega]
  have pos : 0<3*2^(h-z) := by positivity
  have endpt : ep j=2^z*(3*2^(h-z))-1 := by rw [mult];omega
  rw [split,iterate_add_apply,(zeros j).1,endpt,odd_run z _ pos]
  have ge:=Nat.mul_le_mul_right (3*2^(h-z)) (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

private theorem address (j h : ℕ) (big : 9≤h) (aligned : ep j+1=3*2^h) : j%512=190 := by
  have pow : 2^h=512*2^(h-9) := by
    conv_lhs => rw [show h=9+(h-9) by omega,pow_add]
    rfl
  have dv : (ep j+1)%512=0 := by rw [aligned,pow];omega
  have mult:=congrArg (fun u : ℕ => (499*u)%512) dv
  simp only [Nat.mul_zero,Nat.zero_mod] at mult
  rw [Nat.mul_mod_mod] at mult
  have small : (499*(ep j+1))%512=(322+j)%512 := by
    unfold ep
    rw [show 499*(12715381521638403886211920949+14130386091738734504764811067*j+1)=
      (322+j)+512*(12392530037690553787538571394+13771606757378180698979767036*j) by omega]
    simp
  rw [small] at mult
  omega

private theorem misses (j : ℕ) (addr : (owner j)%512=253) : ¬SparseOwnerReturns.Covered (owner j) := by
  rintro ⟨p,mem,a,eq⟩
  simp only [SparseOwnerReturns.phases,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num at eq <;> omega

theorem kept_visitor (j : ℕ) (original : OneFamilyRetainedSource.live
    (6867465800156068235158248431+7631697331525521036810387456*j)) :
    let n := SparseOwnerReturns.source (53135+59049*j)
    let v := 3341921402196181485968975871+3713820117856140824697372672*j
    0<v ∧ v<n ∧ v%3=0 ∧ OneFamilyRetainedSource.Keep v ∧ shortcutStep^[90] v=shortcutStep^[54] n := kept_core j original

theorem source_label {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) (j : ℕ)
    (original : OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j))
    (earlier : ∀ y : ℕ, 0<y → y<SparseOwnerReturns.source (53135+59049*j) →
      OneFamilyRetainedSource.Keep y → (P y ↔ P 1)) :
    P (SparseOwnerReturns.source (53135+59049*j)) ↔ P 1 := label_core inv j original earlier

theorem cofinal_guard (L : ℕ) : ∃ j t : ℕ, L<j ∧
    let m := 53135+59049*j
    m=8+9*t ∧ t%512=141 ∧ OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j) ∧
    OneFamilyRetainedSource.live (SparseOwnerReturns.source m) ∧ OneFamilyRetainedSource.Keep (SparseOwnerReturns.source m) ∧
    ¬SparseOwnerReturns.Covered m ∧ m%59049=53135 := by
  obtain ⟨j,h,large,big,hs⟩:=shape L
  have addr:=address j h big hs
  have valid:=shape_live j h hs
  obtain ⟨alive,kept⟩:=original_fibre j valid
  have index:=Nat.mod_add_div j 512
  rw [addr] at index
  have binary : (owner j)%512=253 := by dsimp [owner]; omega
  refine ⟨j,5903+6561*j,large,by omega,?_,valid,alive,kept,misses _ binary,by omega⟩
  omega

#print axioms kept_visitor
#print axioms source_label
#print axioms cofinal_guard
end CollatzConjecture.OneFamilyRowThreeRetainedVisitor
