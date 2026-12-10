import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! The normalized lower guard has no uniform finite raw read depth, even
on the actual surviving original row-13 source.  This is not a theorem
about the outcome of the complete replacement policy. -/
namespace CollatzConjecture.TriplingRow13UnboundedSelectorRead

open Function TriplingBinarySurvivalRays
open TriplingOneFamilySparseRequests TriplingMersenneSupport

/- The following private survival helpers are adapted from worker 213's
local RowThirteenExceptionalSurvival source, SHA256
608de224c1a9c227e531526dffb80e82898766126b469eb00dd25c7106f904ce.
That local module is not a hosted dependency. Only the necessary growth
and triple-source proofs are reproduced here, over the landed
TriplingBinarySurvivalRays API. -/

private theorem nonfalling_prefix {a s m : ℕ}
    (ok : ∀ index : Fin (m + 1),
      s = 2 ^ index.val * (s / 2 ^ index.val) ∧
      a ≤ (shortcutStep^[index.val]) a ∧
      s ≤ shortcutSlope index.val a * (s / 2 ^ index.val))
    (p i : ℕ) (hi : i ≤ m) : a + s * p ≤ (shortcutStep^[i]) (a + s * p) := by
  obtain ⟨div,low,slope⟩ := ok ⟨i, by omega⟩
  change s = 2 ^ i * (s / 2 ^ i) at div
  change a ≤ (shortcutStep^[i]) a at low
  change s ≤ shortcutSlope i a * (s / 2 ^ i) at slope
  have eqn : a + s * p = a + 2 ^ i * ((s / 2 ^ i) * p) := by
    calc
      a + s * p = a + (2 ^ i * (s / 2 ^ i)) * p := by rw [←div]
      _ = _ := by ring
  have traj := shortcutIterate_add_pow i a ((s / 2 ^ i) * p)
  rw [←eqn] at traj
  rw [traj, ←Nat.mul_assoc]
  exact Nat.add_le_add low (Nat.mul_le_mul_right p slope)

private theorem bit_cost (w : ℕ) (hw : 0 < w) : (2:ℕ)^w.size ≤ 2*w := by
  cases e : w.size with
  | zero => simpa only [pow_zero] using (show 1 ≤ 2*w by omega)
  | succ s =>
    have bound : 2^s ≤ w := by
      by_contra! hn
      have hs := Nat.size_le.mpr hn
      omega
    rw [pow_succ]; omega

/-- A fixed odd cofactor satisfies the survival buffer on the whole exponent tail. -/
private theorem eventual_growth (h w : ℕ) (large : 2*w.size ≤ h) : 2^h*w ≤ 3^h := by
  have cap : w ≤ (2:ℕ)^w.size := Nat.le_of_lt (Nat.size_le.mp (le_refl w.size))
  have base : (2:ℕ)^(2*w.size)*2^w.size ≤ 3^(2*w.size) := by
    rw [pow_mul (2:ℕ) 2 w.size,pow_mul (3:ℕ) 2 w.size,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  rw [pow_add (2:ℕ) (2*w.size) j,pow_add (3:ℕ) (2*w.size) j]
  calc
    2^(2*w.size)*2^j*w ≤ 2^(2*w.size)*2^j*2^w.size := Nat.mul_le_mul_left _ cap
    _ = (2^(2*w.size)*2^w.size)*2^j := by ring
    _ ≤ _ := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) j)

private theorem at_crest {n m h c w : ℕ} (hw : 0 < w)
    (early : ∀ i ≤ m, n ≤ shortcutStep^[i] n)
    (land : shortcutStep^[m] n=2^(h+c)*w-1) (bits : n < 2^(h+c)*w)
    (double : 2*n < 3^c*(2^h*w)) (growth : 2^h*w ≤ 3^h) : Survives n := by
  apply survives_crest (d:=w.size) hw early land
  · rw [pow_add]
    exact bits.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.size_le.mp (le_refl w.size))))
  · have strong : 2^w.size*n < 3^(h+c)*w := by
      calc
        2^w.size*n ≤ (2*w)*n := Nat.mul_le_mul_right n (bit_cost w hw)
        _ = (2*n)*w := by ring
        _ < (3^c*(2^h*w))*w := Nat.mul_lt_mul_of_pos_right double hw
        _ ≤ (3^c*3^h)*w := Nat.mul_le_mul_right w (Nat.mul_le_mul_left _ growth)
        _ = _ := by rw [pow_add]; ring
    omega

private theorem triple_old_E (k h w : ℕ) (hw : 0 < w) (f : 2^h*w=17+243*k)
    (growth : 2^h*w ≤ 3^h) : Survives (39+576*k) := by
  refine at_crest (m:=4) (c:=2) hw ?_ ?_ ?_ ?_ growth
  · exact nonfalling_prefix (a:=39) (s:=576) (m:=4) (by decide +kernel) k
  · rw [show 39+576*k=39+2^4*(36*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[4] 39=67 by decide,show shortcutSlope 4 39=27 by decide,
      show (2:ℕ)^(h+2)*w=4*(2^h*w) by ring,f]
    omega
  · rw [show (2:ℕ)^(h+2)*w=4*(2^h*w) by ring,f]; omega
  · rw [f]; omega

private theorem three_mod_four (i : ℕ) : 3^i % 4 = 1 ∨ 3^i % 4 = 3 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases ih with hi | hi
    · right; simp [pow_succ, Nat.mul_mod, hi]
    · left; simp [pow_succ, Nat.mul_mod, hi]

private theorem seed (C h : ℕ) (hc : 5 ≤ C) (hh : 96 ≤ h) :
    ∃ w k : ℕ, 0 < w ∧ w < 4*3^(C+5) ∧ w%2=1 ∧ 0 < k ∧
      3^C ∣ k ∧ 2^h*w=17+243*k ∧ (3^(h+2)*w)%4=1 := by
  let A : ℕ := 2^h
  let M : ℕ := 3^(C+5)
  let q : ℕ := 3^(h+2)
  have ap : 0 < A := by dsimp [A]; positivity
  have mp : 0 < M := by dsimp [M]; positivity
  have al : 17 < A := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 5 ≤ h by omega)
    norm_num at this
    exact lt_of_lt_of_le (by decide : 17 < (2:ℕ)^5) this
  have ml : 17 < M := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (3:ℕ)) (show 3 ≤ C+5 by omega)
    exact lt_of_lt_of_le (by decide : 17 < (3:ℕ)^3) this
  have cop : (A*4).Coprime M := by
    dsimp [A,M]
    rw [show (2:ℕ)^h*4 = 2^(h+2) by rw [pow_add]; rfl]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  let r := Nat.chineseRemainder cop (A*q) 17
  have rb : r.val < (A*4)*M := Nat.chineseRemainder_lt_mul cop (A*q) 17 (by positivity) (by positivity)
  have ra : r.val % A = 0 := by
    have z := r.property.1.of_dvd (show A ∣ A*4 from dvd_mul_right A 4)
    change r.val % A = (A*q)%A at z
    simpa using z
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero ra
  have wb : w < 4*M := by nlinarith
  have wm : Nat.ModEq 4 w q := by
    apply Nat.ModEq.mul_left_cancel' (by omega : A ≠ 0)
    simpa only [hw] using r.property.1
  have wq : w%4=q%4 := wm
  have odd : w%2=1 := by
    have qfour := three_mod_four (h+2)
    change q%4=1 ∨ q%4=3 at qfour
    omega
  have wp : 0 < w := by omega
  have zl : 17 < r.val := by rw [hw]; nlinarith
  have rm : Nat.ModEq M 17 (A*w) := by simpa only [hw] using r.property.2.symm
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (show 17 ≤ A*w by nlinarith)).mp rm
  have eqn : A*w=17+M*t := by omega
  have tp : 0 < t := by nlinarith
  have ms : M=243*3^C := by dsimp [M]; rw [pow_add]; ring
  have physical : A*w=17+243*(3^C*t) := by rw [eqn,ms]; ring
  have phase : (q*w)%4=1 := by
    rw [Nat.mul_mod,wq]
    rcases three_mod_four (h+2) with hq | hq
    · change q%4=1 at hq; simp [hq]
    · change q%4=3 at hq; simp [hq]
  exact ⟨w,3^C*t,wp,wb,odd,by positivity,dvd_mul_right _ _,physical,phase⟩

/-- Height sufficient for both the prescribed raw binary precision and
complete inclusive binary-horizon source survival. -/
def threshold (a c : ℕ) : ℕ := max 96 (max a (2*(6*3^(max c 5+5)).size))

/-- A pair with the same raw input residues and opposite normalized lower
guards.  Odd cofactors make h the exact external binary height. -/
structure Counterpair (a c h : ℕ) where
  w0 : ℕ
  w1 : ℕ
  k0 : ℕ
  k1 : ℕ
  positive_w0 : 0 < w0
  positive_w1 : 0 < w1
  bound_w0 : w0 < 4*3^(max c 5+5)
  bound_w1 : w1 < 6*3^(max c 5+5)
  odd_w0 : w0%2=1
  odd_w1 : w1%2=1
  positive_k0 : 0 < k0
  positive_k1 : 0 < k1
  difference_w : w1=w0+2*3^(max c 5+5)
  difference_k : k1=k0+2^(h+1)*3^(max c 5)
  ternary_k0 : 3^(max c 5) ∣ k0
  ternary_k1 : 3^(max c 5) ∣ k1
  shape0 : 2^h*w0=17+243*k0
  shape1 : 2^h*w1=17+243*k1
  same_binary : k0%2^a=k1%2^a
  same_ternary : k0%3^c=k1%3^c
  guard0 : (3^(h+2)*w0)%4=1
  guard1 : (3^(h+2)*w1)%4=3
  survival0 : Survives (39+576*k0)
  survival1 : Survives (39+576*k1)

/-- Every height above the explicit threshold has such an actual-survival
counterpair; no existential CRT premises remain. -/
theorem every_height (a c h : ℕ) (large : threshold a c ≤ h) :
    Nonempty (Counterpair a c h) := by
  let C := max c 5
  let M := 3^(C+5)
  have hc : 5 ≤ C := le_max_right _ _
  have hh : 96 ≤ h := (le_max_left _ _).trans large
  have ha : a ≤ h := (le_max_left a _).trans ((le_max_right _ _).trans large)
  have hs : 2*(6*M).size ≤ h := (le_max_right a _).trans ((le_max_right _ _).trans large)
  obtain ⟨w,k,wp,wb,wo,kp,kdiv,shape,guard⟩ := seed C h hc hh
  let w' := w+2*M
  let k' := k+2^(h+1)*3^C
  have mp : 0 < M := by dsimp [M]; positivity
  have ms : M=243*3^C := by dsimp [M]; rw [pow_add]; ring
  have w'p : 0 < w' := by dsimp [w']; omega
  have w'b : w' < 6*M := by dsimp [w']; omega
  have w'o : w'%2=1 := by dsimp [w']; simp [Nat.add_mod,wo]
  have k'p : 0 < k' := by dsimp [k']; omega
  have k'div : 3^C ∣ k' := dvd_add kdiv (dvd_mul_left _ _)
  have shape' : 2^h*w'=17+243*k' := by
    dsimp only [w',k']
    rw [Nat.mul_add,shape,ms,pow_succ]
    ring
  have db : 2^a ∣ 2^(h+1)*3^C :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have sameb : k%2^a=k'%2^a := by
    dsimp [k']; rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd db]; simp
  have dc : 3^c ∣ 3^C := pow_dvd_pow 3 (le_max_left _ _)
  have samet : k%3^c=k'%3^c := by
    rw [Nat.mod_eq_zero_of_dvd (dvd_trans dc kdiv),Nat.mod_eq_zero_of_dvd (dvd_trans dc k'div)]
  have shift : (3^(h+2)*(2*M))%4=2 := by
    rcases three_mod_four (h+2) with hq | hq <;>
      rcases three_mod_four (C+5) with hm | hm <;>
      simp [M,Nat.mul_mod,hq,hm]
  have guard' : (3^(h+2)*w')%4=3 := by
    dsimp [w']; rw [Nat.mul_add,Nat.add_mod,guard,shift]
  have size0 : 2*w.size ≤ h :=
    (Nat.mul_le_mul_left 2 (Nat.size_le_size (show w≤6*M by omega))).trans hs
  have size1 : 2*w'.size ≤ h :=
    (Nat.mul_le_mul_left 2 (Nat.size_le_size (by omega : w'≤6*M))).trans hs
  have s0 := triple_old_E k h w wp shape
    (eventual_growth h w size0)
  have s1 := triple_old_E k' h w' w'p shape'
    (eventual_growth h w' size1)
  exact ⟨⟨w,w',k,k',wp,w'p,wb,w'b,wo,w'o,kp,k'p,rfl,rfl,kdiv,k'div,
    shape,shape',sameb,samet,guard,guard',s0,s1⟩⟩

/-- The physical fourth ordinary value and the exact source price test. -/
theorem fourth_and_price (k : ℕ) :
    shortcutStep^[4] (39+576*k)=4*(17+243*k)-1 ∧
      1 < 4*(17+243*k)-1 ∧ 4*(17+243*k)-1 < 2*(39+576*k)+1 := by
  constructor
  · rw [show 39+576*k=39+2^4*(36*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[4] 39=67 by decide,show shortcutSlope 4 39=27 by decide]
    omega
  · omega

/-- Literal original row-13 coordinates, including its original parent. -/
theorem original_coordinates (k : ℕ) (hk : 0 < k) :
    615+576*(k-1)=39+576*k ∧ 154+144*(k-1)=10+144*k := by omega

/-- The unchanged first request in the accepted original 18,822-entry table. -/
def row13 : RequestRay := ⟨615,576,154,144⟩

theorem actual_row13_request : row13 ∈ paperRequests := by
  exact List.mem_of_getElem? (show paperRequests[0]?=some row13 from rfl)

private theorem no_drop (n f x : ℕ)
    (bound : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have low : n ≤ x := by simpa using bound 0 (by omega)
    simp [drops,Nat.not_lt.mpr low]
  | succ f ih =>
    have low : n ≤ x := by simpa using bound 0 (by omega)
    have next : drops n f (shortcutStep x)=false := ih _ (by
      intro i hi
      simpa only [iterate_succ_apply] using bound (i+1) (by omega))
    simp [drops,Nat.not_lt.mpr low,next]

/-- Actual original-S membership from this literal request and the complete
source survival test; no SourceRule or incidence premise is assumed. -/
theorem original_support (k : ℕ) (hk : 0 < k) (hs : Survives (39+576*k)) :
    S (10+144*k) := by
  obtain ⟨source_eq,parent_eq⟩ := original_coordinates k hk
  have se : source row13 (k-1)=39+576*k := source_eq
  have pe : parent row13 (k-1)=10+144*k := parent_eq
  change sparse Nat.size paperRequests (10+144*k)=true
  rw [←pe]
  apply sparse_of_request actual_row13_request (by decide)
  · rw [pe]; omega
  · rw [se]
    exact no_drop _ _ _ hs

/-- Both counterexample parents are in the exact original sparse support. -/
theorem every_height_supported (a c h : ℕ) (large : threshold a c ≤ h) :
    ∃ p : Counterpair a c h, S (10+144*p.k0) ∧ S (10+144*p.k1) := by
  obtain ⟨p⟩ := every_height a c h large
  exact ⟨p,original_support _ p.positive_k0 p.survival0,
    original_support _ p.positive_k1 p.survival1⟩

/-- No predicate of fixed raw binary and ternary residues reproduces the
prefix-four normalized lower guard on every actual surviving row-13 input.
This does not assert that the complete replacement policy differs. -/
theorem no_fixed_raw_predicate (a c : ℕ) :
    ¬ ∃ R : ℕ → ℕ → Prop, ∀ h k w : ℕ,
      threshold a c ≤ h → 0 < k → 0 < w → w%2=1 →
      3^(max c 5) ∣ k → 2^h*w=17+243*k → Survives (39+576*k) →
      S (10+144*k) → (R (k%2^a) (k%3^c) ↔ (3^(h+2)*w)%4=1) := by
  rintro ⟨R,correct⟩
  obtain ⟨p,s0,s1⟩ := every_height_supported a c (threshold a c) le_rfl
  have yes := (correct _ p.k0 p.w0 le_rfl p.positive_k0 p.positive_w0
    p.odd_w0 p.ternary_k0 p.shape0 p.survival0 s0).mpr p.guard0
  rw [p.same_binary,p.same_ternary] at yes
  have bad := (correct _ p.k1 p.w1 le_rfl p.positive_k1 p.positive_w1
    p.odd_w1 p.ternary_k1 p.shape1 p.survival1 s1).mp yes
  rw [p.guard1] at bad
  contradiction

#print axioms every_height
#print axioms fourth_and_price
#print axioms original_coordinates
#print axioms actual_row13_request
#print axioms original_support
#print axioms every_height_supported
#print axioms no_fixed_raw_predicate
end CollatzConjecture.TriplingRow13UnboundedSelectorRead
