import Collatz.Community.Ledger.Profile214F6TernaryPurchases
import Collatz.Community.Ledger.TriplingMersenneCofactorPurchase

/-! # The exact original price of the published Mersenne gate

For `B = parent z = 7951690+573308928z` and its helper `C = helper z = 4188538+301989888z`
(`TriplingProfile214MersennePurchase`), write `745472+53747712z = 2^E*w` with `w` odd.
For `E ≥ 8192` and `w ≤ 2^(E/256)` the strict original rank comparison
`V C < V B` holds exactly on the ternary language `PaysAt z` (125 canonical classes,
1172893 of the 4782969 residues mod 3^14). The parent is always sparse (request row 1).
The helper is sparse exactly on `PaysAt`, decided row by row on all 18,822 original
requests: 18,438 are congruence-incompatible, 99 contract by a signed clock and 285 reach
one of the three negative cycles (lengths 1, 3, 11) with a positive growth reserve.
The signed replay and trie machinery is reused from `Profile214F6TernaryPurchases`. -/

namespace CollatzConjecture.MersenneGateRequest

open Function F6SignedReplay
open TriplingOneFamilySparseRequests (RequestRay source)

abbrev mass (z : ℕ) : ℕ := 91+6561*z

def index (z : ℕ) : ℕ := 29087+2097152*z
def base (row : RequestRay) : ℕ := row.parentBase / 144
def stride (row : RequestRay) : ℕ := row.parentStride / 144
def factor (row : RequestRay) : ℕ := (stride row).gcd 2097152
def period (row : RequestRay) : ℕ := stride row / factor row
def scale (row : RequestRay) : ℕ := 2097152 / factor row

def compatible (row : RequestRay) : Prop := base row % factor row = 29087 % factor row
instance (row : RequestRay) : Decidable (compatible row) := inferInstanceAs (Decidable (_ = _))

def displacement (row : RequestRay) : ℤ := ((base row : ℤ)-29087)/(factor row : ℤ)
def residue (row : RequestRay) : ℕ :=
  ((displacement row * Int.gcdA (scale row) (period row)) % (period row : ℤ)).toNat

def denom (row : RequestRay) : ℕ := period row * 6561
def coeff (row : RequestRay) : ℕ := row.sourceStride * scale row
def center (row : RequestRay) : ℤ :=
  (denom row : ℤ)*row.sourceBase-(row.sourceStride : ℤ)*displacement row*6561-
    (coeff row : ℤ)*91

def Geometry (row : RequestRay) : Prop :=
  row.parentBase % 144 = 10 ∧ row.parentStride % 144 = 0 ∧ 0 < stride row ∧
    base row ≤ 3772076195658
instance (row : RequestRay) : Decidable (Geometry row) := inferInstanceAs (Decidable (_ ∧ _))

def Candidate (row : RequestRay) : Prop :=
  0 < period row ∧ residue row < period row ∧ period row ∣ (4782969:ℕ) ∧
  3^(Nat.log 3 (period row)) = period row ∧
  index (residue row) ≡ base row [MOD stride row]
instance (row : RequestRay) : Decidable (Candidate row) := inferInstanceAs (Decidable (_ ∧ _))

def SourceBounds (row : RequestRay) : Prop :=
  0 < denom row ∧ (denom row : ℤ)%2=1 ∧ denom row ≤ coeff row ∧ coeff row < 262144*denom row ∧
  -81*(denom row : ℤ) < center row ∧ center row < 81*(denom row : ℤ)
instance (row : RequestRay) : Decidable (SourceBounds row) := inferInstanceAs (Decidable (_ ∧ _))

/-- The three negative cycles of the signed reference map, entered at a dip-free phase. -/
inductive Cycle where
  | one | three | eleven
  deriving DecidableEq

def cycleLength : Cycle → ℕ
  | .one => 1 | .three => 3 | .eleven => 11
def cycleOdds : Cycle → ℕ
  | .one => 1 | .three => 2 | .eleven => 7
def cycleState (den : ℤ) : Cycle → ℤ
  | .one => -den | .three => -5*den | .eleven => -17*den
def cycleBlock : Cycle → ℕ
  | .one => 121 | .three => 18 | .eleven => 121
def cycleLaps : Cycle → ℕ
  | .one => 121 | .three => 6 | .eleven => 11

inductive SignedClock where
  | contract (clock : ℕ)
  | grow (preperiod : ℕ) (kind : Cycle)
  | unresolved
  deriving DecidableEq

def seek (den : ℤ) : ℕ → ℕ → ℤ → ℕ → SignedClock
  | 0, _, _, _ => .unresolved
  | fuel+1, i, z, s =>
    if s < 2^i then .contract i
    else if z = -den then .grow i .one
    else if z = -5*den then .grow i .three
    else if z = -17*den then .grow i .eleven
    else seek den fuel (i+1) (reference den z) ((if z%2=0 then 1 else 3)*s)

def clock (row : RequestRay) : SignedClock := seek (denom row) 50 0 (center row) 1

def ClockValid (den z : ℤ) : SignedClock → Prop
  | .contract i => i ≤ 44 ∧ slope den i z < 2^i
  | .grow pre kind =>
    let p := cycleLength kind
    let origin := (reference den)^[pre] z
    pre ≤ 32 ∧ origin = cycleState den kind ∧ (reference den)^[p] origin = origin ∧
    slope den p origin = 3^(cycleOdds kind) ∧
    ∀ i : Fin (pre+p+1), 2^(i:ℕ) ≤ slope den i z
  | .unresolved => False

instance (den z : ℤ) (claim : SignedClock) : Decidable (ClockValid den z claim) := by
  cases claim <;> unfold ClockValid <;> infer_instance

def Valid (row : RequestRay) : Prop :=
  Geometry row ∧ (if compatible row then
    Candidate row ∧ SourceBounds row ∧ ClockValid (denom row) (center row) (clock row)
    else True)
instance (row : RequestRay) : Decidable (Valid row) := inferInstanceAs (Decidable (_ ∧ _))

theorem candidate_valid {row : RequestRay} (valid : Valid row) (hit : compatible row) :
    Candidate row ∧ SourceBounds row ∧ ClockValid (denom row) (center row) (clock row) := by
  simpa only [if_pos hit] using valid.2

theorem index_shape (z : ℕ) : TriplingProfile214MersennePurchase.helper z = 10+144*index z := by
  dsimp [TriplingProfile214MersennePurchase.helper, index]
  omega

theorem parent_shape {row : RequestRay} (ok : Geometry row) (t : ℕ) :
    TriplingOneFamilySparseRequests.parent row t = 10+144*(base row+stride row*t) := by
  have a := Nat.mod_add_div row.parentBase 144
  have b := Nat.mod_add_div row.parentStride 144
  rw [ok.1, ← base] at a
  rw [ok.2.1, zero_add, ← stride] at b
  unfold TriplingOneFamilySparseRequests.parent
  rw [← a, ← b]
  ring

theorem occurrence_iff {row : RequestRay} (ok : Geometry row) (j t : ℕ) :
    TriplingOneFamilySparseRequests.parent row t = TriplingProfile214MersennePurchase.helper j ↔ base row+stride row*t = index j := by
  rw [parent_shape ok, index_shape]
  omega

private theorem factorizations {row : RequestRay} :
    factor row*period row = stride row ∧ factor row*scale row = 2097152 := by
  unfold period scale factor
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

theorem compatible_of_occurrence {row : RequestRay} {j t : ℕ}
    (occur : base row+stride row*t = index j) : compatible row := by
  obtain ⟨dEq,cEq⟩ := factorizations (row := row)
  have eq := congrArg (· % factor row) occur
  unfold index at eq
  rw [← dEq, ← cEq] at eq
  simpa [compatible, Nat.mul_assoc] using eq

theorem incidence_iff {row : RequestRay} {j : ℕ} (ok : Geometry row) (cand : Candidate row)
    (large : base row ≤ index j) :
    (∃ t, base row+stride row*t = index j) ↔ j%period row=residue row := by
  have md : 0 < stride row := ok.2.2.1
  have candidateMod : index (residue row) ≡ base row [MOD stride row] := cand.2.2.2.2
  have cancel : (index j ≡ index (residue row) [MOD stride row]) ↔
      (j ≡ residue row [MOD period row]) := by
    unfold index
    rw [Nat.ModEq.add_iff_left (Nat.ModEq.refl 29087)]
    constructor
    · exact Nat.ModEq.cancel_left_div_gcd md
    · intro same
      have c := same.mul_left' 2097152
      have dv : stride row ∣ 2097152 * period row := by
        obtain ⟨deq,ceq⟩ := factorizations (row := row)
        refine ⟨scale row,?_⟩
        rw [← deq, ← ceq]
        ring
      exact c.of_dvd dv
  constructor
  · rintro ⟨t, ht⟩
    have congr : index j ≡ base row [MOD stride row] := by
      rw [← ht]
      simp [Nat.ModEq]
    have hit := cancel.mp (congr.trans candidateMod.symm)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt cand.2.1] at hit
  · intro hit
    have modulo : j ≡ residue row [MOD period row] := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt cand.2.1]
    have congr := (cancel.mpr modulo).trans candidateMod
    obtain ⟨t, q⟩ := (Nat.modEq_iff_dvd' large).mp congr.symm
    exact ⟨t, by omega⟩

theorem source_equation {row : RequestRay} {j t : ℕ} (hit : compatible row)
    (occur : base row+stride row*t = index j) :
    (denom row : ℤ)*(source row t : ℤ) = (coeff row : ℤ)*(mass j : ℤ)+center row := by
  obtain ⟨deq,ceq⟩ := factorizations (row := row)
  have fp : (factor row : ℤ) ≠ 0 := by
    have po := Nat.gcd_pos_of_pos_right (stride row) (show 0 < (2097152:ℕ) by decide)
    exact_mod_cast po.ne'
  have off : (factor row : ℤ) * displacement row = (base row : ℤ)-29087 := by
    have h : 29087 ≡ base row [MOD factor row] := hit.symm
    unfold displacement
    have dvd : (factor row : ℤ) ∣ (base row : ℤ)-29087 := by
      simpa only [Nat.cast_ofNat] using h.dvd
    exact (mul_comm _ _).trans (Int.ediv_mul_cancel dvd)
  have zEq : (displacement row : ℤ)+(period row : ℤ)*t = (scale row : ℤ)*j := by
    apply (mul_left_cancel₀ fp)
    have dz : (factor row : ℤ)*(period row : ℤ)=(stride row : ℤ) := by exact_mod_cast deq
    have cz : (factor row : ℤ)*(scale row : ℤ)=2097152 := by exact_mod_cast ceq
    have occ : (base row : ℤ)+(stride row : ℤ)*t=29087+2097152*(j:ℤ) := by
      unfold index at occur
      exact_mod_cast occur
    rw [mul_add, off, ← mul_assoc, dz, ← mul_assoc, cz]
    linarith only [occ]
  have multi := congrArg (fun x : ℤ => x*((row.sourceStride : ℤ)*6561)) zEq
  simp only [denom, coeff, center, source, mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [multi]

end CollatzConjecture.MersenneGateRequest
namespace CollatzConjecture.MersenneGateRequest

open Function F6SignedReplay
open TriplingOneFamilySparseRequests (RequestRay source drops)

private theorem shortcut_pos {n : ℕ} (pos : 0 < n) : 0 < shortcutStep n := by
  by_cases p : n%2=0
  · rw [TowerJumpIsCollatz.ss_even _ p]; omega
  · rw [TowerJumpIsCollatz.ss_odd _ (by omega)]; omega

theorem drops_false_iff {n y f : ℕ} (pos : 0 < y) :
    drops n f y = false ↔ ∀ i ≤ f, n ≤ shortcutStep^[i] y := by
  induction f generalizing y with
  | zero => simp [drops, pos]
  | succ f ih =>
    rw [drops, Bool.or_eq_false_iff, ih (shortcut_pos pos)]
    simp only [decide_eq_false_iff_not, pos, true_and, Nat.not_lt]
    constructor
    · rintro ⟨start, later⟩ i hi
      cases i with
      | zero => exact start
      | succ i => rw [iterate_succ_apply]; exact later i (by omega)
    · intro all
      refine ⟨all 0 (by omega), fun i hi => ?_⟩
      rw [← iterate_succ_apply]
      exact all (i+1) (by omega)

def Phase (z h w : ℕ) : Prop :=
  mass z = 2^h*w ∧ 8179 ≤ h ∧ Odd w ∧ 1 ≤ w ∧ w ≤ 2^((h+13)/256)

theorem phase_mass_bounds {z h w : ℕ} (ph : Phase z h w) :
    2^h ≤ mass z ∧ mass z ≤ 2^(h+(h+13)/256) := by
  obtain ⟨eq,_,_,pos,up⟩ := ph
  rw [eq, pow_add]
  exact ⟨Nat.le_mul_of_pos_right _ pos,Nat.mul_le_mul_left _ up⟩

theorem phase_index_large {z h w : ℕ} (ph : Phase z h w) : 3772076195658 < index z := by
  have big : (3772076195658:ℕ) < 2^42 := by decide +kernel
  have mid := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 42 ≤ h from le_trans (by decide) ph.2.1)
  have l := (big.trans_le mid).trans_le (phase_mass_bounds ph).1
  unfold index mass at *
  omega

private theorem source_lifetime {row : RequestRay} {z h w t : ℕ} (ph : Phase z h w)
    (bounds : SourceBounds row)
    (eq : (denom row : ℤ)*(source row t : ℤ) = (coeff row : ℤ)*(mass z : ℤ)+center row) :
    h ≤ (source row t).size ∧ (source row t).size ≤ h+((h+13)/256+19) ∧ 3^44 < source row t := by
  obtain ⟨denPos,_,ale,aup,blo,bhi⟩ := bounds
  obtain ⟨massLo,massHi⟩ := phase_mass_bounds ph
  have massPos : 0 < mass z := lt_of_lt_of_le (by positivity) massLo
  have denZ : (0:ℤ) < (denom row : ℤ) := by exact_mod_cast denPos
  have aloZ : (denom row : ℤ) ≤ (coeff row : ℤ) := by exact_mod_cast ale
  have aupZ : (coeff row : ℤ) ≤ 262144*(denom row : ℤ) := by exact_mod_cast aup.le
  have massZ : (0:ℤ) < (mass z : ℤ) := by exact_mod_cast massPos
  have lowerMul := mul_le_mul_of_nonneg_right aloZ massZ.le
  have upperMul := mul_le_mul_of_nonneg_right aupZ massZ.le
  have m81 : (81:ℤ) ≤ 262144*(mass z : ℤ) := by omega
  have ylo : (mass z : ℤ)-81 < (source row t : ℤ) := by
    apply lt_of_mul_lt_mul_left _ denZ.le
    linarith only [eq,blo,lowerMul]
  have yhi : (source row t : ℤ) < 524288*(mass z : ℤ) := by
    apply lt_of_mul_lt_mul_left _ denZ.le
    have extra := mul_le_mul_of_nonneg_left m81 denZ.le
    linarith only [eq,bhi,upperMul,extra]
  have yhiNat : source row t < 524288*mass z := by exact_mod_cast yhi
  have powGap : 2^(h-1)+81 ≤ 2^h := by
    have before : 7 ≤ h-1 := by have := ph.2.1; omega
    have pos81 := (show (81:ℕ) ≤ 2^7 by decide).trans
      (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) before)
    nth_rw 2 [show h = (h-1)+1 by have := ph.2.1; omega]
    rw [pow_succ]
    omega
  have lowNat : 2^(h-1) < source row t := by
    have hcast : (2:ℤ)^(h-1)+81 ≤ (mass z : ℤ) := by exact_mod_cast powGap.trans massLo
    exact_mod_cast (show (2:ℤ)^(h-1) < (source row t : ℤ) by linarith only [hcast,ylo])
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.lt_size.mpr (Nat.le_of_lt lowNat)
    have := ph.2.1
    omega
  · apply Nat.size_le.mpr
    rw [show h+((h+13)/256+19) = (h+(h+13)/256)+19 by omega, pow_add]
    exact yhiNat.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left 524288 massHi)
  · have n : 70 ≤ h-1 := by have := ph.2.1; omega
    have c : (3:ℕ)^44 < 2^70 := by decide +kernel
    exact (c.trans_le (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) n)).trans lowNat

private theorem cycle_reserves {den z : ℤ} {a : ℕ} {kind : Cycle}
    (certificate : ClockValid den z (.grow a kind)) {h : ℕ} (big : 8179 ≤ h) :
    (∀ i, 2^i ≤ slope den i z) ∧ 2^h*2^((h+13)/256+19) ≤ slope den h z := by
  obtain ⟨aBound,_,back,s,checks⟩ := certificate
  have lp : 0 < cycleLength kind := by cases kind <;> decide
  have expands : 2^(cycleLength kind) ≤ slope den (cycleLength kind) ((reference den)^[a] z) := by
    rw [s]; cases kind <;> decide
  have all := stays_above lp back expands (fun i hi => checks ⟨i, Nat.lt_succ_of_le hi⟩)
  have product : cycleLength kind * cycleLaps kind = cycleBlock kind := by cases kind <;> decide
  obtain ⟨backMany,slopeMany⟩ := periodic_power back (cycleLaps kind)
  rw [product] at backMany slopeMany
  have evenBigger : 2^(cycleBlock kind+1) ≤ slope den (cycleBlock kind) ((reference den)^[a] z) := by
    rw [slopeMany,s]
    cases kind <;> decide +kernel
  have a_le : a ≤ h := by omega
  have room : (h+13)/256+19 ≤ (h-a)/cycleBlock kind := by
    cases kind <;> simp only [cycleBlock] <;> omega
  have blockPos : 0 < cycleBlock kind := by cases kind <;> decide
  refine ⟨all, ?_⟩
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) room)).trans ?_
  exact slope_reserve blockPos a_le backMany evenBigger all

def growing (row : RequestRay) : Prop := ∃ a kind, clock row = .grow a kind

theorem survives_iff {row : RequestRay} {z h w t : ℕ} (valid : Valid row)
    (ph : Phase z h w) (occur : base row+stride row*t = index z) :
    drops (source row t) (source row t).size (source row t) = false ↔ growing row := by
  have hit := compatible_of_occurrence occur
  obtain ⟨_,bounds,checked⟩ := candidate_valid valid hit
  have eq := source_equation hit occur
  obtain ⟨fuelLo,fuelHi,large⟩ := source_lifetime ph bounds eq
  have positive : 0 < source row t := lt_of_le_of_lt (by decide) large
  have delta : (denom row : ℤ)*(source row t : ℤ) = center row+2^h*((coeff row : ℤ)*w) := by
    rw [eq, ph.1]
    push_cast
    ring
  rw [drops_false_iff positive]
  unfold growing
  cases evaluation : clock row with
  | unresolved => rw [evaluation] at checked; exact False.elim checked
  | contract i =>
    rw [evaluation] at checked
    obtain ⟨depth,smaller⟩ := checked
    have clock_le : i ≤ h := by have := ph.2.1; omega
    have lim : 3^i < source row t :=
      (Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) depth).trans_lt large
    have fell := contracts bounds.2.1 delta clock_le smaller lim
    constructor
    · intro live
      exact False.elim ((Nat.not_le_of_gt fell) (live i (clock_le.trans fuelLo)))
    · rintro ⟨a,kind,bad⟩; cases bad
  | grow a kind =>
    rw [evaluation] at checked
    obtain ⟨all,save⟩ := cycle_reserves checked ph.2.1
    constructor
    · exact fun _ => ⟨a,kind,rfl⟩
    · intro _ i hi
      exact live_of_reserve bounds.2.1 delta (fun i _ => all i) save (by omega)

end CollatzConjecture.MersenneGateRequest

namespace CollatzConjecture.MersenneGateRequest

open TriplingOneFamilySparseRequests (RequestRay)
open TriplingMersenneSupport (chunks initialRequests paperRequests)
open OneFamilyPaperRequestBounds (decodeChunk)
open F6TernaryTrie (ResidueClass build contains_build)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private def ternary (r : RequestRay) : ResidueClass := (Nat.log 3 (period r),residue r)

private def rowClass (r : RequestRay) : List ResidueClass :=
  if compatible r then
    match clock r with
    | .grow _ _ => [ternary r]
    | _ => []
  else []

private structure Summary where
  classes : List ResidueClass
  contracts : ℕ
  oneCycles : ℕ
  threeCycles : ℕ
  elevenCycles : ℕ
  deriving DecidableEq, Inhabited

private def summarize : List RequestRay → Summary
  | [] => ⟨[],0,0,0,0⟩
  | r::rs =>
    let acc := summarize rs
    if compatible r then
      match clock r with
      | .contract _ => { acc with contracts := acc.contracts+1 }
      | .grow _ .one => { acc with classes := ternary r::acc.classes, oneCycles := acc.oneCycles+1 }
      | .grow _ .three => { acc with classes := ternary r::acc.classes, threeCycles := acc.threeCycles+1 }
      | .grow _ .eleven => { acc with classes := ternary r::acc.classes, elevenCycles := acc.elevenCycles+1 }
      | .unresolved => acc
    else acc

private theorem summarize_classes (rows : List RequestRay) :
    (summarize rows).classes = rows.flatMap rowClass := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hit : compatible r
    · cases ck : clock r with
      | grow a kind => cases kind <;> simp [summarize, rowClass, hit, ck, ih]
      | contract | unresolved => simp [summarize, rowClass, hit, ck, ih]
    · simp [summarize, rowClass, hit, ih]

private def certificates : List Summary := [
  ⟨[],1,0,0,0⟩,
  ⟨[(5,121),(6,174),(7,1839)],0,2,1,0⟩,
  ⟨[(8,6347),(8,1973),(8,515),(8,2702),(8,4889),(8,3431),(8,5618),(8,1244),(8,2216),(8,4403),(8,29),(8,2945),(8,5132),(8,758),(8,5861),(8,1487),(8,3674),(7,1381),(7,2110),(7,652),(7,895)],0,17,4,0⟩,
  ⟨[(7,1624),(7,1138),(7,1867),(7,409),(8,4646),(8,272),(8,2459),(8,1001),(8,3188),(8,5375),(8,1730),(8,3917),(8,3107),(8,5294),(8,920),(8,6023),(8,3836),(8,2378),(8,4565),(8,191),(8,677),(8,2864),(8,5051),(8,5780),(8,1406)],0,21,4,0⟩,
  ⟨[(8,4322),(8,6509),(8,2135),(9,5213)],3,4,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,960),(7,742),(7,904)],0,1,2,0⟩,
  ⟨[(10,7400),(10,48224)],0,2,0,0⟩,
  ⟨[(10,25625),(10,56243),(10,52112),(10,23681)],1,4,0,0⟩,
  ⟨[(10,4836),(10,44202),(10,24519)],0,3,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[],4,0,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[(8,979)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,54408),(10,34725),(10,15042)],1,3,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,4665),(9,11226),(9,17787)],2,3,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,34239),(10,53922),(10,21117),(10,1434),(10,40800)],0,5,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,879)],0,1,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,3183),(7,1183)],0,0,2,0⟩,
  ⟨[(10,55290)],0,1,0,0⟩,
  ⟨[(10,53103),(10,33420)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,14487)],0,1,0,0⟩,
  ⟨[(9,8655),(9,2094),(9,19590),(9,6468),(9,13029),(8,4290),(8,2103)],0,5,2,0⟩,
  ⟨[(8,6477)],0,0,1,0⟩,
  ⟨[(8,5262),(8,3804)],0,0,2,0⟩,
  ⟨[(8,78),(8,4452),(8,2265)],0,0,3,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(7,2146)],1,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,4377)],1,1,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,31457),(10,11774),(10,51140),(10,18335),(10,57701),(10,38018)],0,6,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,37289),(10,15419)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,99822)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,126066)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,34373),(10,14690),(10,54056),(10,27812),(10,8129),(10,47495),(10,40934),(10,21251),(10,1568)],0,9,0,0⟩,
  ⟨[(10,19064)],0,1,0,0⟩,
  ⟨[(10,58430),(10,38747),(10,12503),(10,51869),(10,32186),(10,5942),(10,45308),(10,3755),(10,43121),(10,23438),(9,15582),(10,36560),(10,16877),(10,49682),(10,29999),(10,10316)],0,16,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,4727)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,43364)],0,1,0,0⟩,
  ⟨[(10,49925)],0,1,0,0⟩,
  ⟨[(11,13071),(11,104925),(11,45876),(11,163974)],1,4,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,5727)],0,1,0,0⟩,
  ⟨[(8,1515),(8,5889)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,52950)],0,1,0,0⟩,
  ⟨[],5,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,2437),(8,5110),(8,2923),(8,736),(8,2194),(8,1951),(8,4138)],0,0,7,0⟩,
  ⟨[(8,3409),(8,2680),(8,493),(8,2842),(8,6244),(8,3328),(8,1141),(8,5515),(8,4786),(8,412)],0,0,10,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],4,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,574),(8,4948),(8,2761),(8,6406),(8,4219)],0,0,5,0⟩,
  ⟨[(8,1303),(8,5677),(8,5434),(8,1060),(8,4705),(8,2518),(8,331),(8,6163)],0,0,8,0⟩,
  ⟨[(8,3733),(8,5920),(8,3004),(8,5191)],0,0,4,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,925),(8,5299)],0,0,2,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(2,2),(2,5)],0,0,0,2⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,2454)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(7,1831)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,5991)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(7,769)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(8,1137),(8,3324)],0,2,0,0⟩,
  ⟨[(8,894),(8,3081),(8,5268)],2,3,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[(9,17447)],1,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,40205),(10,20522),(10,839)],0,3,0,0⟩,
  ⟨[(9,5619),(9,18741),(9,13638),(9,516),(9,2703),(9,15825),(9,9264),(10,41663)],0,8,0,0⟩,
  ⟨[(10,19793)],0,1,0,0⟩,
  ⟨[(9,10643)],0,1,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,28784),(10,9101)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,16635),(9,3513)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,52437),(11,124608),(11,65559),(11,6510)],0,4,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[(10,3837)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],3,0,0,0⟩,
  ⟨[(8,6375)],4,1,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[(10,46856),(10,9677),(10,49043)],1,3,0,0⟩,
  ⟨[(10,39809)],0,1,0,0⟩,
  ⟨[(10,47099),(10,33543)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,90263)],0,1,0,0⟩,
  ⟨[(10,46766),(10,53327),(10,13961)],0,3,0,0⟩,
  ⟨[(10,11045),(10,56972),(10,21980),(10,2297)],0,4,0,0⟩,
  ⟨[(11,144938)],1,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,19307),(11,111486)],0,2,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,19167),(9,12606),(9,11877),(9,5316),(10,44964),(10,5598)],0,2,4,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(12,50897)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,125053)],0,1,0,0⟩,
  ⟨[(13,1446285)],0,1,0,0⟩,
  ⟨[(12,1407)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(11,75967)],0,1,0,0⟩,
  ⟨[(11,164176)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(10,43770)],0,1,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[(10,14307)],3,0,1,0⟩,
  ⟨[(10,41548)],0,0,1,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(12,18092),(12,502230)],0,2,0,0⟩,
  ⟨[(12,423498),(12,473291),(12,256778),(12,138680),(12,313640),(12,490787),(12,136493),(12,263036),(12,243353),(12,66206),(12,420500)],0,11,0,0⟩,
  ⟨[(12,139188),(12,316335),(12,493482),(12,231042),(12,408189)],0,5,0,0⟩,
  ⟨[(12,41502)],0,1,0,0⟩,
  ⟨[(12,212088),(12,330186),(12,505146)],0,3,0,0⟩,
  ⟨[(12,446097),(12,91803),(12,308234)],0,3,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(9,5872)],0,0,1,0⟩,
  ⟨[(14,4180682)],0,1,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(12,423460),(12,246313)],0,0,2,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[(14,2259341),(14,2048357),(14,2579798),(14,985475),(14,4705562),(14,4701188),(14,3106865)],1,7,0,0⟩,
  ⟨[],1,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],0,0,0,0⟩,
  ⟨[],2,0,0,0⟩,
  ⟨[],0,0,0,0⟩]

private def rowsAt : ℕ → List RequestRay
  | 0 => initialRequests
  | i+1 => decodeChunk (chunks[i]!)

private def checkAt (i : ℕ) : Bool :=
  (rowsAt i).all (fun r => decide (Valid r)) && decide (summarize (rowsAt i) = certificates[i]!)

private theorem block_00 (r : Fin 8) : checkAt (0+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_01 (r : Fin 8) : checkAt (8+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_02 (r : Fin 8) : checkAt (16+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_03 (r : Fin 8) : checkAt (24+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_04 (r : Fin 8) : checkAt (32+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_05 (r : Fin 8) : checkAt (40+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_06 (r : Fin 8) : checkAt (48+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_07 (r : Fin 8) : checkAt (56+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_08 (r : Fin 8) : checkAt (64+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_09 (r : Fin 8) : checkAt (72+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_10 (r : Fin 8) : checkAt (80+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_11 (r : Fin 8) : checkAt (88+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_12 (r : Fin 8) : checkAt (96+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_13 (r : Fin 8) : checkAt (104+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_14 (r : Fin 8) : checkAt (112+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_15 (r : Fin 8) : checkAt (120+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_16 (r : Fin 8) : checkAt (128+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_17 (r : Fin 8) : checkAt (136+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_18 (r : Fin 8) : checkAt (144+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_19 (r : Fin 8) : checkAt (152+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_20 (r : Fin 8) : checkAt (160+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_21 (r : Fin 8) : checkAt (168+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_22 (r : Fin 8) : checkAt (176+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_23 (r : Fin 8) : checkAt (184+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_24 (r : Fin 8) : checkAt (192+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_25 (r : Fin 8) : checkAt (200+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_26 (r : Fin 8) : checkAt (208+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_27 (r : Fin 8) : checkAt (216+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_28 (r : Fin 8) : checkAt (224+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_29 (r : Fin 8) : checkAt (232+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_30 (r : Fin 8) : checkAt (240+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_31 (r : Fin 8) : checkAt (248+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_32 (r : Fin 8) : checkAt (256+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_33 (r : Fin 8) : checkAt (264+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_34 (r : Fin 8) : checkAt (272+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_35 (r : Fin 8) : checkAt (280+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem block_36 (r : Fin 8) : checkAt (288+r.val) = true := by
  fin_cases r <;> decide +kernel

private theorem checkedBlock (q : Fin 37) (r : Fin 8) : checkAt (8*q.val+r.val) = true := by
  fin_cases q
  · exact block_00 r
  · exact block_01 r
  · exact block_02 r
  · exact block_03 r
  · exact block_04 r
  · exact block_05 r
  · exact block_06 r
  · exact block_07 r
  · exact block_08 r
  · exact block_09 r
  · exact block_10 r
  · exact block_11 r
  · exact block_12 r
  · exact block_13 r
  · exact block_14 r
  · exact block_15 r
  · exact block_16 r
  · exact block_17 r
  · exact block_18 r
  · exact block_19 r
  · exact block_20 r
  · exact block_21 r
  · exact block_22 r
  · exact block_23 r
  · exact block_24 r
  · exact block_25 r
  · exact block_26 r
  · exact block_27 r
  · exact block_28 r
  · exact block_29 r
  · exact block_30 r
  · exact block_31 r
  · exact block_32 r
  · exact block_33 r
  · exact block_34 r
  · exact block_35 r
  · exact block_36 r

private theorem length_chunks : chunks.length = 295 := by decide +kernel

private def physicalChunks : List (List RequestRay) := initialRequests::chunks.map decodeChunk

private theorem length_physical : physicalChunks.length = 296 := by
  simp [physicalChunks,length_chunks]

private theorem physical_get (i : ℕ) (hi : i < physicalChunks.length) : physicalChunks[i] = rowsAt i := by
  cases i with
  | zero => rfl
  | succ i =>
    have ci : i < chunks.length := by simp [physicalChunks] at hi; omega
    change (chunks.map decodeChunk)[i]'(by simpa using ci) = decodeChunk chunks[i]!
    rw [List.getElem_map, getElem!_pos chunks i ci]

private theorem checkedAt (i : Fin 296) : checkAt i.val = true := by
  let q : Fin 37 := ⟨i.val/8, by have := i.isLt; omega⟩
  let r : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have indexEq : 8*q.val+r.val=i.val := Nat.div_add_mod i.val 8
  simpa only [indexEq] using checkedBlock q r

private theorem get_check {i : ℕ} (hi : i < physicalChunks.length) :
    (physicalChunks[i]).all (fun r => decide (Valid r)) = true ∧
    summarize physicalChunks[i] = certificates[i]! := by
  have iSmall : i < 296 := by simpa only [length_physical] using hi
  have check := checkedAt ⟨i,iSmall⟩
  change checkAt i=true at check
  rw [checkAt, ← physical_get i hi, Bool.and_eq_true] at check
  exact ⟨check.1, of_decide_eq_true check.2⟩

private theorem flatten_chunks : physicalChunks.flatten=paperRequests := by
  change (initialRequests::chunks.map decodeChunk).flatten = initialRequests++chunks.flatMap decodeChunk
  simp [List.flatMap]

theorem valid_of_original {r : RequestRay} (mem : r ∈ paperRequests) : Valid r := by
  rw [← flatten_chunks, List.mem_flatten] at mem
  obtain ⟨rows,found,ofRows⟩ := mem
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp found
  have good := (get_check hi).1
  rw [eq] at good
  exact of_decide_eq_true (List.all_eq_true.mp good _ ofRows)

private theorem chunk_summaries : physicalChunks.map summarize=certificates := by
  have lc : certificates.length=296 := by decide +kernel
  apply List.ext_getElem
  · simp [length_physical,lc]
  · intro i hi hc
    have pi : i < physicalChunks.length := by simpa only [List.length_map] using hi
    simpa only [List.getElem_map, getElem!_pos certificates i hc] using (get_check pi).2

/-- The exact counts by type of signed stopping certificate, on the literal request list. -/
theorem original_clock_counts :
    ((physicalChunks.map summarize).map Summary.contracts).sum = 99 ∧
    ((physicalChunks.map summarize).map Summary.oneCycles).sum = 211 ∧
    ((physicalChunks.map summarize).map Summary.threeCycles).sum = 72 ∧
    ((physicalChunks.map summarize).map Summary.elevenCycles).sum = 2 := by
  rw [chunk_summaries]
  decide +kernel

/-- The 125 canonical ternary classes `(k,r)`, meaning `z % 3^k = r`, of the exact helper
language; together they cover 1172893 of the 4782969 residues modulo `3^14`. -/
def paidClasses : List ResidueClass :=
  [(2,2),(2,5),(5,121),(6,174),(6,409),(6,652),(7,78),(7,331),(7,574),(7,736),(7,742),(7,769),(7,894),(7,895),(7,904),(7,1141),(7,1183),(7,1624),(7,1831),(7,1839),(7,2103),(7,2146),(8,412),(8,493),(8,925),(8,979),(8,1060),(8,1137),(8,1303),(8,1515),(8,1951),(8,2194),(8,2437),(8,2454),(8,2680),(8,2703),(8,2842),(8,3004),(8,3183),(8,3324),(8,3409),(8,3733),(8,3804),(8,4138),(8,4219),(8,4377),(8,4665),(8,4786),(8,5191),(8,5262),(8,5299),(8,5434),(8,5677),(8,5727),(8,5889),(8,5920),(8,5991),(8,6163),(8,6244),(8,6375),(8,6406),(8,6468),(9,516),(9,879),(9,960),(9,1434),(9,2094),(9,3513),(9,4836),(9,5316),(9,5619),(9,5872),(9,8655),(9,11877),(9,12606),(9,13638),(9,14487),(9,15042),(9,15582),(9,16635),(9,18741),(9,19167),(10,3837),(10,5598),(10,6510),(10,14307),(10,33420),(10,33543),(10,34239),(10,41548),(10,43770),(10,44964),(10,45876),(10,52950),(10,53103),(10,53922),(10,55290),(11,13071),(11,52437),(11,75967),(11,99822),(11,111486),(11,125053),(11,126066),(11,136493),(11,139188),(11,164176),(12,1407),(12,41502),(12,91803),(12,138680),(12,212088),(12,231042),(12,246313),(12,256778),(12,330186),(12,408189),(12,423460),(12,423498),(12,446097),(12,473291),(12,502230),(12,505146),(13,1446285),(14,2259341)]

private theorem classes_small : ∀ c ∈ paidClasses, c.2 < 3^c.1 := by decide +kernel

private theorem all_classes : paperRequests.flatMap rowClass = certificates.flatMap Summary.classes := by
  rw [← chunk_summaries, List.flatMap_map, ← flatten_chunks, List.flatten_eq_flatMap, List.flatMap_assoc]
  simp only [summarize_classes, id_eq]

/-- The exact helper language. -/
def PaysAt (z : ℕ) : Prop := ∃ c ∈ paidClasses, z % 3^c.1 = c.2

private theorem compressed_iff (z : ℕ) :
    (∃ c∈paidClasses, z ≡ c.2 [MOD 3^c.1]) ↔ PaysAt z := by
  unfold PaysAt Nat.ModEq
  constructor <;> rintro ⟨c,mem,h⟩ <;> refine ⟨c,mem,?_⟩
  · rwa [Nat.mod_eq_of_lt (classes_small c mem)] at h
  · rw [Nat.mod_eq_of_lt (classes_small c mem)]; exact h

private theorem trie_eq : build (certificates.flatMap Summary.classes) = build paidClasses := by
  decide +kernel

theorem language_iff (z : ℕ) :
    (∃ r∈paperRequests, compatible r ∧ growing r ∧ z%period r=residue r) ↔ PaysAt z := by
  rw [← compressed_iff, ← contains_build, ← trie_eq, ← all_classes, contains_build]
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r,mem,hit,⟨a,kind,ck⟩,modulo⟩
    have data := (candidate_valid (valid_of_original mem) hit).1
    refine ⟨ternary r, ⟨r,mem,?_⟩,?_⟩
    · simp [rowClass,hit,ck]
    · change z % (3^(Nat.log 3 (period r))) = residue r % (3^(Nat.log 3 (period r)))
      rwa [data.2.2.2.1, Nat.mod_eq_of_lt data.2.1]
  · rintro ⟨c,⟨r,mem,cls⟩,modulo⟩
    have hit : compatible r := by by_contra miss; simp [rowClass,miss] at cls
    have data := (candidate_valid (valid_of_original mem) hit).1
    cases ck : clock r with
    | unresolved | contract => simp [rowClass,hit,ck] at cls
    | grow a kind =>
      have same : c=ternary r := by simpa [rowClass,hit,ck] using cls
      subst c
      refine ⟨r,mem,hit,⟨a,kind,ck⟩,?_⟩
      change z % (3^(Nat.log 3 (period r))) = residue r % (3^(Nat.log 3 (period r))) at modulo
      rwa [data.2.2.2.1, Nat.mod_eq_of_lt data.2.1] at modulo

end CollatzConjecture.MersenneGateRequest

namespace CollatzConjecture.Profile214MersenneGatePrice

open Function
open MersenneGateRequest (Phase PaysAt mass)
open F6SignedReplay (iterate_half)
open TriplingProfile214MersennePurchase (parent helper helper_physical_and_smaller)
open OriginalSparseFirstFailure (Sparse)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (RequestRay source rank rank_at_sparse drops sparse_iff Q)
open TriplingMersenneSupport (paperRequests initialRequests)

/-- The exponent form of the phase: `745472+53747712z = 2^E*w`. -/
theorem phase_of_exponent {z E w : ℕ} (eq : 745472+53747712*z = 2^E*w) (big : 8192 ≤ E)
    (odd : Odd w) (small : w ≤ 2^(E/256)) : Phase z (E-13) w := by
  have split : 2^E = 8192*2^(E-13) := by
    rw [show (8192:ℕ) = 2^13 by norm_num, ← pow_add]; congr 1; omega
  have pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at eq
    · exact h
  refine ⟨?_, by omega, odd, pos, ?_⟩
  · have : 8192*(91+6561*z) = 8192*(2^(E-13)*w) := by rw [← mul_assoc, ← split, ← eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  · rwa [show E-13+13 = E by omega]

private theorem extra_growth {a q : ℕ} (small : 2*q ≤ a) : 2^(a+q) ≤ (3:ℕ)^a := by
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le small
  rw [eq, show 2*q+r+q=3*q+r by omega, pow_add (2:ℕ) (3*q) r,
    pow_add (3:ℕ) (2*q) r, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 3^2) q)
    (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) r)

theorem mersenne_source_lives {E w : ℕ} (big : 8192 ≤ E) (wp : 1 ≤ w) (wb : w ≤ 2^(E/256)) :
    let x := 2^E*w-1
    drops x x.size x = false := by
  let a := E
  let q := E/256
  let x := 2^E*w-1
  change drops x x.size x = false
  have xEq : x = 2^a*w-1 := rfl
  have large : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ a by omega)
  have pos : 0 < x := by rw [xEq]; have := Nat.le_mul_of_pos_right (2^a) wp; omega
  have small : x.size ≤ a+q := by
    apply Nat.size_le.mpr
    rw [xEq,pow_add (2:ℕ) a q]
    have below : 2^a*w ≤ 2^a*2^q := Nat.mul_le_mul_left (2^a) wb
    have := Nat.le_mul_of_pos_right (2^a) wp
    omega
  have initial (i : ℕ) (lim : i ≤ a) : x ≤ shortcutStep^[i] x := by
    let u := 2^(a-i)*w
    have up : 0 < u := by dsimp [u]; positivity
    have form : x = 2^i*u-1 := by
      rw [xEq]
      dsimp only [u]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le lim]
    rw [form, AdjacentMergeRow18717.odd_run _ _ up]
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) _)) _
  have reserve : 2^q*x ≤ shortcutStep^[a] x := by
    have growth := extra_growth (a := a) (q := q) (by dsimp [a,q]; omega)
    rw [xEq, AdjacentMergeRow18717.odd_run _ _ wp, Nat.mul_sub_left_distrib, mul_one]
    have poly := Nat.mul_le_mul_right w growth
    rw [pow_add, mul_comm (2^a) (2^q), mul_assoc] at poly
    have posQ : 0 < 2^q := by positivity
    omega
  apply (MersenneGateRequest.drops_false_iff pos).mpr
  intro i hi
  by_cases near : i ≤ a
  · exact initial i near
  · have extra : i-a ≤ q := by omega
    have le := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) extra
    have haveSpend := (Nat.mul_le_mul_right x le).trans (reserve.trans (iterate_half (i-a) _))
    have kept : x ≤ shortcutStep^[i-a] (shortcutStep^[a] x) :=
      Nat.le_of_mul_le_mul_left haveSpend (by positivity)
    rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : a ≤ i)] at kept

/-- The published parent is sparse, through request row 1. -/
theorem parent_sparse {z E w : ℕ} (eq : 745472+53747712*z = 2^E*w) (big : 8192 ≤ E)
    (wp : 1 ≤ w) (wb : w ≤ 2^(E/256)) : Sparse (parent z) := by
  let r : RequestRay := ⟨12799,6912,136522,73728⟩
  let t := 106+7776*z
  have mem : r ∈ paperRequests := by
    change r ∈ initialRequests ++ TriplingMersenneSupport.chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
    exact List.mem_append.mpr (Or.inl (by decide +kernel))
  have occurrence : TriplingOneFamilySparseRequests.parent r t=parent z := by
    dsimp [r,t,TriplingOneFamilySparseRequests.parent,parent]
    omega
  have sourceEq : source r t=2^E*w-1 := by
    dsimp [r,t,source]
    omega
  have profile : parent z%144=10 := by unfold parent; omega
  change TriplingMersenneSupport.S (parent z)
  exact sparse_iff.mpr ⟨r,mem,t,by decide,occurrence,profile,by
    rw [sourceEq]; exact mersenne_source_lives big wp wb⟩

/-- The helper is sparse exactly on the ternary language. -/
theorem helper_sparse_iff {z h w : ℕ} (ph : Phase z h w) : Sparse (helper z) ↔ PaysAt z := by
  change TriplingMersenneSupport.S (helper z) ↔ PaysAt z
  rw [← MersenneGateRequest.language_iff]
  constructor
  · intro s
    obtain ⟨r,mem,t,_,eq,_,live⟩ := sparse_iff.mp s
    have checked := MersenneGateRequest.valid_of_original mem
    have ok := checked.1
    have occ := (MersenneGateRequest.occurrence_iff ok z t).mp eq
    have hit := MersenneGateRequest.compatible_of_occurrence occ
    have cand := (MersenneGateRequest.candidate_valid checked hit).1
    have high : MersenneGateRequest.base r ≤ MersenneGateRequest.index z :=
      ok.2.2.2.trans (MersenneGateRequest.phase_index_large ph).le
    exact ⟨r,mem,hit,(MersenneGateRequest.survives_iff checked ph occ).mp live,
      (MersenneGateRequest.incidence_iff ok cand high).mp ⟨t,occ⟩⟩
  · rintro ⟨r,mem,hit,grows,congr⟩
    have checked := MersenneGateRequest.valid_of_original mem
    have ok := checked.1
    have cand := (MersenneGateRequest.candidate_valid checked hit).1
    have high : MersenneGateRequest.base r ≤ MersenneGateRequest.index z :=
      ok.2.2.2.trans (MersenneGateRequest.phase_index_large ph).le
    obtain ⟨t,occ⟩ := (MersenneGateRequest.incidence_iff ok cand high).mpr congr
    have step : 0 < r.parentStride := by
      have bound := ok.2.2.1
      unfold MersenneGateRequest.stride at bound
      omega
    exact sparse_iff.mpr ⟨r,mem,t,step,(MersenneGateRequest.occurrence_iff ok z t).mpr occ,
      (helper_physical_and_smaller z).2.1,(MersenneGateRequest.survives_iff checked ph occ).mpr grows⟩

/-- The exact original price of the Mersenne gate. -/
theorem helper_price_iff {z E w : ℕ} (eq : 745472+53747712*z = 2^E*w) (big : 8192 ≤ E)
    (odd : Odd w) (wb : w ≤ 2^(E/256)) :
    V (helper z) < V (parent z) ↔ PaysAt z := by
  have ph := phase_of_exponent eq big odd wb
  have pRank : V (parent z)=parent z := rank_at_sparse (parent_sparse eq big ph.2.2.2.1 wb)
  have positive : 0 < helper z := (helper_physical_and_smaller z).1
  have near : parent z < 2*helper z := by dsimp [parent,helper]; omega
  rw [pRank, ← helper_sparse_iff ph]
  constructor
  · intro less
    by_contra miss
    have fee : V (helper z) = 1769481*helper z := by
      change ¬TriplingOneFamilySparseRequests.sparse Nat.size paperRequests (helper z) = true at miss
      unfold V rank
      rw [if_neg miss]
    rw [fee] at less
    omega
  · intro sparse
    have helperRank : V (helper z) = helper z := rank_at_sparse sparse
    rw [helperRank]
    exact (helper_physical_and_smaller z).2.2

/-- The published callback with its `actualPrice` hypothesis discharged on `PaysAt`. -/
theorem callback {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {z E w : ℕ}
    (eq : 745472+53747712*z = 2^E*w) (big : 8192 ≤ E) (odd : Odd w) (wb : w ≤ 2^(E/256))
    (pay : PaysAt z)
    (phase : 3^(TriplingProfile214MersennePurchase.binaryOrder z-4)*
      TriplingProfile214MersennePurchase.oddUnit z%4=3)
    (below : TriplingAgreementBelowWith V P (parent z)) :
    P (parent z) ↔ P (9*parent z-1) :=
  TriplingProfile214MersennePurchase.cofactor_from_below hp z phase below
    ((helper_price_iff eq big odd wb).mpr pay)

end CollatzConjecture.Profile214MersenneGatePrice
