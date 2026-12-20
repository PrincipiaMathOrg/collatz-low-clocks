import Collatz.Community.Ledger.TriplingMersenneSupport

/-!
# Affine verifier for the support of the deep one-family tower

The verifier solves each request's parent congruence for its least cofactor,
then checks an affine descent on the full resulting source ray within its
least binary length. The depth-22 counterexample uses an actual decoded
paper request. The independent table blocks provide the numeric premises
of the depth-23 classification.
-/
namespace CollatzConjecture.OneFamilyTowerSupport
open TriplingOneFamilySparseRequests TriplingMersenneSupport

def threeRays : List RequestRay :=
  [⟨615,576,154,144⟩, ⟨507903,497664,150490,147456⟩,
    ⟨561151,497664,1330138,1179648⟩]

private def gain (b v : ℕ) := if b%2=0 then v/2 else 3*(v/2)

private theorem step_ray (b v z : ℕ) (even : v%2=0) :
    shortcutStep (b+v*z) = shortcutStep b + gain b v*z := by
  have eq : v*z = 2*((v/2)*z) := by
    calc v*z = (2*(v/2))*z := by congr 1; omega
         _ = _ := by ring
  rw [eq]
  by_cases h : b%2=0
  · simp [shortcutStep,Nat.even_iff,gain,h,show (b+2*(v/2*z))%2=0 by omega]
    omega
  · simp [shortcutStep,Nat.even_iff,gain,h]
    rw [Nat.mul_assoc]
    omega

/-- A certificate that every orbit starting on one affine ray drops below
its own source by the indicated clock. -/
private def affineDrop (n s b v : ℕ) : ℕ → Bool
  | 0 => decide (0<b ∧ b<n ∧ v ≤ s)
  | f+1 => decide (0<b ∧ b<n ∧ v ≤ s) ||
    (decide (v%2=0) && affineDrop n s (shortcutStep b) (gain b v) f)

private theorem affine_sound (n s z : ℕ) : ∀ f b v, affineDrop n s b v f=true →
    drops (n+s*z) f (b+v*z)=true := by
  have first (b v : ℕ) (h : 0<b ∧ b<n ∧ v ≤ s) : 0<b+v*z ∧ b+v*z<n+s*z := by
    have := Nat.mul_le_mul_right z h.2.2
    omega
  intro f
  induction f with
  | zero =>
    intro b v h
    exact decide_eq_true (first b v (of_decide_eq_true h))
  | succ f ih =>
    intro b v h
    simp only [affineDrop,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [drops,Bool.or_eq_true,decide_eq_true_eq]
    rcases h with immediate | ⟨even,continued⟩
    · exact Or.inl (first b v immediate)
    · rw [step_ray b v z even]
      exact Or.inr (ih _ _ continued)

private abbrev M : ℕ := 8388608

private def period (h : ℕ) := M/(Nat.gcd M h)

/-- An inverse proposes the least eligible cofactor. The checker verifies it
against the original congruence. -/
private def root (a h : ℕ) : ℕ :=
  let g := Nat.gcd M h
  let m := period h
  ((-((a/g : ℕ) : ℤ) * Nat.gcdA (h/g) m) % (m : ℤ)).toNat

private def blockOK (a h n s : ℕ) : Bool :=
  let u := root a h
  let m := period h
  let x := n+s*u
  decide (a % (Nat.gcd M h) ≠ 0) ||
    (decide (u < m ∧ (a+h*u)%M=0) &&
     affineDrop x (s*m) x (s*m) (min 35 (Nat.size x)))

private theorem block_sound (a h n s t : ℕ) (deep : M ∣ a+h*t)
    (accepted : blockOK a h n s=true) :
    drops (n+s*t) (Nat.size (n+s*t)) (n+s*t)=true := by
  let u := root a h
  let m := period h
  let x := n+s*u
  let g := Nat.gcd M h
  have ga : g ∣ a := (Nat.dvd_add_iff_left ((Nat.gcd_dvd_right M h).mul_right t)).mpr
    ((Nat.gcd_dvd_left M h).trans deep)
  change (decide (a%g ≠ 0) || (decide (u < m ∧ (a+h*u)%M=0) &&
    affineDrop x (s*m) x (s*m) (min 35 (Nat.size x))))=true at accepted
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨um,hu⟩,checked⟩ := accepted.resolve_left (by simpa only [not_not] using Nat.mod_eq_zero_of_dvd ga)
  have ct : a+h*t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr deep
  have cu : a+h*u ≡ 0 [MOD M] := by simpa only [Nat.ModEq,Nat.zero_mod] using hu
  have cm : t ≡ u [MOD m] := (Nat.ModEq.add_left_cancel' a (ct.trans cu.symm)).cancel_left_div_gcd (by decide)
  have tm : t%m=u := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt um] using cm
  let z := t/m
  have closed : t = u+m*z := by rw [← tm]; exact (Nat.mod_add_div _ _).symm
  have source : n+s*t = x+(s*m)*z := by dsimp [x]; rw [closed]; ring
  have smaller : x ≤ n+s*t := by omega
  have spent : min 35 (Nat.size x) ≤ Nat.size (n+s*t) :=
    (min_le_right _ _).trans (Nat.size_le_size smaller)
  apply drops_mono _ _ _ _ spent
  rw [source]
  exact affine_sound x (s*m) z _ x (s*m) checked

private def rayCheck (r : RequestRay) : Bool :=
  let k := (r.parentBase-10)/144
  let h := r.parentStride/144
  decide (r∈threeRays) ||
    (decide (r.parentBase=10+144*k ∧ r.parentStride=144*h) &&
      blockOK (243*k+17) (243*h) r.sourceBase r.sourceStride)

private theorem genuine_ray {r : RequestRay} {k t : ℕ} (accepted : rayCheck r=true)
    (deep : M ∣ 243*k+17) (parentEq : parent r t=10+144*k)
    (survives : drops (source r t) (Nat.size (source r t)) (source r t)=false) :
    r∈threeRays := by
  let b := (r.parentBase-10)/144
  let h := r.parentStride/144
  change (decide (r∈threeRays) ||
    (decide (r.parentBase=10+144*b ∧ r.parentStride=144*h) &&
      blockOK (243*b+17) (243*h) r.sourceBase r.sourceStride))=true at accepted
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at accepted
  rcases accepted with live | ⟨⟨rb,rs⟩,ok⟩
  · exact live
  · unfold parent at parentEq
    rw [rb,rs,Nat.mul_assoc] at parentEq
    have eq : k=b+h*t := by omega
    have tower : M∣(243*b+17)+(243*h)*t := by
      rwa [show (243*b+17)+(243*h)*t=243*k+17 by rw [eq]; ring]
    have stopped := block_sound _ _ _ _ t tower ok
    unfold source at survives
    exact Bool.noConfusion (stopped.symm.trans survives)

open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private def deepChunk (c : ℕ × ℕ × String) : List RequestRay :=
  readRows c.1 c.2.1 (unpack c.2.2)

def deepCheck (i : ℕ) : Bool := (deepChunk (chunks[i]!)).all rayCheck

private theorem chunk_count : chunks.length=295 := by decide +kernel

private theorem from_chunks (every : ∀ i : Fin 295, deepCheck i.val=true) :
    paperRequests.all rayCheck=true := by
  have chunked : chunks.all (fun c => (deepChunk c).all rayCheck)=true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    have small : i<295 := by simpa only [chunk_count] using hi
    have checked := every ⟨i,small⟩
    change (deepChunk (chunks[i]!)).all rayCheck=true at checked
    rw [getElem!_pos chunks i hi,eq] at checked
    exact checked
  change (initialRequests ++ chunks.flatMap deepChunk).all rayCheck=true
  rw [List.all_append,List.all_flatMap]
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel,chunked⟩

private theorem chunk_mem {r : RequestRay} (i : ℕ) (hi : i<295)
    (mem : r∈deepChunk (chunks[i]!)) : r∈paperRequests := by
  have size : i<chunks.length := by rwa [chunk_count]
  rw [getElem!_pos chunks i size] at mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_,List.getElem_mem size,mem⟩

private theorem three_mem {r : RequestRay} (h : r∈threeRays) : r∈paperRequests := by
  simp only [threeRays,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · apply List.mem_append_left
    decide +kernel
  · exact chunk_mem 190 (by decide) (by decide +kernel)
  · exact chunk_mem 206 (by decide) (by decide +kernel)



/-- On the entire deep tower, exact binary-length membership uses three paper
requests. Their source values are (64 F−35)/27, 2 F−1, and F/4−1 with
F = 243 k+17. The test includes the final permitted shortcut step. -/
theorem sparse_iff_three_of_checks (all_deep_checks : ∀ i : Fin 295, deepCheck i.val=true) (k : ℕ) (deep : 2^23 ∣ 243*k+17) :
    S (10+144*k) ↔ sparse Nat.size threeRays (10+144*k)=true := by
  change sparse Nat.size paperRequests (10+144*k)=true ↔ _
  rw [sparse_iff,sparse_iff]
  constructor
  · rintro ⟨r,mem,t,ps,eq,profile,live⟩
    exact ⟨r,genuine_ray (List.all_eq_true.mp (from_chunks all_deep_checks) r mem)
      deep eq live,t,ps,eq,profile,live⟩
  · rintro ⟨r,mem,t,ps,eq,profile,live⟩
    exact ⟨r,three_mem mem,t,ps,eq,profile,live⟩

/-- The binary exponent 23 is sharp. At this exponent-22 parent the source
from paper request 16418 survives and all three distinguished sources drop. -/
theorem threshold_sharp :
    ∃ k : ℕ, 2^22 ∣ 243*k+17 ∧ ¬ 2^23 ∣ 243*k+17 ∧
      S (10+144*k) ∧ sparse Nat.size threeRays (10+144*k)=false := by
  let k := 561962192430101
  let t := 352477001
  let r : RequestRay := ⟨5178111,2985984,398128042,229582512⟩
  refine ⟨k,by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  have mem : r∈paperRequests := chunk_mem 256 (by decide) (by decide +kernel)
  have live : drops (source r t) (Nat.size (source r t)) (source r t)=false := by decide +kernel
  have incident : parent r t=10+144*k := by decide +kernel
  change sparse Nat.size paperRequests (10+144*k)=true
  rw [←incident]
  exact sparse_of_request mem (by decide) (by decide +kernel) live

#print axioms threshold_sharp

end CollatzConjecture.OneFamilyTowerSupport
