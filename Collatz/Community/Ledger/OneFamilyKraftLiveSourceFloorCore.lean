import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSplit

open Function TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests initialRequests chunks)
open OneFamilyPaperRequestBounds (decodeChunk)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def modulus : ℕ := 134217728

private def survivors : List RequestRay :=
  [⟨615,576,154,144⟩,⟨507903,497664,150490,147456⟩,
   ⟨561151,497664,1330138,1179648⟩]

structure DropData where
  ray : RequestRay
  residue : ℕ
  clock : ℕ

private def period (q : RequestRay) : ℕ :=
  modulus / Nat.gcd modulus (27*q.parentStride)

private def apart (q : RequestRay) : Bool :=
  decide ((27*q.parentBase+2) % Nat.gcd modulus (27*q.parentStride) ≠ 0)

def dropOK (c : DropData) : Bool :=
  let q := c.ray
  let A := source q c.residue
  let S := q.sourceStride*period q
  decide (c.residue < period q ∧
    (27*parent q c.residue+2)%modulus=0 ∧
    2^c.clock ∣ S ∧ c.clock ≤ Nat.size A ∧
    0 < shortcutStep^[c.clock] A ∧ shortcutStep^[c.clock] A < A ∧
    shortcutSlope c.clock A*(S/2^c.clock) ≤ S)

private theorem affine_mod (a d g u : ℕ) (divides : g∣d) :
    (a+d*u)%g=a%g := by
  obtain ⟨v,rfl⟩ := divides
  rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem physical (q : RequestRay) (u : ℕ) :
    27*parent q u+2=(27*q.parentBase+2)+(27*q.parentStride)*u := by
  unfold parent
  ring

private theorem apart_impossible {q : RequestRay} (ok : apart q=true) {u : ℕ}
    (hit : (27*parent q u+2)%modulus=0) : False := by
  have no : (27*q.parentBase+2)%Nat.gcd modulus (27*q.parentStride)≠0 :=
    of_decide_eq_true ok
  have div := Nat.dvd_of_mod_eq_zero hit
  have small : Nat.gcd modulus (27*q.parentStride)∣27*parent q u+2 :=
    dvd_trans (Nat.gcd_dvd_left _ _) div
  have zero := Nat.mod_eq_zero_of_dvd small
  rw [physical,affine_mod _ _ _ _ (Nat.gcd_dvd_right _ _)] at zero
  exact no zero

private theorem drops_at (n i x : ℕ)
    (positive : 0 < shortcutStep^[i] x) (smaller : shortcutStep^[i] x < n) :
    drops n i x=true := by
  induction i generalizing x with
  | zero => simpa [drops] using And.intro positive smaller
  | succ i ih =>
    have later : drops n i (shortcutStep x)=true :=
      ih (shortcutStep x) (by simpa only [iterate_succ_apply] using positive)
        (by simpa only [iterate_succ_apply] using smaller)
    simp only [drops,later,Bool.or_true]

private theorem drop_impossible {c : DropData} (ok : dropOK c=true) {u : ℕ}
    (hit : (27*parent c.ray u+2)%modulus=0)
    (alive : OneFamilyRetainedSource.live (source c.ray u)) : False := by
  let q := c.ray
  let A := source q c.residue
  let S := q.sourceStride*period q
  obtain ⟨short,seed,div,clock,positive,smaller,slope⟩ :
      c.residue < period q ∧ (27*parent q c.residue+2)%modulus=0 ∧
      2^c.clock ∣ S ∧ c.clock ≤ Nat.size A ∧
      0 < shortcutStep^[c.clock] A ∧ shortcutStep^[c.clock] A < A ∧
      shortcutSlope c.clock A*(S/2^c.clock) ≤ S := of_decide_eq_true ok
  have same : Nat.ModEq modulus
      ((27*q.parentBase+2)+(27*q.parentStride)*u)
      ((27*q.parentBase+2)+(27*q.parentStride)*c.residue) := by
    change _%modulus=_%modulus
    rw [←physical,←physical]
    exact hit.trans seed.symm
  have cancel := (same.add_left_cancel' (27*q.parentBase+2)).cancel_left_div_gcd
    (by decide : 0 < modulus)
  have residue : u%period q=c.residue := by
    change u%period q=c.residue%period q at cancel
    simpa only [Nat.mod_eq_of_lt short] using cancel
  let v := u/period q
  have rebase : u=c.residue+period q*v := by
    have h := Nat.mod_add_div u (period q)
    dsimp [v]
    omega
  have source_eq : source q u=A+S*v := by
    rw [rebase]
    dsimp [A,S,source]
    ring
  have factor : 2^c.clock*(S/2^c.clock)=S := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel div
  have ordinary : shortcutStep^[c.clock] (A+S*v)=
      shortcutStep^[c.clock] A+(shortcutSlope c.clock A*(S/2^c.clock))*v := by
    rw [show A+S*v=A+2^c.clock*((S/2^c.clock)*v) by
      rw [←Nat.mul_assoc,factor],shortcutIterate_add_pow]
    ring
  have smaller_all : shortcutStep^[c.clock] (A+S*v)<A+S*v := by
    rw [ordinary]
    exact Nat.add_lt_add_of_lt_of_le smaller (Nat.mul_le_mul_right v slope)
  have positive_all : 0 < shortcutStep^[c.clock] (A+S*v) := by
    rw [ordinary]
    omega
  have grow : Nat.size A ≤ Nat.size (A+S*v) := Nat.size_le.mpr
    (lt_of_le_of_lt (by omega : A≤A+S*v) (Nat.size_le.mp (le_refl _)))
  have bounded : c.clock ≤ Nat.size (A+S*v) := clock.trans grow
  have drop := drops_at (A+S*v) c.clock (A+S*v) positive_all smaller_all
  have full := drops_mono (A+S*v) (Nat.size (A+S*v)) c.clock (A+S*v) bounded drop
  change drops (source q u) (Nat.size (source q u)) (source q u)=false at alive
  rw [source_eq] at alive
  rw [alive] at full
  contradiction

-- Each decoded chunk is paired only with its own literal drop certificates.
private def covered (certs : List DropData) (q : RequestRay) : Bool :=
  (apart q || decide (q∈survivors)) || certs.any (fun c => decide (c.ray=q))

private theorem covered_live {certs : List DropData} {q : RequestRay}
    (valid : certs.all dropOK=true) (ok : covered certs q=true) {u : ℕ}
    (hit : (27*parent q u+2)%modulus=0)
    (alive : OneFamilyRetainedSource.live (source q u)) : q∈survivors := by
  unfold covered at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (empty | member) | found
  · exact (apart_impossible empty hit).elim
  · exact member
  · obtain ⟨c,mem,eq⟩ := List.any_eq_true.mp found
    have eq : c.ray=q := of_decide_eq_true eq
    have checked := List.all_eq_true.mp valid c mem
    exact (drop_impossible checked (by rw [eq]; exact hit)
      (by rw [eq]; exact alive)).elim

/-- The actual decoded chunk at ordinal i classifies its live members. -/
def ChunkSafe (i : ℕ) : Prop :=
  ∀ q ∈ decodeChunk (chunks[i]!), ∀ {u : ℕ}, (27*parent q u+2)%modulus=0 →
    OneFamilyRetainedSource.live (source q u) → q∈survivors

theorem chunk_of_checks (i : ℕ) (certs : List DropData)
    (valid : certs.all dropOK=true)
    (rows : (decodeChunk (chunks[i]!)).all (covered certs)=true) :
    ChunkSafe i := by
  intro q member u hit alive
  exact covered_live valid (List.all_eq_true.mp rows q member) hit alive

/-- Semantic coverage on a half-open interval of original chunk indices. -/
def Span (lo hi : ℕ) : Prop := ∀ i : ℕ, lo ≤ i → i < hi → ChunkSafe i

theorem span_single {i : ℕ} (h : ChunkSafe i) : Span i (i+1) := by
  intro j lower upper
  have eq : j=i := by omega
  subst j
  exact h

theorem span_join {lo mid hi : ℕ} (left : Span lo mid) (right : Span mid hi) :
    Span lo hi := by
  intro i lower upper
  by_cases side : i < mid
  · exact left i lower side
  · exact right i (Nat.le_of_not_gt side) upper

private theorem survivor_of_member (all : Span 0 295) {q : RequestRay}
    (mem : q∈paperRequests) {u : ℕ} (hit : (27*parent q u+2)%modulus=0)
    (alive : OneFamilyRetainedSource.live (source q u)) : q∈survivors := by
  change q∈initialRequests ++ chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with initial | rest
  · have checked : initialRequests.all (covered [])=true := by decide +kernel
    exact covered_live (certs := []) (by rfl) (List.all_eq_true.mp checked q initial) hit alive
  obtain ⟨c,member,inChunk⟩ := List.mem_flatMap.mp rest
  obtain ⟨i,hi,entry⟩ := List.mem_iff_getElem.mp member
  have count : chunks.length=295 := by decide +kernel
  have small : i < 295 := by simpa only [count] using hi
  have checked := all i (Nat.zero_le i) small
  unfold ChunkSafe at checked
  rw [getElem!_pos chunks i hi,entry] at checked
  exact checked q inChunk hit alive

theorem live_cases_of_span (all : Span 0 295) {q : RequestRay} (member : q∈paperRequests) {t k : ℕ}
    (address : parent q t=10+144*k) (phase : 2^23∣17+243*k)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    q=⟨615,576,154,144⟩ ∨ q=⟨507903,497664,150490,147456⟩ ∨
      q=⟨561151,497664,1330138,1179648⟩ := by
  obtain ⟨a,ha⟩ := phase
  have div : modulus∣27*parent q t+2 := by
    refine ⟨a,?_⟩
    rw [address]
    change 27*(10+144*k)+2=134217728*a
    have ha' : 17+243*k=8388608*a := by simpa using ha
    omega
  have hit := Nat.mod_eq_zero_of_dvd div
  have result := survivor_of_member all member hit alive
  simpa only [survivors,List.mem_cons,List.not_mem_nil,or_false] using result

end CollatzConjecture.OneFamilyKraftLiveSourceFloorSplit
