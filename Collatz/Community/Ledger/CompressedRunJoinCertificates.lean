import Collatz.Community.Ledger.RunMITMCompleteness

/-! MID07: exact compressed exclusion certificates for the FULL supplied
uncompressed key lists. Sorting is proved by insertionSort, not assumed; one
mandatory certificate is consumed per high key. Endpoints are inclusive. -/
set_option maxHeartbeats 2000000
namespace CollatzConjecture.CompressedJoinRanges
open RunMITMKey

def sortedKeys (xs : List ℕ) : List ℕ := List.insertionSort (· ≤ ·) xs

def rangeOk (xs : List ℕ) (lo hi cut : ℕ) : Prop :=
  cut ≤ xs.length ∧
    (if cut=0 then True else
      if h : cut-1 < xs.length then xs[cut-1] < lo else False) ∧
    (if h : cut < xs.length then hi < xs[cut] else True)

instance (xs : List ℕ) (lo hi cut : ℕ) : Decidable (rangeOk xs lo hi cut) := by
  unfold rangeOk
  infer_instance

def rangeCheck (xs : List ℕ) (lo hi cut : ℕ) : Bool := decide (rangeOk xs lo hi cut)

/-- A frontier index proves absence in a CLOSED interval. The two strict
neighbor inequalities reject equal endpoints, including repeated keys. -/
theorem rangeCheck_sound {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    {lo hi cut : ℕ} (hc : rangeCheck xs lo hi cut=true)
    {x : ℕ} (hx : x∈xs) : ¬(lo ≤ x ∧ x ≤ hi) := by
  have h : rangeOk xs lo hi cut := of_decide_eq_true hc
  obtain ⟨hcut,hleft,hright⟩ := h
  obtain ⟨i,hget⟩ := List.mem_iff_get.mp hx
  by_cases hic : i.val < cut
  · have hc0 : cut ≠ 0 := by omega
    have hlast : cut-1 < xs.length := by omega
    have hl : xs[cut-1] < lo := by simpa only [ite_eq_right hc0,dite_eq_left hlast] using hleft
    have hrel := hs.rel_get_of_le (a:=i) (b:=⟨cut-1,hlast⟩) (by
      change i.val ≤ cut-1
      omega)
    rw [hget] at hrel
    intro hh
    exact (not_lt_of_ge hh.1) (lt_of_le_of_lt hrel hl)
  · have hcLen : cut < xs.length := by omega
    have hr : hi < xs[cut] := by simpa only [dite_eq_left hcLen] using hright
    have hrel := hs.rel_get_of_le (a:=⟨cut,hcLen⟩) (b:=i) (by
      change cut ≤ i.val
      omega)
    rw [hget] at hrel
    intro hh
    exact (not_lt_of_ge hh.2) (lt_of_lt_of_le hr hrel)

/-- Two frontier indices cover both pieces when the exact cyclic interval
wraps. The unused second index in an ordinary interval has no effect. -/
def cyclicCheck (M : ℕ) (xs : List ℕ) (g D : ℕ) (cert : ℕ×ℕ) : Bool :=
  let lo := cyclic M g D
  if lo ≤ g then rangeCheck xs lo g cert.1
  else rangeCheck xs lo (M-1) cert.1 && rangeCheck xs 0 g cert.2

theorem cyclicCheck_sound {M : ℕ} {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·))
    {g D : ℕ} {cert : ℕ×ℕ} (hc : cyclicCheck M xs g D cert=true)
    {f : ℕ} (hf : f∈xs) (hg : g < M) (hfm : f < M) (hD : D < M) :
    ¬cyclic M g f ≤ D := by
  intro hd
  have hm := cyclic_distance_mem hg hfm hD hd
  unfold cyclicInterval at hm
  unfold cyclicCheck at hc
  by_cases hwrap : cyclic M g D ≤ g
  · rw [ite_eq_left hwrap] at hc hm
    exact rangeCheck_sound hs hc hf hm
  · rw [ite_eq_right hwrap] at hc hm
    have hchecks : rangeCheck xs (cyclic M g D) (M-1) cert.1=true ∧
        rangeCheck xs 0 g cert.2=true := by
      simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using hc
    rcases hm with hl|hr
    · exact rangeCheck_sound hs hchecks.1 hf ⟨hl,by omega⟩
    · exact rangeCheck_sound hs hchecks.2 hf ⟨Nat.zero_le _,hr⟩

/-- Exact-length consumption prevents a certificate from omitting a high
query, even when its key is repeated. Low keys are never certificate input. -/
def queriesCheck (M : ℕ) (xs : List ℕ) (D : ℕ) :
    List ℕ → List (ℕ×ℕ) → Bool
  | [],[] => true
  | g::gs,c::cs => cyclicCheck M xs g D c && queriesCheck M xs D gs cs
  | _,_ => false

theorem query_of_queriesCheck {M : ℕ} {xs : List ℕ} {D : ℕ}
    {gs : List ℕ} {cs : List (ℕ×ℕ)} (hc : queriesCheck M xs D gs cs=true)
    {g : ℕ} (hg : g∈gs) : ∃ c,cyclicCheck M xs g D c=true := by
  induction gs generalizing cs with
  | nil => simp at hg
  | cons a gs ih =>
    cases cs with
    | nil => simp [queriesCheck] at hc
    | cons c cs =>
      have hh : cyclicCheck M xs a D c=true ∧ queriesCheck M xs D gs cs=true := by
        simpa only [queriesCheck,Bool.and_eq_true_eq_eq_true_and_eq_true] using hc
      rcases List.mem_cons.mp hg with rfl|hg
      · exact ⟨c,hh.1⟩
      · exact ih hh.2 hg

def check (M D : ℕ) (low high : List ℕ) (cs : List (ℕ×ℕ)) : Bool :=
  queriesCheck M (sortedKeys low) D high cs

/-- Soundness against ALL entries of the original low/high lists. No
uncompressed pair is removed, no hash or unchecked sortedness is trusted. -/
theorem check_sound {M D : ℕ} {low high : List ℕ} {cs : List (ℕ×ℕ)}
    (hc : check M D low high cs=true) {f g : ℕ}
    (hf : f∈low) (hg : g∈high) (hfm : f < M) (hgm : g < M) (hD : D < M) :
    ¬cyclic M g f ≤ D := by
  have hs : (sortedKeys low).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ low
  have hf' : f∈sortedKeys low := (List.perm_insertionSort (· ≤ ·) low).mem_iff.mpr hf
  obtain ⟨c,hc⟩ := query_of_queriesCheck hc hg
  exact cyclicCheck_sound hs hc hf' hgm hfm hD

theorem shortened_queries_rejected (M D : ℕ) (low high : List ℕ)
    (cs : List (ℕ×ℕ)) (hl : cs.length < high.length) : check M D low high cs=false := by
  unfold check
  induction high generalizing cs with
  | nil => simp at hl
  | cons g gs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      have hlen : cs.length < gs.length := by simpa using hl
      simp only [queriesCheck,ih cs hlen,Bool.and_false]

#print axioms rangeCheck_sound
#print axioms check_sound
#print axioms shortened_queries_rejected
end CollatzConjecture.CompressedJoinRanges

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
set_option Elab.async false
namespace CollatzConjecture.CompressedJoinRanges.SmallestRow
open RunCylinder RunJoinSplit RunJoinCompleteness RunMITMKey

def lowWord (a b : ℕ) : List Block := [(a,1),(b,2)]
def highWord (t : ℕ) : List ℕ := [50,52,54,t]
def lows : List (List Block) := (List.range' 1 16).flatMap fun a =>
  (List.range' 1 32).map fun b => lowWord a b
def highs : List (List ℕ) := (List.range' 55 45).map highWord
def lowKey (w : List Block) : ℕ :=
  key 100 (lowKeyResidue 100 (falls w) (joinLow 82 18 w).val)
def highKey (ps : List ℕ) : ℕ := key 100 (evalBits (invThree 103) 0 0 true ps).val
def lowKeys : List ℕ := lows.map lowKey
def highKeys : List ℕ := highs.map highKey

def certificate : List (ℕ×ℕ) :=
  [(20,0),(162,0),(446,0),(472,0),(12,0),(151,0),(423,0),(426,0),(434,0),
   (454,0),(482,0),(51,0),(257,0),(73,0),(294,0),(150,0),(421,0),(423,0),
   (427,0),(442,0),(471,0),(9,0),(140,0),(400,0),(375,0),(345,0),(282,0),
   (118,0),(366,0),(328,0),(220,0),(21,0),(163,0),(448,0),(475,0),(19,0),
   (161,0),(441,0),(471,0),(6,0),(127,0),(379,0),(352,0),(294,0),(148,0)]

/-- Every original low record in this block is in the ACTUAL first row's
finite domain; this does not evaluate or assume the full low-word census. -/
theorem low_admissible {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 32) :
    lowWord a b ∈ lowWords 82 2 := by
  apply lowWords_complete
  · rfl
  · intro c hc
    simp only [lowWord,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl
    · exact ⟨ha.1,by norm_num⟩
    · exact ⟨hb.1,by norm_num⟩
  · simp only [lowWord,span,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem high_admissible {t : ℕ} (ht : 55 ≤ t ∧ t ≤ 99) :
    highWord t ∈ candidateWords 100 2 := by
  apply sparse_word_mem
  · simp [highWord,List.pairwise_cons]
    omega
  · intro p hp
    simp only [highWord,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> omega
  · simp [highWord]

theorem all_positions_above {a b t : ℕ} (ha : 1 ≤ a ∧ a ≤ 16)
    (hb : 1 ≤ b ∧ b ≤ 32) (ht : 55 ≤ t) :
    ∀ p∈highWord t,rises (lowWord a b) < p := by
  intro p hp
  simp only [highWord,List.mem_cons,List.mem_nil_iff,or_false] at hp
  simp only [lowWord,rises,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rcases hp with rfl|rfl|rfl|rfl <;> omega

theorem low_mem {a b : ℕ} (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 32) :
    lowWord a b ∈ lows := by
  apply List.mem_flatMap.mpr
  refine ⟨a,?_,List.mem_map.mpr ⟨b,?_,rfl⟩⟩
  · simp only [List.mem_range'_1];omega
  · simp only [List.mem_range'_1];omega

theorem high_mem {t : ℕ} (ht : 55 ≤ t ∧ t ≤ 99) : highWord t ∈ highs := by
  apply List.mem_map.mpr
  refine ⟨t,?_,rfl⟩
  simp only [List.mem_range'_1]
  omega

theorem canonical_high_key (a b : ℕ) (ps : List ℕ) :
    key 100 (joinHigh 82 18 (lowWord a b) ps).val=highKey ps := by
  rfl

/-- The 90 small frontier indices certify every one of the 23,040 original
pairs. All keys and sorting are recomputed by Lean's ordinary kernel. -/
theorem checked : check (2^64) (bound 18 2) lowKeys highKeys certificate=true := by
  decide +kernel

theorem block_exclusion {a b t : ℕ} (ha : 1 ≤ a ∧ a ≤ 16)
    (hb : 1 ≤ b ∧ b ≤ 32) (ht : 55 ≤ t ∧ t ≤ 99) :
    ¬cyclic (2^64) (highKey (highWord t)) (lowKey (lowWord a b)) ≤ bound 18 2 := by
  have hf : lowKey (lowWord a b)∈lowKeys := List.mem_map.mpr ⟨_,low_mem ha hb,rfl⟩
  have hg : highKey (highWord t)∈highKeys := List.mem_map.mpr ⟨_,high_mem ht,rfl⟩
  exact check_sound checked hf hg (key_lt _ _) (key_lt _ _) (by decide)

/-- Direct exclusion against the FULL MID06 relation, including all its
exact-window, parity, endpoint, key/carry and bucket guards, for ANY source. -/
theorem no_original_join {a b t : ℕ} (ha : 1 ≤ a ∧ a ≤ 16)
    (hb : 1 ≤ b ∧ b ≤ 32) (ht : 55 ≤ t ∧ t ≤ 99) (n : ℕ) :
    joinCheck 82 18 2 2 20 n (lowWord a b) (highWord t)=false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have h := of_decide_eq_true hc
  rcases h with ⟨_,_,_,_,_,_,_,hdist,_⟩
  have heq : entryDistance 82 18 (lowWord a b) (highWord t)=
      cyclic (2^64) (highKey (highWord t)) (lowKey (lowWord a b)) := by rfl
  rw [heq] at hdist
  exact block_exclusion ha hb ht hdist

theorem dimensions : lows.length=512 ∧ highs.length=45 ∧ certificate.length=45 := by
  decide +kernel

theorem certificate_indices : ∀ c∈certificate,c.1 < 2^10 ∧ c.2 < 2^10 := by
  decide +kernel

/-- Payload only: common source tables/generators are excluded on BOTH
sides. A 10-bit encoding handles every frontier0..512. -/
theorem payload_saving : 512*45=23040 ∧ 2*45*10=900 ∧ 25*900 < 23040 := by decide

theorem shortened_rejected :
    check (2^64) (bound 18 2) lowKeys highKeys (certificate.take 44)=false := by
  apply shortened_queries_rejected
  decide +kernel

theorem damaged_boundary_rejected :
    check (2^64) (bound 18 2) lowKeys highKeys ((19,0)::certificate.tail)=false := by
  decide +kernel

theorem boundary_controls :
    rangeCheck [] 0 20 0=true ∧ rangeCheck [] 0 20 1=false ∧
    rangeCheck [3,3,7] 3 3 0=false ∧ rangeCheck [3,3,7] 3 3 2=false ∧
    rangeCheck [3,3,7] 4 6 2=true ∧
    cyclicCheck 16 [3,5,10] 1 3 (3,0)=true ∧
    cyclicCheck 16 [0,1,15] 1 3 (3,0)=false ∧
    check 16 0 [0,9] [5,5] [(1,0),(1,0)]=true ∧
    check 16 0 [0,9] [5,5] [(1,0)]=false := by decide +kernel

/-- The known ACTUAL MID06 joined pair cannot be hidden by deleting its low
key from certificate coverage. The full-source checker rejects the forgery. -/
theorem omitted_key_control :
    check (2^64) (bound 18 2) [] [12404013508233504449] [(0,0)]=true ∧
    check (2^64) (bound 18 2) [12403998159828914521] [12404013508233504449] [(0,0)]=false ∧
    cyclic (2^64) 12404013508233504449 12403998159828914521 ≤ bound 18 2 := by
  decide +kernel

#print axioms checked
#print axioms no_original_join
#print axioms low_admissible
#print axioms high_admissible
#print axioms damaged_boundary_rejected
#print axioms omitted_key_control
end CollatzConjecture.CompressedJoinRanges.SmallestRow
