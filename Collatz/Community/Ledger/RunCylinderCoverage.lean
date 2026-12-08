import Collatz.Community.Ledger.ThreeRiseSoundness

/-! Completeness of the alternating-position candidate search for run rows.
The paper cylinder argument is due to Joshua Alsalihi. This file proves its
algebraic and finite-domain core. It does not assert that a particular row
has no exceptional starts or that any large enumeration has been checked. -/

namespace CollatzConjecture.RunCylinder

abbrev Block := ℕ × ℕ

def rises (w : List Block) : ℕ := (w.map Prod.fst).sum
def span (w : List Block) : ℕ := (w.map fun b => b.1 + b.2).sum

/-- A shifted run `z=x+1` satisfies an identity without natural subtraction. -/
inductive Chain : List Block → ℕ → ℕ → Prop
  | nil (z : ℕ) : Chain [] z z
  | cons {a e z y t : ℕ} {w : List Block}
      (ha : 0 < a) (he : 0 < e)
      (step : 2^(a+e)*y + 2^a = 3^a*z + 2^(a+e))
      (tail : Chain w y t) : Chain ((a,e)::w) z t

theorem shifted_run {a e x y t : ℕ} (ha : 0 < a) (he : 0 < e)
    (hx : x+1 = 2^a*t) (hy : 3^a*t = 2^e*y+1) :
    Chain [(a,e)] (x+1) (y+1) := by
  apply Chain.cons ha he _ (Chain.nil _)
  rw [hx, pow_add]
  nlinarith [congrArg (fun n : ℕ => 2^a*n) hy]

theorem Chain.append {w v : List Block} {z y t : ℕ}
    (h : Chain w z y) (g : Chain v y t) : Chain (w ++ v) z t := by
  induction h with
  | nil => exact g
  | cons ha he hs _ ih => exact Chain.cons ha he hs (ih g)

theorem Chain.positive {w : List Block} {z y : ℕ} (h : Chain w z y) :
    ∀ b ∈ w, 0 < b.1 ∧ 0 < b.2 := by
  induction h with
  | nil => simp
  | cons ha he hs ht ih => simpa using And.intro (And.intro ha he) ih

theorem rises_le_span (w : List Block) : rises w ≤ span w := by
  induction w with
  | nil => simp [rises, span]
  | cons b w ih => simp only [rises, span, List.map_cons, List.sum_cons] at *; omega

section Ring
variable {R : Type*} [CommRing R]

/-- Inverse affine cylinder, with `v` the inverse of three. -/
def cylinder (v : R) : List Block → R
  | [] => 0
  | (a,e)::w => v^a * (2^a - 2^(a+e) + 2^(a+e)*cylinder v w)

theorem chain_identity (v : R) (hv : v*3 = 1) {w : List Block} {z y : ℕ}
    (h : Chain w z y) :
    (z : R) = cylinder v w + v^(rises w)*2^(span w)*(y : R) := by
  induction h with
  | nil z => simp [cylinder, rises, span]
  | @cons a e z y t w ha he hs ht ih =>
    have hs' : (2 : R)^(a+e)*(y : R) + 2^a = 3^a*(z : R) + 2^(a+e) := by
      have hc := congrArg (fun n : ℕ => (n : R)) hs
      push_cast at hc
      exact hc
    have hi : v^a*(3 : R)^a = 1 := by rw [← mul_pow, hv, one_pow]
    have hz : (z : R) = v^a * (2^(a+e)*(y : R)+2^a-2^(a+e)) := by
      calc
        (z : R) = (v^a*3^a)*(z : R) := by rw [hi, one_mul]
        _ = v^a * (2^(a+e)*(y : R)+2^a-2^(a+e)) := by
          linear_combination -v^a * hs'
    rw [hz, ih]
    simp only [cylinder, rises, span, List.map_cons, List.sum_cons, pow_add]
    ring

/-- Absolute bit positions: rise starts and fall ends, in alternating order. -/
def positions : ℕ → List Block → List ℕ
  | _, [] => []
  | q, (a,e)::w => (q+a) :: (q+a+e) :: positions (q+a+e) w

/-- Decode the inverse-three exponent from the positions themselves.
Positive positions add their gap from the preceding negative position;
negative positions keep the accumulated rise exponent. -/
def evalBits (v : R) : ℕ → ℕ → Bool → List ℕ → R
  | _, _, _, [] => 0
  | A, q, true, p::ps =>
      v^(A+(p-q))*2^p + evalBits v (A+(p-q)) p false ps
  | A, _, false, p::ps => -v^A*2^p + evalBits v A p true ps

theorem eval_positions (v : R) (w : List Block) (A q : ℕ) :
    evalBits v A q true (positions q w) = v^A*2^q*cylinder v w := by
  induction w generalizing A q with
  | nil => simp [positions, evalBits, cylinder]
  | cons b w ih =>
    obtain ⟨a,e⟩ := b
    simp only [positions, evalBits, Nat.add_sub_cancel_left]
    rw [ih]
    simp only [cylinder, pow_add]
    ring

end Ring

theorem positions_length (q : ℕ) (w : List Block) :
    (positions q w).length = 2*w.length := by
  induction w generalizing q with
  | nil => simp [positions]
  | cons b w ih => simp [positions, ih]; omega

theorem positions_above {w : List Block}
    (hw : ∀ b ∈ w, 0 < b.1 ∧ 0 < b.2) (q : ℕ) :
    ∀ p ∈ positions q w, q < p := by
  induction w generalizing q with
  | nil => simp [positions]
  | cons b w ih =>
    obtain ⟨a,e⟩ := b
    have hb := hw (a,e) (by simp)
    have ht := ih (fun b hb => hw b (by simp [hb])) (q+a+e)
    simp only [positions, List.mem_cons]
    intro p hp
    rcases hp with rfl | rfl | hp
    · omega
    · omega
    · have := ht p hp; omega

theorem positions_pairwise {w : List Block}
    (hw : ∀ b ∈ w, 0 < b.1 ∧ 0 < b.2) (q : ℕ) :
    (positions q w).Pairwise (· < ·) := by
  induction w generalizing q with
  | nil => simp [positions]
  | cons b w ih =>
    obtain ⟨a,e⟩ := b
    have hb := hw (a,e) (by simp)
    have hw' : ∀ b ∈ w, 0 < b.1 ∧ 0 < b.2 :=
      fun b hb => hw b (by simp [hb])
    have ht := positions_above hw' (q+a+e)
    have hi := ih hw' (q+a+e)
    simp only [positions, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨by omega, fun p hp => by have := ht p hp; omega⟩, ht, hi⟩

def invThree (N : ℕ) : ZMod (2^N) :=
  ↑((ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right N))⁻¹)

theorem invThree_mul (N : ℕ) : invThree N * 3 = 1 := by
  unfold invThree
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
    (Units.inv_mul (ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right N)))

theorem two_pow_zero (N p : ℕ) (hp : N ≤ p) : (2 : ZMod (2^N))^p = 0 := by
  have hN : (2 : ZMod (2^N))^N = 0 := by
    have h := ZMod.natCast_self (2^N)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  rw [show p = N+(p-N) by omega, pow_add, hN, zero_mul]

theorem evalBits_zero {N : ℕ} (v : ZMod (2^N)) (ps : List ℕ)
    (hp : ∀ p ∈ ps, N ≤ p) (A q : ℕ) (sign : Bool) :
    evalBits v A q sign ps = 0 := by
  induction ps generalizing A q sign with
  | nil => cases sign <;> rfl
  | cons p ps ih =>
    have h0 := two_pow_zero N p (hp p (by simp))
    have ht := ih (fun p hp' => hp p (by simp [hp']))
    cases sign <;> simp [evalBits, h0, ht]

theorem evalBits_takeWhile {N : ℕ} (v : ZMod (2^N)) (ps : List ℕ)
    (hp : ps.Pairwise (· < ·)) (A q : ℕ) (sign : Bool) :
    evalBits v A q sign ps =
      evalBits v A q sign (ps.takeWhile fun p => decide (p < N)) := by
  induction ps generalizing A q sign with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp hp
    by_cases h : p < N
    · cases sign <;> simp [h, evalBits, ih ht]
    · have hz : ∀ k ∈ p::ps, N ≤ k := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · omega
        · have := hp k hk; omega
      rw [evalBits_zero v (p::ps) hz A q sign]
      simp [h, evalBits]

/-- If a terminal shifted state has enough factors of two, every actual
source is in the inverse cylinder. No converse or row validity is assumed. -/
theorem cylinder_root {N t z y : ℕ} {w : List Block}
    (h : Chain w z y) (hy : 2^t ∣ y) (hN : N ≤ rises w+t) :
    (z : ZMod (2^N)) = cylinder (invThree N) w := by
  obtain ⟨k,hk⟩ := hy
  have hi := chain_identity (invThree N) (invThree_mul N) h
  have hn : N ≤ span w+t := (hN.trans (Nat.add_le_add_right (rises_le_span w) t))
  have hz := two_pow_zero N (span w+t) hn
  rw [hk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hi
  rw [show (invThree N)^(rises w)*2^(span w)*((2 : ZMod (2^N))^t*(k : ZMod (2^N))) =
      (invThree N)^(rises w)*2^(span w+t)*(k : ZMod (2^N)) by rw [pow_add]; ring,
    hz, mul_zero, zero_mul, add_zero] at hi
  exact hi

/-- Every possible violating source below `2^N` is recovered by decoding
at most twice as many increasing bit positions as there are prefix runs. -/
theorem sparse_completeness {N t z y : ℕ} {w : List Block}
    (h : Chain w z y) (hy : 2^t ∣ y) (hN : N ≤ rises w+t) (hz : z < 2^N) :
    ∃ ps : List ℕ, ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, 0 < p ∧ p < N) ∧ ps.length ≤ 2*w.length ∧
      z = (evalBits (invThree N) 0 0 true ps).val := by
  have : NeZero (2^N) := ⟨by positivity⟩
  let ps := (positions 0 w).takeWhile fun p => decide (p < N)
  have hp := positions_pairwise h.positive 0
  have hc := cylinder_root h hy hN
  have he := eval_positions (invThree N) w 0 0
  simp only [pow_zero, one_mul] at he
  have hcut := evalBits_takeWhile (invThree N) (positions 0 w) hp 0 0 true
  have hcast : (z : ZMod (2^N)) = evalBits (invThree N) 0 0 true ps :=
    hc.trans (he.symm.trans hcut)
  refine ⟨ps, hp.sublist (List.takeWhile_sublist _), ?_, ?_, ?_⟩
  · intro p hps
    have hmem := List.takeWhile_subset _ hps
    have hsmall := List.mem_takeWhile_imp hps
    exact ⟨positions_above h.positive 0 p hmem, of_decide_eq_true hsmall⟩
  · exact (List.takeWhile_sublist _).length_le.trans_eq (positions_length 0 w)
  · have hv := congrArg ZMod.val hcast
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hz] using hv

/-- The finite candidate domain uses positions alone, with no free inverse
exponents or unbounded run parameters left to enumerate. -/
def candidateWords (N k : ℕ) : List (List ℕ) :=
  (List.range (2*k+1)).flatMap fun j => (List.range' 1 (N-1)).sublistsLen j

def decode (N : ℕ) (ps : List ℕ) : ℕ :=
  (evalBits (invThree N) 0 0 true ps).val

theorem candidateWords_length (N k : ℕ) :
    (candidateWords N k).length =
      ((List.range (2*k+1)).map fun j => (N-1).choose j).sum := by
  simp [candidateWords, List.length_flatMap, List.length_sublistsLen]

theorem sparse_word_mem {N k : ℕ} {ps : List ℕ}
    (hp : ps.Pairwise (· < ·)) (hb : ∀ p ∈ ps, 0 < p ∧ p < N)
    (hl : ps.length ≤ 2*k) : ps ∈ candidateWords N k := by
  have hs : ps ⊆ List.range' 1 (N-1) := by
    intro p hmem
    have h := hb p hmem
    simp only [List.mem_range'_1]
    omega
  have hsub : ps.Sublist (List.range' 1 (N-1)) :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hp.nodup hs)
      hp (List.pairwise_lt_range' 1)
  apply List.mem_flatMap.mpr
  refine ⟨ps.length, by simp; omega, ?_⟩
  exact List.mem_sublistsLen.mpr ⟨hsub, rfl⟩

/-- Exact coverage theorem for a finite exception search. The sole extra
source when the non-strict height cutoff is used is `z=2^N`. -/
theorem candidate_coverage {N t z y : ℕ} {w : List Block}
    (h : Chain w z y) (hy : 2^t ∣ y) (hN : N ≤ rises w+t) (hz : z ≤ 2^N) :
    z = 2^N ∨ ∃ ps ∈ candidateWords N w.length, z = decode N ps := by
  by_cases he : z = 2^N
  · exact Or.inl he
  obtain ⟨ps,hp,hb,hl,hv⟩ := sparse_completeness h hy hN (by omega)
  exact Or.inr ⟨ps, sparse_word_mem hp hb hl, hv⟩

/-- A check of the finite candidate domain really covers every source.
This leaves the finite check explicit; no specific rise row is assumed. -/
theorem all_sources_of_candidates {N t z y : ℕ} {w : List Block}
    (Good : ℕ → Prop) (h : Chain w z y) (hy : 2^t ∣ y)
    (hN : N ≤ rises w+t) (hz : z ≤ 2^N)
    (hedge : Good (2^N))
    (hcheck : ∀ ps ∈ candidateWords N w.length, Good (decode N ps)) : Good z := by
  rcases candidate_coverage h hy hN hz with he | ⟨ps,hp,hz⟩
  · simpa [he] using hedge
  · simpa [hz] using hcheck ps hp

/-- Bridge from the canonical actual-run predicate, without any new assumption. -/
theorem of_actual_run {a e x y : ℕ} (h : ThreeRiseArithmetic.Run a e x y) :
    Chain [(a,e)] (x+1) (y+1) := by
  obtain ⟨t,hx,hy⟩ := h.quotient
  exact shifted_run (by have := h.apos; omega) (by have := h.epos; omega) hx hy

/-- The terminal rise supplies the missing final divisibility in the actual
`r`-run application, so only the preceding `r-1` runs are encoded. -/
theorem actual_candidate_coverage {N a e z x y : ℕ} {w : List Block}
    (hpref : Chain w z (x+1)) (last : ThreeRiseArithmetic.Run a e x y)
    (hN : N ≤ rises w+a) (hz : z ≤ 2^N) :
    z = 2^N ∨ ∃ ps ∈ candidateWords N w.length, z = decode N ps := by
  obtain ⟨t,hx,_⟩ := last.quotient
  exact candidate_coverage hpref ⟨t,hx⟩ hN hz

theorem chain_of_actual_runs (a e x : ℕ → ℕ) (k : ℕ)
    (hr : ∀ i < k, ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1))) :
    Chain ((List.range k).map fun i => (a i,e i)) (x 0+1) (x k+1) := by
  induction k with
  | zero => simpa using Chain.nil (x 0+1)
  | succ k ih =>
    have hpref := ih (fun i hi => hr i (by omega))
    have hlast := of_actual_run (hr k (by omega))
    simpa [List.range_succ] using hpref.append hlast

/-- Direct actual-run statement: a violating `(k+1)`-run start uses at most
`2*k` positions. No caller-supplied cylinder or chain hypothesis remains. -/
theorem actual_row_coverage (N k : ℕ) (a e x : ℕ → ℕ)
    (hr : ∀ i < k+1, ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hN : N ≤ ((List.range (k+1)).map a).sum) (hx : x 0+1 ≤ 2^N) :
    x 0+1 = 2^N ∨ ∃ ps ∈ candidateWords N k, x 0+1 = decode N ps := by
  have hpref := chain_of_actual_runs a e x k (fun i hi => hr i (by omega))
  have hs : rises ((List.range k).map fun i => (a i,e i)) + a k =
      ((List.range (k+1)).map a).sum := by
    simp [rises, List.map_map, List.range_succ, Function.comp_def]
  have htotal : N ≤ rises ((List.range k).map fun i => (a i,e i)) + a k := by
    simpa only [hs] using hN
  simpa only [List.length_map, List.length_range] using
    actual_candidate_coverage hpref (hr k (by omega)) htotal hx

/-- A finite row checker may ignore the decoded zero, which is not an
actual shifted positive source. -/
theorem actual_row_check (N k : ℕ) (a e x : ℕ → ℕ) (Good : ℕ → Prop)
    (hr : ∀ i < k+1, ThreeRiseArithmetic.Run (a i) (e i) (x i) (x (i+1)))
    (hN : N ≤ ((List.range (k+1)).map a).sum) (hx : x 0+1 ≤ 2^N)
    (hedge : Good (2^N))
    (hcheck : ∀ ps ∈ candidateWords N k, 0 < decode N ps → Good (decode N ps)) :
    Good (x 0+1) := by
  rcases actual_row_coverage N k a e x hr hN hx with he | ⟨ps,hp,he⟩
  · simpa only [he] using hedge
  · have hpos : 0 < decode N ps := by omega
    simpa only [he] using hcheck ps hp hpos

end CollatzConjecture.RunCylinder
