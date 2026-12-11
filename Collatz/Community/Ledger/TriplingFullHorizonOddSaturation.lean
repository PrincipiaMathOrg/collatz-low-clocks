import Collatz.Community.Ledger.TriplingFullHorizonProgression
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Collatz.Community.Ledger.TriplingMersenneSupport

/-! Exact uniform odd-modulus saturation of full-horizon occupancy in the
original 18,822-row sparse table. The ternary siblings use the physical
parent and its original binary source horizon. See Principia n-8f1fe80bf8. -/

/-! Restricting a source progression to a prescribed parameter class of odd
modulus preserves unbounded occupancy through the full source horizon. -/

namespace CollatzConjecture.FullHorizonOccupancy

theorem odd_restriction_iff (N q O s : ℕ) (hq : 0 < q) (hO : 0 < O) (hodd : Odd O) :
    (∀ K, ∃ n, K < n ∧ n ≡ N [MOD q] ∧ Live n) ↔
      ∀ K, ∃ n, K < n ∧ n ≡ N + q * s [MOD q * O] ∧ Live n := by
  have hval : (q * O).factorization 2 = q.factorization 2 := by
    simp [Nat.factorization_mul hq.ne' hO.ne',
      Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat]
  have hshift : N + q * s ≡ N [MOD q] := by simp [Nat.ModEq]
  obtain ⟨v, hv, _⟩ := odd_factor q hq
  have hdyadic : 2 ^ (q.factorization 2) ∣ q := ⟨v, hv⟩
  have hs (i : ℕ) (hi : i ≤ q.factorization 2) :
      shortcutSlope i (N + q * s) = shortcutSlope i N :=
    slope_eq_of_modEq (hshift.of_dvd ((pow_dvd_pow 2 hi).trans hdyadic))
  rw [progression_iff N q hq, progression_iff _ _ (Nat.mul_pos hq hO), hval]
  constructor <;> intro h i hi <;> simpa only [hs i hi] using h i hi

end CollatzConjecture.FullHorizonOccupancy

/-! Odd precision in a full-horizon parent cylinder is needed only up to
the odd divisors of the physical parent stride. -/
namespace CollatzConjecture.FullHorizonOccupancy

private theorem affine_cofinal_iff (N q : ℕ) (hq : 0 < q) :
    (∀ K, ∃ e, K < e ∧ Live (N+q*e)) ↔
      ∀ K, ∃ n, K < n ∧ n ≡ N [MOD q] ∧ Live n := by
  constructor
  · intro h K
    obtain ⟨e, large, alive⟩ := h K
    have he : e ≤ q*e := by simpa using Nat.mul_le_mul_right e (show 1 ≤ q by omega)
    exact ⟨_, by omega, Nat.add_modulus_mul_modEq_iff.mpr .rfl, alive⟩
  · intro h K
    obtain ⟨n, large, residue, alive⟩ := h (N+q*K)
    obtain ⟨e, he⟩ := (Nat.modEq_iff_exists_eq_add (show N≤n by omega)).mp residue.symm
    refine ⟨e, ?_, he ▸ alive⟩
    by_contra! bad
    have := Nat.mul_le_mul_left q bad
    omega

/-- A prescribed odd subprogression keeps exactly the same full-horizon
cofinality, in the unbounded ray parameter. -/
theorem parameter_odd_restriction_iff (N q O s : ℕ) (hq : 0<q) (hO : 0<O) (ho : Odd O) :
    (∀ K, ∃ e, K < e ∧ Live (N+q*e)) ↔
      ∀ K, ∃ e, K < e ∧ Live (N+q*(s+O*e)) := by
  rw [affine_cofinal_iff _ _ hq, odd_restriction_iff _ _ _ s hq hO ho,
    ← affine_cofinal_iff _ _ (Nat.mul_pos hq hO)]
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem cofinal_partition (P : ℕ → Prop) (p : ℕ) (hp : 0 < p)
    (h : ∀ K, ∃ t, K < t ∧ P t) :
    ∃ u < p, ∀ K, ∃ t, K < t ∧ t % p = u ∧ P t := by
  by_contra! bad
  choose! k hk using bad
  let bound := ((List.range p).map k).foldr max 0
  have le_bound (u : ℕ) (hu : u < p) : k u ≤ bound := by
    have in_list : k u ∈ (List.range p).map k := List.mem_map_of_mem (List.mem_range.mpr hu)
    dsimp only [bound]
    generalize (List.range p).map k = xs at in_list ⊢
    induction xs with
    | nil => simp at in_list
    | cons a xs ih =>
      rcases List.mem_cons.mp in_list with ha | hi
      · simp [ha]
      · exact (ih hi).trans (le_max_right _ _)
  obtain ⟨t,large,ht⟩ := h bound
  have hres := Nat.mod_lt t hp
  exact hk (t%p) hres t ((le_bound _ hres).trans_lt large) rfl ht

private theorem affine_constant {C D O : ℕ} (t : ℕ) :
    C+D*t ≡ C [MOD Nat.gcd D O] := by
  apply Nat.add_modEq_left_iff.mpr
  exact (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)

private theorem affine_residue_witness {Y F b O : ℕ} (hF : 0<F) (hO : 0<O)
    (h : Y ≡ b [MOD Nat.gcd F O]) :
    ∃ s, Y+F*s ≡ b [MOD O] := by
  obtain ⟨x,hx,hb⟩ := Nat.chineseRemainder' h
  let z := x+F*(O*Y)
  have big : Y ≤ z := by
    have h₁ : Y ≤ O*Y := by simpa using Nat.mul_le_mul_right Y (show 1≤O by omega)
    have h₂ : O*Y ≤ F*(O*Y) := by
      simpa using Nat.mul_le_mul_right (O*Y) (show 1≤F by omega)
    dsimp [z]
    omega
  have hf : z ≡ Y [MOD F] := Nat.add_modulus_mul_modEq_iff.mpr hx
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_exists_eq_add big).mp hf.symm
  refine ⟨s, hs ▸ ?_⟩
  change x+F*(O*Y) ≡ b [MOD O]
  rw [show F*(O*Y)=O*(F*Y) by ring]
  exact Nat.add_modulus_mul_modEq_iff.mpr hb

/-- For an affine physical parent and a positive-stride source, all odd
parent information beyond its common divisor with the parent stride can be
discarded at every fixed binary precision. Bounds are on the parameter. -/
theorem ray_odd_cylinder_iff (A B C D j a b O : ℕ) (hB : 0<B) (hD : 0<D)
    (hO : 0<O) (ho : Odd O) :
    (∀ K, ∃ t, K<t ∧ C+D*t ≡ a [MOD 2^j] ∧ C+D*t ≡ b [MOD O] ∧ Live (A+B*t)) ↔
      ∀ K, ∃ t, K<t ∧ C+D*t ≡ a [MOD 2^j] ∧ C+D*t ≡ b [MOD Nat.gcd D O] ∧ Live (A+B*t) := by
  let p := 2^j
  have hp : 0<p := by positivity
  constructor
  · intro h K
    obtain ⟨t,ht,ha,hb,hl⟩ := h K
    exact ⟨t,ht,ha,hb.of_dvd (Nat.gcd_dvd_right D O),hl⟩
  · intro coarse
    obtain ⟨u, _, unbounded⟩ := cofinal_partition _ p hp coarse
    obtain ⟨ref,_,href,hdy,hcompat,_⟩ := unbounded 0
    have hbase : C+D*u ≡ a [MOD p] := by
      have h : ref ≡ u [MOD p] := href ▸ (Nat.mod_modEq ref p).symm
      exact ((h.mul_left D).add_left C).symm.trans hdy
    have hg : C+D*u ≡ b [MOD Nat.gcd (D*p) O] := by
      have cop : Nat.Coprime p O := ho.coprime_two_left.pow_left j
      rw [cop.gcd_mul_right_cancel D]
      exact (affine_constant (O:=O) u).trans ((affine_constant ref).symm.trans hcompat)
    obtain ⟨s, hs⟩ := affine_residue_witness (Nat.mul_pos hD hp) hO hg
    have hc : ∀ K, ∃ e, K<e ∧ Live ((A+B*u)+(B*p)*e) := by
      intro K
      obtain ⟨t,ht,hr,_,_,alive⟩ := unbounded (u+p*K)
      have he : t = u+p*(t/p) := by rw [← hr, Nat.mod_add_div]
      have heK : K<t/p := by
        by_contra! bad
        have := Nat.mul_le_mul_left p bad
        omega
      refine ⟨t/p,heK,?_⟩
      convert alive using 1
      rw [show (A+B*u)+(B*p)*(t/p)=A+B*(u+p*(t/p)) by ring, ← he]
    have fine := (parameter_odd_restriction_iff (A+B*u) (B*p) O s
      (Nat.mul_pos hB hp) hO ho).mp hc
    intro K
    obtain ⟨e,he,alive⟩ := fine K
    let t := u+p*(s+O*e)
    have hlarge : K<t := by
      have h₁ : e≤O*e := by simpa using Nat.mul_le_mul_right e (show 1≤O by omega)
      have h₂ : s+O*e≤p*(s+O*e) := by
        simpa using Nat.mul_le_mul_right (s+O*e) (show 1≤p by omega)
      dsimp [t]
      omega
    have ht : t ≡ u [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
    refine ⟨t,hlarge,((ht.mul_left D).add_left C).trans hbase,?_,?_⟩
    · rw [show C+D*t=(C+D*u+D*p*s)+O*(D*p*e) by dsimp [t]; ring]
      exact Nat.add_modulus_mul_modEq_iff.mpr hs
    · rw [show A+B*t=A+B*u+(B*p)*(s+O*e) by dsimp [t]; ring]
      exact alive

#print axioms ray_odd_cylinder_iff

end CollatzConjecture.FullHorizonOccupancy

/-! Odd-modulus saturation of cofinal physical sparse-parent cylinders. All
statements retain the original source horizon and the parent's dyadic residue. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

private theorem size_drops_eq (n : ℕ) :
    drops n n.size n = drops n (n.log2+1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · decide
  · have h : n.size = n.log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
        (Nat.lt_size.mpr (Nat.log2_self_le hp.ne'))
    rw [h]

/-- For a positive source the horizons agree; the zero source never has a
strict positive drop. Thus the resulting physical sparse predicates coincide. -/
theorem sparse_size_eq_log2 (rays : List RequestRay) (c : ℕ) :
    sparse Nat.size rays c = sparse (fun n => n.log2+1) rays c := by
  apply Bool.eq_iff_iff.mpr
  simp only [sparse_iff,size_drops_eq]

/-- The hypotheses common to a table of physical 214 requests. -/
def FixedProfile (rays : List RequestRay) : Prop := ∀ r ∈ rays,
  0<r.sourceStride ∧ 0<r.parentStride ∧ r.parentBase%144=10 ∧ 144 ∣ r.parentStride

private theorem fixed_profile_at {r : RequestRay} (hb : r.parentBase%144=10)
    (hd : 144 ∣ r.parentStride) (t : ℕ) : parent r t%144=10 := by
  obtain ⟨v,hv⟩ := hd
  simp [parent,hv,Nat.add_mod,Nat.mul_assoc,hb]

private theorem profile_cons (cs : List (ℕ × ℕ)) (p : ℕ) :
    ParentCylinder ((144,10)::cs) p ↔ ParentCylinder cs p ∧ p%144=10 := by
  simp [ParentCylinder,Nat.ModEq,and_comm]

private theorem sparse_cofactor_iff (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (good : FixedProfile rays) (mods : ∀ c ∈ cs, 0<c.1) :
    CofinalParents (fun c => ParentCylinder cs c ∧ sparse Nat.size rays c=true) ↔
      ∃ r∈rays, ∀ K, ∃ t, K<t ∧ ParentCylinder cs (parent r t) ∧ Live (source r t) := by
  constructor
  · intro h
    have h' : CofinalParents (fun c => ParentCylinder cs c ∧
        sparse (fun n => n.log2+1) rays c=true) := by
      simpa only [sparse_size_eq_log2] using h
    have strides : ∀ r∈rays, 0<r.sourceStride ∧ 0<r.parentStride :=
      fun r hr => ⟨(good r hr).1,(good r hr).2.1⟩
    obtain ⟨r,hr,t₀,m,hm,cell,test⟩ :=
      (sparse_parentCylinder_cofinal_iff rays cs strides mods).1 h'
    obtain ⟨hs,hp⟩ := strides r hr
    have unbounded := (ray_cofinal_iff (ParentCylinder cs) r hs hp hm
      (fun t => (profile_cons _ _).symm.trans (cell t))).2 test
    refine ⟨r,hr,fun K => ?_⟩
    obtain ⟨t,large,inside,_,survives⟩ := unbounded (parent r K)
    have hKt : K<t := by
      by_contra! small
      exact (Nat.not_le_of_gt large) (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _)
    have ht : 0<t := by omega
    have positive : 0 < source r t := by dsimp [source]; positivity
    exact ⟨t,hKt,inside,(live_iff_drops positive).2 survives⟩
  · rintro ⟨r,hr,row⟩ K
    obtain ⟨t,large,inside,alive⟩ := row K
    obtain ⟨_,hp,hb,hd⟩ := good r hr
    have ht : t ≤ r.parentStride*t := by simpa using Nat.mul_le_mul_right t hp
    refine ⟨_,large.trans_le (ht.trans (Nat.le_add_left _ _)),inside,?_⟩
    rw [sparse_size_eq_log2]
    exact sparse_of_request hr hp (fixed_profile_at hb hd t) ((live_iff_drops alive.1).1 alive)

/-- Cofinal occupancy of a mixed parent cylinder for the original sparse test. -/
def MixedOccupancy (rays : List RequestRay) (j a O b : ℕ) : Prop :=
  CofinalParents (fun c => ParentCylinder [(2^j,a),(O,b)] c ∧ sparse Nat.size rays c=true)

private theorem mixed_iff (rays : List RequestRay) (j a O b : ℕ)
    (good : FixedProfile rays) (hO : 0<O) :
    MixedOccupancy rays j a O b ↔
      ∃ r∈rays, ∀ K, ∃ t, K<t ∧ parent r t ≡ a [MOD 2^j] ∧
        parent r t ≡ b [MOD O] ∧ Live (source r t) := by
  have mods : ∀ c ∈ ([(2^j,a),(O,b)] : List (ℕ × ℕ)), 0<c.1 := by
    simp [hO]
  rw [MixedOccupancy,sparse_cofactor_iff rays _ good mods]
  simp [ParentCylinder,and_assoc]

/-- Odd part of a stride. -/
def oddStride (d : ℕ) : ℕ := d / 2^(d.factorization 2)

private theorem gcd_divides_oddStride (D O : ℕ) (ho : Odd O) : Nat.gcd D O ∣ oddStride D := by
  have cop : (Nat.gcd D O).Coprime (2^(D.factorization 2)) :=
    (ho.coprime_two_right.pow_right _).of_dvd_left (Nat.gcd_dvd_right _ _)
  apply cop.dvd_of_dvd_mul_left
  change Nat.gcd D O ∣ 2^(D.factorization 2)*(D / 2^(D.factorization 2))
  rw [Nat.mul_div_cancel' (Nat.ordProj_dvd D 2)]
  exact Nat.gcd_dvd_left _ _

/-- If all odd parts of the parent strides divide V, a parent observation
modulo any odd O can affect cofinality only through gcd(O,V). -/
theorem table_odd_modulus_iff (rays : List RequestRay) (j a O b V : ℕ)
    (good : FixedProfile rays) (hO : 0<O) (odd : Odd O)
    (divides : ∀ r∈rays, oddStride r.parentStride ∣ V) :
    MixedOccupancy rays j a O b ↔ MixedOccupancy rays j a (Nat.gcd O V) b := by
  rw [mixed_iff rays j a O b good hO,mixed_iff rays j a _ b good (Nat.gcd_pos_of_pos_left V hO)]
  constructor
  · rintro ⟨r,hr,row⟩
    refine ⟨r,hr,fun K => ?_⟩
    obtain ⟨t,ht,ha,hb,hl⟩ := row K
    exact ⟨t,ht,ha,hb.of_dvd (Nat.gcd_dvd_left O V),hl⟩
  · rintro ⟨r,hr,row⟩
    have dg : Nat.gcd r.parentStride O ∣ Nat.gcd O V := Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      ((gcd_divides_oddStride _ _ odd).trans (divides r hr))
    obtain ⟨hs,hp,_⟩ := good r hr
    refine ⟨r,hr,(ray_odd_cylinder_iff _ _ _ _ j a b O hs hp hO odd).2 ?_⟩
    intro K
    obtain ⟨t,ht,ha,hb,hl⟩ := row K
    exact ⟨t,ht,ha,hb.of_dvd dg,hl⟩

private theorem gcd_three_powers (a b : ℕ) : Nat.gcd (3^a) (3^b) = 3^(min a b) := by
  rcases le_total a b with hab | hba
  · rw [Nat.min_eq_left hab, Nat.gcd_eq_left (pow_dvd_pow 3 hab)]
  · rw [Nat.min_eq_right hba,Nat.gcd_comm,Nat.gcd_eq_left (pow_dvd_pow 3 hba)]

/-- When the maximum odd stride divisor is 3^e, ternary cylinders stabilize
at depth e for every fixed parental dyadic residue. -/
theorem ternary_depth_iff (rays : List RequestRay) (j a w b e : ℕ)
    (good : FixedProfile rays) (divides : ∀ r∈rays, oddStride r.parentStride ∣ 3^e) :
    MixedOccupancy rays j a (3^w) b ↔ MixedOccupancy rays j a (3^min w e) b := by
  simpa only [gcd_three_powers] using (table_odd_modulus_iff rays j a (3^w) b (3^e) good
    (by positivity) ((by decide : Odd (3:ℕ)).pow) divides)

/-- A finite certificate for the physical paper table. The factor count is
executable, and all four profile conditions are checked on each decoded ray. -/
def paperOddStrideCertificate : Bool := TriplingMersenneSupport.paperRequests.all (fun r =>
  decide (0<r.sourceStride ∧ 0<r.parentStride ∧ r.parentBase%144=10 ∧ 144∣r.parentStride ∧
    (r.parentStride / 2^(r.parentStride.primeFactorsList.count 2)) ∣ 3^16))

/-- The paper-table certificate reduces every cofinal ternary question,
at a fixed dyadic depth, to the same residue at depth at most 16. -/
theorem paper_ternary_depth16 (cert : paperOddStrideCertificate=true) (j a w b : ℕ) :
    MixedOccupancy TriplingMersenneSupport.paperRequests j a (3^w) b ↔
    MixedOccupancy TriplingMersenneSupport.paperRequests j a (3^min w 16) b := by
  have hc := List.all_eq_true.mp cert
  simp only [decide_eq_true_eq,Nat.primeFactorsList_count_eq] at hc
  apply ternary_depth_iff
  · intro r hr
    obtain ⟨hs,hp,hb,hd,_⟩ := hc r hr
    exact ⟨hs,hp,hb,hd⟩
  · exact fun r hr => (hc r hr).2.2.2.2

#print axioms table_odd_modulus_iff
#print axioms ternary_depth_iff
#print axioms paper_ternary_depth16
end CollatzConjecture.FullHorizonOccupancy

/-! A uniform bound on every parent stride in the original paper table. The
proof checks the finite alphabet of the original canonical Huffman decoder. -/
namespace CollatzConjecture.TriplingPaperStrideBounds

open TriplingOneFamilySparseRequests TriplingMersenneSupport

set_option maxRecDepth 4000

/-- At each code length, cap is the number of input prefixes still unassigned. -/
private def alphabetOK (test : Int → Bool) : ℕ → Codebook → Bool
  | cap, [] => cap == 0
  | cap, row :: later =>
    row.toList.all test && alphabetOK test (2*cap-row.size) later

private theorem symbol_ok (test : Int → Bool)
    (read : Codebook → ℕ → ℕ → Int × ℕ)
    (step : ∀ row later path bits, read (row::later) path bits =
      if h : 2*path+bits%2 < row.size then (row[2*path+bits%2], bits/2)
      else read later (2*path+bits%2-row.size) (bits/2))
    (book : Codebook) (cap path bits : ℕ)
    (ha : alphabetOK test cap book = true) (hp : path < cap) :
    test (read book path bits).1 = true := by
  induction book generalizing cap path bits with
  | nil => simp [alphabetOK] at ha; omega
  | cons row later ih =>
    simp only [alphabetOK, Bool.and_eq_true] at ha
    rw [step]
    split
    next h => exact List.all_eq_true.mp ha.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem h))
    next h => apply ih _ _ _ ha.2; omega

private def goodSource (s : Int) : Bool := decide (0 < s.toNat)
private def goodIndex (d : Int) : Bool :=
  decide (0 < d.toNat ∧ d.toNat ∣ 2^41 * 3^14)

private theorem all_source_symbols : alphabetOK goodSource 1 sourceStrides = true := by decide
private theorem all_index_symbols : alphabetOK goodIndex 1 indexStrides = true := by decide

/-- Input-independent certifications of the paper's physical request representation. -/
def GoodRay (r : RequestRay) : Prop :=
  0 < r.sourceStride ∧ 0 < r.parentStride ∧ r.parentBase % 144 = 10 ∧
    144 ∣ r.parentStride ∧ r.parentStride ∣ 2^45 * 3^16

private theorem mk_good (n s k d : ℕ) (hs : 0<s) (hd : 0<d ∧ d ∣ 2^41 * 3^14) :
    GoodRay ⟨n,s,10+144*k,144*d⟩ := by
  refine ⟨hs,Nat.mul_pos (by decide) hd.1,by change (10+144*k)%144=10; omega,
    dvd_mul_right _ _, ?_⟩
  exact (by convert Nat.mul_dvd_mul_left 144 hd.2 using 1 : 144*d ∣ 2^45 * 3^16)

private theorem all_chunks_good
    (read : ℕ → ℕ → ℕ → List RequestRay) (unpack : String → ℕ)
    (hread : ∀ k prev bits, ∀ r ∈ read k prev bits, GoodRay r)
    {r : RequestRay} (hr : r ∈ initialRequests ++ chunks.flatMap
      (fun c => read c.1 c.2.1 (unpack c.2.2))) : GoodRay r := by
  rcases List.mem_append.mp hr with hi | hl
  · simp [initialRequests] at hi
    rcases hi with rfl | rfl <;> unfold GoodRay <;> decide
  · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hl
    exact hread _ _ _ _ hc

private structure DecodeRefs where
  read : ℕ → ℕ → ℕ → List RequestRay
  unpack : String → ℕ
  eqn : paperRequests = initialRequests ++ chunks.flatMap (fun r => read r.1 r.2.1 (unpack r.2.2))

private def decodeRefs : DecodeRefs := by
  exact ⟨_, _, rfl⟩

def paperReader := decodeRefs.read
def paperUnpack := decodeRefs.unpack

theorem paperRequests_eq : paperRequests = initialRequests ++ chunks.flatMap
    (fun r => paperReader r.1 r.2.1 (paperUnpack r.2.2)) := decodeRefs.eqn


attribute [local irreducible] sourceDeltas sourceStrides parentResiduals indexStrides

private structure RunRef where
  run : Codebook → ℕ → ℕ → Int × ℕ
  base : ∀ b p, (paperReader 1 p b).head?.map RequestRay.sourceBase =
    some (((p : Int) + (run sourceDeltas 0 b).1).toNat)

private def runRef : RunRef := by exact ⟨_, by intros; rfl⟩


private theorem rows_step (count previous bits : ℕ) : paperReader (count+1) previous bits =
    let (delta, b₁) := runRef.run sourceDeltas 0 bits
    let (s, b₂) := runRef.run sourceStrides 0 b₁
    let (offset, b₃) := runRef.run parentResiduals 0 b₂
    let (d, b₄) := runRef.run indexStrides 0 b₃
    let n := ((previous : Int) + delta).toNat
    let k := (((d.toNat * n / s.toNat : ℕ) : Int) + offset).toNat
    ⟨n, s.toNat, 10 + 144*k, 144*d.toNat⟩ :: paperReader count n b₄ := by rfl

private theorem run_step (row : Array Int) (later : Codebook) (path bits : ℕ) :
    runRef.run (row::later) path bits =
      if h : 2*path + bits%2 < row.size then (row[2*path+bits%2],bits/2)
      else runRef.run later (2*path+bits%2-row.size) (bits/2) := by rfl

private theorem rows_good (count prev bits : ℕ) : ∀ r ∈ paperReader count prev bits, GoodRay r := by
  induction count generalizing prev bits with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ k ih =>
    intro r hr
    rw [rows_step] at hr
    rcases h₁ : runRef.run sourceDeltas 0 bits with ⟨delta,b₁⟩
    rcases h₂ : runRef.run sourceStrides 0 b₁ with ⟨s,b₂⟩
    rcases h₃ : runRef.run parentResiduals 0 b₂ with ⟨offset,b₃⟩
    rcases h₄ : runRef.run indexStrides 0 b₃ with ⟨d,b₄⟩
    simp only [h₁,h₂,h₃,h₄] at hr
    rcases List.mem_cons.mp hr with hr | rest
    · subst r
      apply mk_good
      · have q := symbol_ok goodSource runRef.run run_step sourceStrides 1 0 b₁ all_source_symbols (by decide)
        rw [h₂] at q
        exact of_decide_eq_true q
      · have q := symbol_ok goodIndex runRef.run run_step indexStrides 1 0 b₃ all_index_symbols (by decide)
        rw [h₄] at q
        exact of_decide_eq_true q
    · exact ih _ _ _ rest

theorem every_paper_ray {r : RequestRay} (hr : r ∈ paperRequests) : GoodRay r := by
  rw [paperRequests_eq] at hr
  exact all_chunks_good _ _ rows_good hr

#print axioms every_paper_ray
end CollatzConjecture.TriplingPaperStrideBounds

/-! Beyond sixteen physical ternary digits, no further odd refinement changes
cofinal support in the original table. Binary depth remains arbitrary. -/
namespace CollatzConjecture.FullHorizonOccupancy

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperStrideBounds

theorem original_odd_strides {r : RequestRay} (hr : r ∈ paperRequests) :
    oddStride r.parentStride ∣ 3^16 := by
  obtain ⟨_,hpos,_,_,hd⟩ := every_paper_ray hr
  have hcop : (oddStride r.parentStride).Coprime (2^45) :=
    (Nat.coprime_ordCompl Nat.prime_two hpos.ne').symm.pow_right _
  apply hcop.dvd_of_dvd_mul_left
  exact (Nat.ordCompl_dvd r.parentStride 2).trans hd

theorem physical_profile : FixedProfile paperRequests := by
  intro r hr
  obtain ⟨hs,hp,hb,hd,_⟩ := every_paper_ray hr
  exact ⟨hs,hp,hb,hd⟩

/-- All odd observations on actual sparse parents reduce to the greatest common
divisor of the observed modulus and 3^16, at every binary depth. -/
theorem original_odd_modulus (j a O b : ℕ) (hO : 0 < O) (ho : Odd O) :
    MixedOccupancy paperRequests j a O b ↔
      MixedOccupancy paperRequests j a (Nat.gcd O (3^16)) b :=
  table_odd_modulus_iff _ _ _ _ _ _ physical_profile hO ho (fun _ hr => original_odd_strides hr)

/-- The universal ternary saturation depth of the physical table is at most 16. -/
theorem original_ternary_saturation (j a w b : ℕ) :
    MixedOccupancy paperRequests j a (3^w) b ↔
      MixedOccupancy paperRequests j a (3^min w 16) b :=
  ternary_depth_iff _ _ _ _ _ _ physical_profile (fun _ hr => original_odd_strides hr)

#print axioms original_ternary_saturation
#print axioms original_odd_modulus
end CollatzConjecture.FullHorizonOccupancy

/-! Sharp ternary precision for the physical sparse set S. Row 8200
supplies unbounded witnesses above a depth-13 sibling shared by the two
classes. The empty sibling reduces to a row-by-row incidence certificate. -/
namespace CollatzConjecture.TriplingPaperTernarySharpness
open FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport

def witnessRay : RequestRay := ⟨709659,497664,982141210,688747536⟩

def initialRay : RequestRay := ⟨615,576,154,144⟩

def emptyRowAllowed (r : RequestRay) : Bool :=
  decide (r = initialRay) ||
  decide (r.parentBase % Nat.gcd r.parentStride (144*65536) ≠
    (10+144*65527) % Nat.gcd r.parentStride (144*65536)) ||
  decide (r.parentBase % Nat.gcd r.parentStride (144*4782969) ≠
    (10+144*443133) % Nat.gcd r.parentStride (144*4782969))

def emptyTableCertificate : Bool := paperRequests.all emptyRowAllowed

private abbrev Chunk := ℕ × ℕ × String

private def indexedChunk (decode : Chunk → List RequestRay) : List Chunk → ℕ → Option RequestRay
  | [], _ => none
  | r::rs, i => if i < r.1 then (decode r)[i]? else indexedChunk decode rs (i-r.1)

private theorem indexedChunk_spec (decode : Chunk → List RequestRay)
    (sizes : ∀ r, (decode r).length = r.1) (rs : List Chunk) (i : ℕ) :
    (rs.flatMap decode)[i]? = indexedChunk decode rs i := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, indexedChunk]
    split_ifs with hi
    · exact List.getElem?_append_left (by rwa [sizes])
    · rw [List.getElem?_append_right (by rw [sizes]; omega),sizes,ih]

private theorem lookup_from_reader (rows : ℕ → ℕ → ℕ → List RequestRay) (bits : String → ℕ)
    (hr : ∀ k n b, (rows k n b).length = k) (q : ℕ) :
    (initialRequests ++ chunks.flatMap (fun r => rows r.1 r.2.1 (bits r.2.2)))[2+q]? =
    indexedChunk (fun r => rows r.1 r.2.1 (bits r.2.2)) chunks q := by
  rw [List.getElem?_append_right (by change 2 ≤ 2+q; omega)]
  simp only [show initialRequests.length=2 from rfl, Nat.add_sub_cancel_left]
  exact indexedChunk_spec _ (fun _ => hr _ _ _) _ _


set_option maxRecDepth 120000 in
theorem original_8200 : paperRequests[8200]? = some witnessRay := by
  unfold paperRequests
  rw [show 8200 = 2+8198 by decide, lookup_from_reader]
  · rfl
  · intro k n b
    induction k generalizing n b with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

private theorem witness_prefix (i : ℕ) (hi : i ≤ 27) :
    2^i ≤ shortcutSlope i 8360469531 := by
  have h : (List.range 28).all (fun j => decide (2^j ≤ shortcutSlope j 8360469531))=true :=
    by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr (by omega)))

private theorem witness_val : (32614907904 : ℕ).factorization 2 = 27 := by
  have hg : (2:ℕ)^27 * 3^5=32614907904 := by decide
  rw [← hg, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow]
  simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three]

/-- The surviving requests come from the designated original ray, with exact parameter
16798+65536e. The bound K is on the physical parent 10+144k. -/
theorem occupied_sibling (K : ℕ) :
    ∃ e k, K < 10+144*k ∧ k%65536=65527 ∧ k%4782969=2037456 ∧
      k=6820425+4782969*(16798+65536*e) ∧ S (10+144*k) := by
  have cofinal := (progression_iff 8360469531 32614907904 (by decide)).2
    (fun i hi => witness_prefix i (by rwa [witness_val] at hi))
  obtain ⟨n,hn,modulo,alive⟩ := cofinal (8360469531+32614907904*K)
  obtain ⟨e,he⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 8360469531≤n)).1 modulo.symm
  let t := 16798+65536*e
  let k := 6820425+4782969*t
  have hs : source witnessRay t=n := by dsimp [source,witnessRay,t]; omega
  have hp : parent witnessRay t=10+144*k := by dsimp [parent,witnessRay,k]; omega
  have hk : K<e := by omega
  refine ⟨e,k,?_,?_,?_,rfl,?_⟩
  · dsimp [k,t]; omega
  · dsimp [k,t]; omega
  · dsimp [k,t]; omega
  · unfold S
    rw [sparse_size_eq_log2,← hp]
    apply sparse_of_request (List.mem_of_getElem? original_8200) (by decide)
    · rw [hp]; omega
    · rw [hs]
      exact (live_iff_drops alive.1).1 alive

private theorem gcd_incidence {r : RequestRay} {t k a m : ℕ}
    (hparent : parent r t=10+144*k) (hres : k ≡ a [MOD m]) :
    r.parentBase ≡ 10+144*a [MOD Nat.gcd r.parentStride (144*m)] := by
  let g := Nat.gcd r.parentStride (144*m)
  have hf : parent r t ≡ r.parentBase [MOD g] :=
    Nat.add_modEq_left_iff.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
  have hscale : 10+144*k ≡ 10+144*a [MOD 144*m] := (hres.mul_left' 144).add_left 10
  exact hf.symm.trans (hparent ▸ hscale.of_dvd (Nat.gcd_dvd_right _ _))

set_option maxHeartbeats 2000000 in
/-- No original sparse parent lies in the other sibling if the finite list
of incompatible rays passes. Its single allowed ray contracts at step ten. -/
theorem empty_sibling (cert : emptyTableCertificate=true) {k : ℕ}
    (h₂ : k%65536=65527) (h₃ : k%4782969=443133) : ¬ S (10+144*k) := by
  intro hs
  unfold S at hs
  rw [sparse_size_eq_log2] at hs
  obtain ⟨r,hr,t,_,hp,_,nodrop⟩ := sparse_iff.mp hs
  have hda : k ≡ 65527 [MOD 65536] := h₂
  have hta : k ≡ 443133 [MOD 4782969] := h₃
  have hd := gcd_incidence hp hda
  have ht := gcd_incidence hp hta
  have hall := (List.all_eq_true.mp cert) r hr
  have hr0 : r=initialRay := by
    simp only [emptyRowAllowed,Bool.or_eq_true,decide_eq_true_eq] at hall
    rcases hall with (hr0 | bad) | bad
    · exact hr0
    · exact False.elim (bad hd)
    · exact False.elim (bad ht)
  clear cert hall hr hd ht
  subst r
  have htk : 1+t=k := by change 154+144*t=10+144*k at hp; omega
  have hm : source initialRay t ≡ 999 [MOD 1024] := by
    change (615+576*t)%1024=999
    omega
  have hn : 0<source initialRay t := by change 0<615+576*t; omega
  have hc : shortcutSlope 10 999 < 1024 := by decide
  have cap := contracting_bound (i:=10) (N:=999) hm hc
    ((live_iff_drops hn).2 nodrop)
  have cutoff : max (2^(10-1)-1) (offset 10 999 / (2^10-shortcutSlope 10 999))=511 := by decide
  rw [cutoff] at cap
  change 615+576*t≤511 at cap
  omega

set_option maxHeartbeats 2000000 in
/-- At physical dyadic precision 20 the upper sibling is cofinally occupied. -/
theorem physical_occupied : MixedOccupancy paperRequests 20 1047290 (3^16) 35113348 := by
  intro K
  obtain ⟨_,k,large,hd,ht,_,hs⟩ := occupied_sibling K
  refine ⟨10+144*k,large,?_,hs⟩
  clear hs large
  simp only [ParentCylinder,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,Nat.ModEq]
  change (10+144*k)%1048576=1047290 ∧ (10+144*k)%43046721=35113348
  constructor <;> omega

/-- The other physical sibling is empty at every parent, including every
finite exception to cofinality. -/
theorem physical_empty (cert : emptyTableCertificate=true) {c : ℕ}
    (hdy : c%1048576=1047290) (hter : c%43046721=20764441) : ¬ S c := by
  intro hs
  have hprof := sparse_profile hs
  have he : c=10+144*(c/144) := by omega
  apply empty_sibling cert (k:=c/144) (by omega) (by omega)
  rwa [← he]

/-- The first parameter of the surviving progression already gives an actual
parent whose source survives all 33 binary-prefix steps. -/
theorem first_survivor : source witnessRay 16798 = 8360469531 ∧
    (8360469531 : ℕ).size = 33 ∧ S 11570563250938 := by
  refine ⟨rfl,by decide,?_⟩
  change sparse Nat.size paperRequests (parent witnessRay 16798)=true
  exact sparse_of_request (List.mem_of_getElem? original_8200) (by decide)
    (by decide) (by decide)

/-- The occupied and empty residues coincide at all lower ternary precisions. -/
theorem shared_depth15 : (35113348 : ℕ) % 3^15 = 20764441 % 3^15 := by decide

end CollatzConjecture.TriplingPaperTernarySharpness
