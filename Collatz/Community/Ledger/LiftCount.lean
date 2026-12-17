import Collatz.Community.Ledger.JoinMiddle

namespace CollatzConjecture.LiftResidues

/-- Every class under multiplication by a power of two occurs once per
complete block of length `3^r`. The range includes the zero lift. -/
theorem count (M r t : ℕ) (C : ℤ) (hr : r ≤ M) :
    ((Finset.range (3^M)).filter fun (w : ℕ) => (2:ℤ)^t * (w:ℤ) ≡ C [ZMOD (3:ℤ)^r]).card =
      3^(M-r) := by
  have hp : 0 < (3:ℕ)^r := by positivity
  let u : (ZMod (3^r))ˣ :=
    ZMod.unitOfCoprime (2^t) (Nat.Coprime.pow t r (by decide : Nat.Coprime 2 3))
  let z : ZMod (3^r) := ↑u⁻¹ * (C : ZMod (3^r))
  have hu : (u : ZMod (3^r)) = 2^t := by
    simp [u]
  have hc : (↑((3:ℕ)^r) : ℤ) = (3:ℤ)^r := by push_cast; rfl
  have test (w : ℕ) : (2:ℤ)^t * (w:ℤ) ≡ C [ZMOD (3:ℤ)^r] ↔ w ≡ z.val [MOD 3^r] := by
    rw [← hc, ← ZMod.intCast_eq_intCast_iff, ← ZMod.natCast_eq_natCast_iff,
        ZMod.natCast_zmod_val]
    push_cast
    rw [← hu]
    exact (Units.eq_inv_mul_iff_mul_eq u).symm
  rw [Finset.filter_congr (fun w _ => test w), ← Nat.count_eq_card_filter_range,
      Nat.count_modEq_card _ hp, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 hr),
      Nat.pow_div hr (by decide : 0 < 3)]
  simp

end CollatzConjecture.LiftResidues

namespace CollatzConjecture.LiftBinary

open ExactJoin JoinCount

/-- Words of the prescribed shape meeting the binary endpoint congruence. -/
def good (n p k ζ : ℕ) : Finset (List Bool) :=
  (JoinCount.words n p).filter
    (fun U => ExactJoin.offset U ≡ -(3:ℤ)^p * (ζ:ℤ) [ZMOD (2:ℤ)^k])

variable {n p k ζ : ℕ} {u v : List Bool}

theorem mem_good : u ∈ good n p k ζ ↔
    u.length = n ∧ u.count true = p ∧
    offset u ≡ -(3:ℤ)^p * (ζ:ℤ) [ZMOD (2:ℤ)^k] := by
  rw [good, Finset.mem_filter, mem_words, and_assoc]

/-- With a representative, the congruence can be truncated to n bits,
since those bits already determine the whole word. -/
theorem fiber_eq (hv : v ∈ good n p k ζ) :
    good n p k ζ = (words n p).filter
      (fun u => offset u % (2:ℤ)^(min k n) = offset v % (2:ℤ)^(min k n)) := by
  obtain ⟨lv,cv,rv⟩ := mem_good.mp hv
  unfold good
  apply Finset.filter_congr
  intro u hu
  obtain ⟨lu,cu⟩ := mem_words.mp hu
  change _ ↔ offset u ≡ offset v [ZMOD (2:ℤ)^(min k n)]
  constructor
  · intro ru
    exact Int.ModEq.of_dvd (pow_dvd_pow 2 (min_le_left k n)) (ru.trans rv.symm)
  · intro same
    rcases le_total k n with hk | hk
    · rw [min_eq_left hk] at same
      exact same.trans rv
    · rw [min_eq_right hk] at same
      rw [(full_iff lu lv (cu.trans cv.symm)).mp same]
      exact rv

/-- The last min(k,n) bits are uniquely determined. -/
theorem suffix_unique (hu : u ∈ good n p k ζ) (hv : v ∈ good n p k ζ) :
    u.drop (n-k) = v.drop (n-k) := by
  obtain ⟨lu,cu,ru⟩ := mem_good.mp hu
  obtain ⟨lv,cv,rv⟩ := mem_good.mp hv
  have bits : offset u ≡ offset v [ZMOD (2:ℤ)^(min k n)] :=
    Int.ModEq.of_dvd (pow_dvd_pow 2 (min_le_left k n)) (ru.trans rv.symm)
  have eq := (JoinCount.suffix_iff (cu.trans cv.symm)
    ((min_le_right k n).trans lu.ge) ((min_le_right k n).trans lv.ge)).mp bits
  rwa [lu,lv,show n - min k n = n-k by omega] at eq

/-- The unprescribed letters have a single prescribed odd count. -/
theorem card_of_mem (hv : v ∈ good n p k ζ) :
    (good n p k ζ).card = (n-k).choose (p-(v.drop (n-k)).count true) := by
  obtain ⟨lv,cv,_⟩ := mem_good.mp hv
  have total : (v.take (n-k)).count true + (v.drop (n-k)).count true = p := by
    rw [← List.count_append, List.take_append_drop, cv]
  rw [fiber_eq hv, JoinCount.card_fiber lv cv (min_le_right k n),
      show n - min k n = n-k by omega,
      show (v.take (n-k)).count true = p - (v.drop (n-k)).count true by omega]

theorem card_zero (h : ¬(good n p k ζ).Nonempty) : (good n p k ζ).card = 0 :=
  Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)

end CollatzConjecture.LiftBinary

/-!
# Distinct legal middles on a common lift

A fixed terminal word forces a common ternary residue at its two
starting points. Combined with a binary residue, this determines the
middle whenever the joint modulus reaches the binary width of the shape.
-/

namespace CollatzConjecture.LiftUnique
open ExactJoin

variable {U V B : List Bool} {p b l k x z z' y y' m : ℕ}

/-- The same terminal word is legal only on a single ternary class. -/
theorem terminal (cb : B.count true = l)
    (tail : Run z B y) (tail' : Run z' B y') :
    z ≡ z' [MOD 3^l] := by
  have e := zero_iff_run.mpr tail
  have f := zero_iff_run.mpr tail'
  rw [defect, cb] at e f
  have cop : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  apply Int.natCast_modEq_iff.mp
  push_cast
  apply Int.modEq_iff_dvd.mpr
  apply (cop.pow (n := B.length)).dvd_of_dvd_mul_left
  exact ⟨(y':ℤ) - y, by linarith only [e,f]⟩

/-- Endpoints of legal middles of the same shape differ by less than 2^b. -/
theorem endpoint_lt (lu : U.length = p+b) (lv : V.length = p+b)
    (cu : U.count true = p) (cv : V.count true = p)
    (first : Run x U z) (second : Run x V z') :
    z < z' + 2^b := by
  have e := zero_iff_run.mpr first
  have f := zero_iff_run.mpr second
  rw [defect, lu, cu] at e
  rw [defect, lv, cv] at f
  have dv : V.count false = b := by
    have := List.count_true_add_count_false V
    omega
  have lo := (JoinMiddle.bounds U).1
  have hi := (JoinMiddle.bounds V).2
  rw [cu] at lo
  rw [cv, dv] at hi
  have nonneg : 0 ≤ offset U := le_trans
    (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2)
      (by norm_num : (2:ℤ) ≤ 3) p)) lo
  have small : (z:ℤ) < z' + (2:ℤ)^b := by
    apply (mul_lt_mul_iff_right₀ (show 0 < (3:ℤ)^p by positivity)).mp
    linarith only [e, f, nonneg, hi, show 0 < (2:ℤ)^b*2^p by positivity]
  exact_mod_cast small

/-- Any common endpoint residue suffices once its modulus reaches 2^b. -/
theorem of_mod (lu : U.length = p+b) (lv : V.length = p+b)
    (cu : U.count true = p) (cv : V.count true = p)
    (first : Run x U z) (second : Run x V z')
    (same : z ≡ z' [MOD m]) (large : 2^b ≤ m) : U = V := by
  have eq : z = z' := by
    rcases lt_trichotomy z z' with h | h | h
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp same)
      have bound := endpoint_lt lv lu cv cu second first
      omega
    · exact h
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp same.symm)
      have bound := endpoint_lt lu lv cu cv first second
      omega
  have a := first.1
  have d := second.1
  rw [lu, eq] at a
  rw [lv] at d
  exact a.symm.trans d

/-- With b positive, the initial ternary information alone saves one bit. -/
theorem of_bits (lu : U.length = p+b) (lv : V.length = p+b)
    (cu : U.count true = p) (cv : V.count true = p)
    (first : Run x U z) (second : Run x V z')
    (bits : z ≡ z' [MOD 2^k]) (enough : b ≤ k+1) : U = V := by
  cases b with
  | zero =>
    exact of_mod lu lv cu cv first second bits
      (Nat.pow_le_pow_right (by decide) (Nat.zero_le k))
  | succ d =>
    exact JoinMixed.legal (p := p) (b := d) (by omega) (by omega) cu cv first second
      (bits.of_dvd (pow_dvd_pow 2 (by omega : d ≤ k)))

/-- Distinctness for a fixed lift with a checked terminal word. -/
theorem unique (lu : U.length = p+b) (lv : V.length = p+b)
    (cu : U.count true = p) (cv : V.count true = p) (cb : B.count true = l)
    (first : Run x U z) (second : Run x V z')
    (tail : Run z B y) (tail' : Run z' B y') (bits : z ≡ z' [MOD 2^k])
    (precision : 2^b ≤ 2^k * 3^l ∨ b ≤ k+1) : U = V := by
  rcases precision with joint | binary
  · have cop : Nat.Coprime (2^k) (3^l) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    exact of_mod lu lv cu cv first second
      ((Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨bits, terminal cb tail tail'⟩) joint
  · exact of_bits lu lv cu cv first second bits binary

end CollatzConjecture.LiftUnique

namespace CollatzConjecture.LiftLegal
open ExactJoin

variable {A B U W : List Bool} {X M w k ζ : ℕ}

/-- The initial word prescribes the buyer cylinder after reduction to 16 trits. -/
def Compatible (A : List Bool) : Prop :=
  16 ≤ A.count true ∧
    (3:ℤ)^16 ∣ 2^A.length * 1039 - offset A

def residue (W : List Bool) : ℤ := 2^W.length + offset W

def trits (X : ℕ) (W : List Bool) : Prop :=
  (2:ℤ)^W.length * X ≡ residue W [ZMOD (3:ℤ)^(W.count true)]

theorem trits_iff : trits X W ↔
    (3:ℤ)^(W.count true) ∣ 2^W.length * ((X:ℤ)-1) - offset W := by
  rw [trits, Int.modEq_iff_dvd, residue]
  rw [show (2:ℤ)^W.length + offset W - 2^W.length * X =
    -(2^W.length * ((X:ℤ)-1) - offset W) by ring, dvd_neg]

theorem initial (h : trits X (A++B)) : trits X A := by
  rw [trits_iff] at h ⊢
  rw [List.count_append,pow_add,List.length_append,pow_add,offset_append] at h
  have d : (3:ℤ)^(A.count true) ∣
      2^B.length * (2^A.length * ((X:ℤ)-1) - offset A) := by
    rw [show (2:ℤ)^B.length * (2^A.length * ((X:ℤ)-1) - offset A) =
       (2^A.length*2^B.length*((X:ℤ)-1) -
         (2^B.length*offset A+3^(A.count true)*offset B))+3^(A.count true)*offset B by ring]
    exact dvd_add ((dvd_mul_right _ _).trans h) (dvd_mul_right _ _)
  have co : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  exact co.pow.dvd_of_dvd_mul_left d

theorem cylinder (ok : Compatible A) (h : trits X A) : X ≡ 1040 [MOD 3^16] := by
  have d := (pow_dvd_pow (3:ℤ) ok.1).trans (trits_iff.mp h)
  have e : (3:ℤ)^16 ∣ 2^A.length * (1040-X:ℤ) := by
    rw [show (2:ℤ)^A.length * (1040-X:ℤ) =
      (2^A.length*1039-offset A) - (2^A.length*((X:ℤ)-1)-offset A) by ring]
    exact dvd_sub ok.2 d
  have co : IsCoprime (3:ℤ) 2 := ⟨1,-1,by norm_num⟩
  apply Int.natCast_modEq_iff.mp
  push_cast
  exact Int.modEq_iff_dvd.mpr (co.pow.dvd_of_dvd_mul_left e)

theorem large_run (big : 3^(W.count true) < X) :
    trits X W ↔ ∃ y, Run (X-1) W y := by
  have xpositive : 0 < X := lt_trans (by positivity) big
  have cast : ((X-1:ℕ):ℤ) = (X:ℤ) - 1 := by omega
  rw [trits_iff]
  constructor
  · rintro ⟨z,hz⟩
    have l : (3:ℤ)^(W.count true) ≤ (X:ℤ)-1 := by
      have : (3:ℤ)^(W.count true) < (X:ℤ) := by exact_mod_cast big
      omega
    have bound := (JoinMiddle.bounds W).2
    have o : offset W ≤ 2^W.length * ((X:ℤ)-1) := by
      refine bound.trans (mul_le_mul ?_ ?_ ?_ ?_)
      · exact pow_le_pow_right₀ (by decide) List.count_le_length
      · exact (sub_le_self _ (by positivity)).trans l
      · exact sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      · positivity
    have nn : 0 ≤ z := nonneg_of_mul_nonneg_right (hz ▸ sub_nonneg.mpr o) (by positivity : (0:ℤ) < 3^(W.count true))
    refine ⟨z.toNat,zero_iff_run.mp ?_⟩
    rw [defect,cast,Int.toNat_of_nonneg nn,hz,sub_self]
  · rintro ⟨y,h⟩
    have e := zero_iff_run.mpr h
    rw [defect,cast] at e
    exact ⟨y,sub_eq_zero.mp e⟩

theorem split_run {m y : ℕ} (a : Run m (A++B) y) (big : 3^(A.count true) < m+1) :
    ∃ x, Run m A x ∧ Run x B y := by
  obtain ⟨x,initialRun⟩ := (large_run big).mp (initial (B:=B) (by
    rw [trits_iff]
    have e := zero_iff_run.mpr a
    rw [defect] at e
    refine ⟨y,?_⟩
    push_cast
    rw [add_sub_cancel_right]
    exact sub_eq_zero.mp e))
  rw [Nat.add_sub_cancel] at initialRun
  refine ⟨x,initialRun,zero_iff_run.mp ?_⟩
  have h := zero_iff_run.mpr a
  rw [defect_append m x y,zero_iff_run.mpr initialRun,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem combine {m x y : ℕ} (a : Run m A x) (b : Run x B y) : Run m (A++B) y := by
  rw [← zero_iff_run,defect_append m x y,zero_iff_run.mpr a,zero_iff_run.mpr b]
  ring

theorem bits {x z : ℕ} (a : Run x U z) (hk : k ≤ U.length) :
    z ≡ ζ [MOD 2^k] ↔ offset U ≡ -(3:ℤ)^(U.count true) * (ζ:ℤ) [ZMOD (2:ℤ)^k] := by
  have e := zero_iff_run.mpr a
  rw [defect] at e
  have d := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) hk) (x:ℤ)
  have f : -(3:ℤ)^(U.count true) * (ζ:ℤ) - offset U =
      3^(U.count true) * ((z:ℤ)-ζ) - 2^U.length*x := by linarith only [e]
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd,f]
  push_cast
  have co : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  constructor
  · intro h
    apply dvd_sub _ d
    apply dvd_mul_of_dvd_right
    simpa only [neg_sub] using dvd_neg.mpr h
  · intro h
    have j := dvd_add h d
    rw [sub_add_cancel] at j
    have l := co.pow.dvd_of_dvd_mul_left j
    simpa only [neg_sub] using dvd_neg.mpr l

def height (M w : ℕ) : ℕ := 2^(4*M+82)*w

theorem height_bound (pos : 0 < w) (hr : W.count true ≤ M) :
    3^(W.count true) < height M w := by
  calc
    3^(W.count true) ≤ (3:ℕ)^M := Nat.pow_le_pow_right (by decide) hr
    _ ≤ (2^2)^M := Nat.pow_le_pow_left (by decide) M
    _ < 2^(4*M+82) := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ height M w := Nat.le_mul_of_pos_right _ pos

/-- Actual pairs, with the two fixed words and the intermediate endpoint constraint. -/
def realizes (M k ζ : ℕ) (A U B : List Bool) (w : ℕ) : Prop :=
  0 < w ∧ w < 3^M ∧ height M w ≡ 1040 [MOD 3^16] ∧
    ∃ x z y, Run (height M w - 1) A x ∧ Run x U z ∧ Run z B y ∧ z ≡ ζ [MOD 2^k]

theorem realize_iff (compat : Compatible A) (hr : (A++U++B).count true ≤ M)
    (hk : k ≤ U.length) :
    realizes M k ζ A U B w ↔ w < 3^M ∧ trits (height M w) (A++U++B) ∧
       offset U ≡ -(3:ℤ)^(U.count true) * (ζ:ℤ) [ZMOD (2:ℤ)^k] := by
  constructor
  · rintro ⟨pos,top,_,x,z,y,a,u,b,res⟩
    exact ⟨top,(large_run (height_bound pos hr)).mpr ⟨y,combine (combine a u) b⟩,
      (bits u hk).mp res⟩
  · rintro ⟨top,t,h⟩
    have cyl := cylinder compat (initial (initial t))
    have pos : 0 < w := by
      by_contra! bad
      have zero : w = 0 := by omega
      rw [zero,height,mul_zero] at cyl
      exact (by decide : ¬(0 ≡ 1040 [MOD 3^16])) cyl
    obtain ⟨y,a⟩ := (large_run (height_bound pos hr)).mp t
    have big := height_bound pos hr
    have size : height M w - 1 + 1 = height M w :=
      Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) big)
    rw [List.count_append,List.count_append] at hr
    obtain ⟨z,au,b⟩ := split_run a (by
      rw [size]
      apply height_bound pos
      rw [List.count_append]
      omega)
    obtain ⟨x,ini,u⟩ := split_run au (by rw [size]; exact height_bound pos (by omega))
    exact ⟨pos,top,cyl,x,z,y,ini,u,b,(bits u hk).mpr h⟩

end CollatzConjecture.LiftLegal

/-!
# How many lifts actually realize a checked word with fixed ends?

At height zero each full inverse word specifies one ternary class of the
lift. A compatible initial word makes every such lift positive and puts
it in the required buyer cylinder. We count pairs first and establish
injectivity of projection under either of two separate precision bounds.
The statements concern legality and require no optimality assumption.
-/
namespace CollatzConjecture.LiftCount

open ExactJoin LiftBinary LiftLegal Finset

variable {A U V B W : List Bool} {M n p b k ζ r w : ℕ}

def lifts (M : ℕ) (W : List Bool) : Finset ℕ :=
  (range (3^M)).filter fun (w : ℕ) =>
    (2:ℤ)^(W.length+(4*M+82)) * (w:ℤ) ≡ residue W [ZMOD (3:ℤ)^(W.count true)]

theorem mem_lifts : w ∈ lifts M W ↔ w < 3^M ∧ trits (height M w) W := by
  rw [lifts, mem_filter, mem_range, trits, height, pow_add,mul_assoc]
  push_cast
  rfl

abbrev Pair := Σ _ : List Bool, ℕ

def pairs (M n p k ζ : ℕ) (A B : List Bool) : Finset Pair :=
  (good n p k ζ).sigma (fun U => lifts M (A++U++B))

theorem mem_pairs (ok : Compatible A) (hr : A.count true+p+B.count true ≤ M)
    (hk : k ≤ n) :
    (⟨U,w⟩ : Pair) ∈ pairs M n p k ζ A B ↔
      U.length = n ∧ U.count true = p ∧ realizes M k ζ A U B w := by
  simp only [pairs,mem_sigma,mem_good,mem_lifts]
  constructor
  · rintro ⟨⟨len,cnt,eq⟩,top,t⟩
    have size : (A++U++B).count true ≤ M := by
      rw [List.count_append,List.count_append,cnt]
      exact hr
    exact ⟨len,cnt,(realize_iff ok size (hk.trans len.ge)).mpr ⟨top,t,by rwa [cnt]⟩⟩
  · rintro ⟨len,cnt,q⟩
    have size : (A++U++B).count true ≤ M := by
      rw [List.count_append,List.count_append,cnt]
      exact hr
    obtain ⟨top,t,eq⟩ := (realize_iff ok size (hk.trans len.ge)).mp q
    exact ⟨⟨len,cnt,by rwa [cnt] at eq⟩,top,t⟩

theorem card_pairs (hr : A.count true+p+B.count true ≤ M) :
    (pairs M n p k ζ A B).card =
      3^(M-(A.count true+p+B.count true)) * (good n p k ζ).card := by
  rw [pairs,card_sigma]
  calc
    _ = ∑ _U ∈ good n p k ζ, 3^(M-(A.count true+p+B.count true)) := by
      apply sum_congr rfl
      intro U hu
      have cnt := (mem_good.mp hu).2.1
      unfold lifts
      rw [List.count_append,List.count_append,cnt]
      exact LiftResidues.count _ _ _ _ hr
    _ = _ := by simp [Nat.mul_comm]

/-- An admissible suffix gives the exact number of pairs, independent
of which representative supplies that suffix. -/
theorem admissible (hr : A.count true+p+B.count true ≤ M)
    (v : V ∈ good n p k ζ) :
    (pairs M n p k ζ A B).card =
      3^(M-(A.count true+p+B.count true)) * (n-k).choose (p-(V.drop (n-k)).count true) := by
  rw [card_pairs hr,card_of_mem v]

theorem inadmissible (v : ¬ (good n p k ζ).Nonempty) :
    (pairs M n p k ζ A B).card = 0 := by
  simp [pairs,not_nonempty_iff_eq_empty.mp v]

theorem unique_word (ok : Compatible A) (hr : A.count true+p+B.count true ≤ M)
    (hk : k ≤ p+b) (precision : 2^b ≤ 2^k * 3^(B.count true) ∨ b ≤ k+1)
    (first : (⟨U,w⟩ : Pair) ∈ pairs M (p+b) p k ζ A B)
    (second : (⟨V,w⟩ : Pair) ∈ pairs M (p+b) p k ζ A B) : U = V := by
  obtain ⟨lu,cu,_,_,_,x,z,y,a,u,t,e⟩ := (mem_pairs ok hr hk).mp first
  obtain ⟨lv,cv,_,_,_,x',z',y',a',v,t',e'⟩ := (mem_pairs ok hr hk).mp second
  have eq : x = x' := by
    have f := zero_iff_run.mpr a
    have g := zero_iff_run.mpr a'
    unfold defect at f g
    have j : (3:ℤ)^(A.count true)*x = (3:ℤ)^(A.count true)*x' := by linarith only [f,g]
    exact_mod_cast mul_left_cancel₀ (by positivity : (3:ℤ)^(A.count true) ≠ 0) j
  subst x'
  exact LiftUnique.unique lu lv cu cv rfl u v t t' (e.trans e'.symm) precision

/-- Counting distinct lifts under either sufficient condition. -/
theorem distinct (ok : Compatible A) (hr : A.count true+p+B.count true ≤ M)
    (hk : k ≤ p+b) (precision : 2^b ≤ 2^k * 3^(B.count true) ∨ b ≤ k+1) :
    ((pairs M (p+b) p k ζ A B).image (fun e => e.2)).card =
      (pairs M (p+b) p k ζ A B).card := by
  apply card_image_of_injOn
  rintro ⟨U,w⟩ h ⟨V,w'⟩ h' eq
  change w = w' at eq
  subst w'
  have j := unique_word ok hr hk precision h h'
  subst V
  rfl

end CollatzConjecture.LiftCount
