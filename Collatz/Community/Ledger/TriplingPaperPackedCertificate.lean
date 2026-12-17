import Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

/-! A reversible representation of the original paper's packed payloads.
Rendering a numerical witness and comparing it to the original string permits
fast kernel checks of each Huffman input without trusted evaluation. -/
namespace CollatzConjecture.TriplingPaperOccupancyCensus
open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy

abbrev PaperChunk := ℕ × ℕ × String
structure PackedChunk where
  count : ℕ
  start : ℕ
  width : ℕ
  bits : ℕ

private structure DecodeRefs where
  read : ℕ → ℕ → ℕ → List RequestRay
  unpack : String → ℕ
  eqn : paperRequests = initialRequests ++ chunks.flatMap (fun r => read r.1 r.2.1 (unpack r.2.2))

private def decodeRefs : DecodeRefs := ⟨_,_,rfl⟩

/-- The actual row decoder, inferred by definition from the public paper table. -/
def certifiedReader := decodeRefs.read

private def alpha (i : ℕ) : Char :=
  Char.ofNat (if i<26 then 65+i else if i<52 then 97+(i-26) else if i<62 then 48+(i-52)
    else if i=62 then 45 else 95)

def packedChars : ℕ → ℕ → List Char
  | 0, _ => []
  | k+1, b => alpha (b%64) :: packedChars k (b/64)

def packedText (w b : ℕ) : String := String.ofList (packedChars w b)

def PackedChunk.render (p : PackedChunk) : PaperChunk := (p.count,p.start,packedText p.width p.bits)

/-- The published decoder's original base-64 digit function. -/
def packedDigit (c : Char) : ℕ :=
  if 'A' ≤ c && c ≤ 'Z' then c.toNat - 'A'.toNat
  else if 'a' ≤ c && c ≤ 'z' then 26 + c.toNat - 'a'.toNat
  else if '0' ≤ c && c ≤ '9' then 52 + c.toNat - '0'.toNat
  else if c = '-' then 62 else 63

def originalUnpack (s : String) : ℕ := s.toList.foldr (fun c n => packedDigit c + 64*n) 0

theorem original_table_from_reader : paperRequests = initialRequests ++ chunks.flatMap
    (fun r => certifiedReader r.1 r.2.1 (originalUnpack r.2.2)) := decodeRefs.eqn

private theorem digit_alpha (u : Fin 64) : packedDigit (alpha u.val) = u.val := by
  revert u
  decide +kernel

/-- The numeric certificate always decodes to its value if its high digits fit. -/
theorem unpack_render (w b : ℕ) (h : b < 64^w) : originalUnpack (packedText w b) = b := by
  unfold packedText originalUnpack
  rw [String.toList_ofList]
  induction w generalizing b with
  | zero => simp at h; subst b; rfl
  | succ w ih =>
    have hdiv : b / 64 < 64^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at h)
    simp only [packedChars,List.foldr_cons,ih _ hdiv]
    have hd := digit_alpha ⟨b%64,Nat.mod_lt _ (by decide)⟩
    change packedDigit (alpha (b%64)) = b%64 at hd
    rw [hd,Nat.mod_add_div]

/-- Check every prefix in one forward pass. The current denominator and
numerator are carried across shortcut steps. -/
def scanPrefixes : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, d, a => decide (d ≤ a)
  | k+1, n, d, a => decide (d ≤ a) && scanPrefixes k (shortcutStep n) (2*d)
      ((if Even n then 1 else 3)*a)

private theorem scan_sound {k n d a : ℕ} (ok : scanPrefixes k n d a=true) :
    ∀ i ≤ k, d*2^i ≤ a*shortcutSlope i n := by
  induction k generalizing n d a with
  | zero =>
    intro i hi
    have hi' : i=0 := by omega
    simpa [hi',scanPrefixes,shortcutSlope] using ok
  | succ k ih =>
    simp only [scanPrefixes,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro i hi
    cases i with
    | zero => simpa [shortcutSlope] using ok.1
    | succ i =>
      have hr := ih ok.2 i (by omega)
      rw [pow_succ,shortcutSlope]
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hr

/-- For the paper strides the gcd with 2^17 exposes the entire forced word.
The explicit divisibility guard makes the positive answer sound for any stride. -/
def fastCofinal (r : RequestRay) : Bool :=
  let h := (r.sourceStride.gcd 131072).log2
  decide (0 < r.sourceStride ∧ r.sourceStride % (2^(h+1)) ≠ 0) &&
    scanPrefixes h r.sourceBase 1 1

theorem fastCofinal_sound (r : RequestRay) (ok : fastCofinal r=true) : sourceCofinalTest r=true := by
  let h := (r.sourceStride.gcd 131072).log2
  change (decide (0<r.sourceStride ∧ r.sourceStride % (2^(h+1)) ≠ 0) && _) = true at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  have he : r.sourceStride.factorization 2 ≤ h := by
    by_contra! hx
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization ok.1.1.ne').mpr hx
    exact ok.1.2 (Nat.mod_eq_zero_of_dvd hd)
  simp only [sourceCofinalTest,prefixesPass,List.all_eq_true,List.mem_range,decide_eq_true_eq,Nat.primeFactorsList_count_eq]
  intro i hi
  simpa using scan_sound ok.2 i (by omega)

def coveredEntry (r : RequestRay) : Bool := isExcluded r || fastCofinal r

def censusScore (extra : RequestRay → Bool) (rs : List RequestRay) : ℕ × Bool :=
  (rs.countP isExcluded,rs.all (fun r => coveredEntry r && extra r))

def combineScores (a b : ℕ × Bool) : ℕ × Bool := (a.1+b.1,a.2 && b.2)

theorem censusScore_append (extra : RequestRay → Bool) (xs ys : List RequestRay) :
    censusScore extra (xs++ys) = combineScores (censusScore extra xs) (censusScore extra ys) := by
  simp [censusScore, combineScores]

/-- Replacing each string by a roundtripped checked numeral preserves all
physical rows. The reader is a parameter so this also applies to the actual
published private Huffman decoder. -/
theorem decode_rendered (rows : ℕ → ℕ → ℕ → List RequestRay) (ps : List PackedChunk)
    (ok : ∀ p ∈ ps, p.bits < 64^p.width) :
    ((ps.map PackedChunk.render).flatMap (fun r => rows r.1 r.2.1 (originalUnpack r.2.2))) =
    ps.flatMap (fun p => rows p.count p.start p.bits) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.flatMap_cons, PackedChunk.render]
    rw [unpack_render _ _ (ok p (by simp)), ih (fun q hq => ok q (by simp [hq]))]

end CollatzConjecture.TriplingPaperOccupancyCensus
