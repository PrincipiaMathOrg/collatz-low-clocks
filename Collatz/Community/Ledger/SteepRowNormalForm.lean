import Mathlib
import Collatz.Community.Ledger.TriplingResidualFirstPassage

/-!
# Steepest-row normal form (n-2d2cdff9bc, @joaobasso)

On the steepest request rows of the paper table, the Step comparison at the larger parent
`c₂ = 156515722 + 201326592 v` under its original Below is exactly the label of the source
`n = 795 + 1024 v`:

`Q P c₂ ↔ (P n ↔ P 1)`.

The lower arm of `c₂` is cheap (`T^24 c₂ = T^3 (671 + 864 v)` and `196609 (671 + 864 v) ≤ c₂`).
The upper arm meets the upper arm of the cheaper sparse parent `c₁ = 229258 + 294912 v`
(`T^26 (9c₂ − 1) = T^15 (9c₁ − 1)`), and the lower arm of `c₁` meets `n` (`T^10 c₁ = T^5 n`).
Mathematics: @joaobasso (n-2d2cdff9bc); written independently from the part's statement.
-/

namespace CollatzConjecture.SteepRowNormalForm
open TriplingOneFamilySparseRequests TriplingResidualFirstPassage

theorem stepE {n m : ℕ} (h : n = 2 * m) : shortcutStep n = m := by
  rw [shortcutStep, if_pos ⟨m, by omega⟩]; omega

theorem stepO {n m : ℕ} (h : 3 * n + 1 = 2 * m) : shortcutStep n = m := by
  have hn : ¬ Even n := by rintro ⟨r, hr⟩; omega
  rw [shortcutStep, if_neg hn]; omega

theorem iter_step {x y k : ℕ} (h : shortcutStep x = y) :
    shortcutStep^[k+1] x = shortcutStep^[k] y := by
  rw [Function.iterate_succ_apply, h]

theorem n_five (v : ℕ) : shortcutStep^[5] (795+1024*v) = 2015+2592*v := by
  refine (iter_step (k := 4) (stepO (n := 795+1024*v) (m := 1193+1536*v) (by omega))).trans ?_
  refine (iter_step (k := 3) (stepO (n := 1193+1536*v) (m := 1790+2304*v) (by omega))).trans ?_
  refine (iter_step (k := 2) (stepE (n := 1790+2304*v) (m := 895+1152*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepO (n := 895+1152*v) (m := 1343+1728*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepO (n := 1343+1728*v) (m := 2015+2592*v) (by omega))).trans ?_
  rfl

theorem c1_ten (v : ℕ) : shortcutStep^[10] (229258+294912*v) = 2015+2592*v := by
  refine (iter_step (k := 9) (stepE (n := 229258+294912*v) (m := 114629+147456*v) (by omega))).trans ?_
  refine (iter_step (k := 8) (stepO (n := 114629+147456*v) (m := 171944+221184*v) (by omega))).trans ?_
  refine (iter_step (k := 7) (stepE (n := 171944+221184*v) (m := 85972+110592*v) (by omega))).trans ?_
  refine (iter_step (k := 6) (stepE (n := 85972+110592*v) (m := 42986+55296*v) (by omega))).trans ?_
  refine (iter_step (k := 5) (stepE (n := 42986+55296*v) (m := 21493+27648*v) (by omega))).trans ?_
  refine (iter_step (k := 4) (stepO (n := 21493+27648*v) (m := 32240+41472*v) (by omega))).trans ?_
  refine (iter_step (k := 3) (stepE (n := 32240+41472*v) (m := 16120+20736*v) (by omega))).trans ?_
  refine (iter_step (k := 2) (stepE (n := 16120+20736*v) (m := 8060+10368*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepE (n := 8060+10368*v) (m := 4030+5184*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepE (n := 4030+5184*v) (m := 2015+2592*v) (by omega))).trans ?_
  rfl

theorem u1_fifteen (v : ℕ) : shortcutStep^[15] (2063321+2654208*v) = 15302+19683*v := by
  refine (iter_step (k := 14) (stepO (n := 2063321+2654208*v) (m := 3094982+3981312*v) (by omega))).trans ?_
  refine (iter_step (k := 13) (stepE (n := 3094982+3981312*v) (m := 1547491+1990656*v) (by omega))).trans ?_
  refine (iter_step (k := 12) (stepO (n := 1547491+1990656*v) (m := 2321237+2985984*v) (by omega))).trans ?_
  refine (iter_step (k := 11) (stepO (n := 2321237+2985984*v) (m := 3481856+4478976*v) (by omega))).trans ?_
  refine (iter_step (k := 10) (stepE (n := 3481856+4478976*v) (m := 1740928+2239488*v) (by omega))).trans ?_
  refine (iter_step (k := 9) (stepE (n := 1740928+2239488*v) (m := 870464+1119744*v) (by omega))).trans ?_
  refine (iter_step (k := 8) (stepE (n := 870464+1119744*v) (m := 435232+559872*v) (by omega))).trans ?_
  refine (iter_step (k := 7) (stepE (n := 435232+559872*v) (m := 217616+279936*v) (by omega))).trans ?_
  refine (iter_step (k := 6) (stepE (n := 217616+279936*v) (m := 108808+139968*v) (by omega))).trans ?_
  refine (iter_step (k := 5) (stepE (n := 108808+139968*v) (m := 54404+69984*v) (by omega))).trans ?_
  refine (iter_step (k := 4) (stepE (n := 54404+69984*v) (m := 27202+34992*v) (by omega))).trans ?_
  refine (iter_step (k := 3) (stepE (n := 27202+34992*v) (m := 13601+17496*v) (by omega))).trans ?_
  refine (iter_step (k := 2) (stepO (n := 13601+17496*v) (m := 20402+26244*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepE (n := 20402+26244*v) (m := 10201+13122*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepO (n := 10201+13122*v) (m := 15302+19683*v) (by omega))).trans ?_
  rfl

theorem u2_twentysix (v : ℕ) : shortcutStep^[26] (1408641497+1811939328*v) = 15302+19683*v := by
  refine (iter_step (k := 25) (stepO (n := 1408641497+1811939328*v) (m := 2112962246+2717908992*v) (by omega))).trans ?_
  refine (iter_step (k := 24) (stepE (n := 2112962246+2717908992*v) (m := 1056481123+1358954496*v) (by omega))).trans ?_
  refine (iter_step (k := 23) (stepO (n := 1056481123+1358954496*v) (m := 1584721685+2038431744*v) (by omega))).trans ?_
  refine (iter_step (k := 22) (stepO (n := 1584721685+2038431744*v) (m := 2377082528+3057647616*v) (by omega))).trans ?_
  refine (iter_step (k := 21) (stepE (n := 2377082528+3057647616*v) (m := 1188541264+1528823808*v) (by omega))).trans ?_
  refine (iter_step (k := 20) (stepE (n := 1188541264+1528823808*v) (m := 594270632+764411904*v) (by omega))).trans ?_
  refine (iter_step (k := 19) (stepE (n := 594270632+764411904*v) (m := 297135316+382205952*v) (by omega))).trans ?_
  refine (iter_step (k := 18) (stepE (n := 297135316+382205952*v) (m := 148567658+191102976*v) (by omega))).trans ?_
  refine (iter_step (k := 17) (stepE (n := 148567658+191102976*v) (m := 74283829+95551488*v) (by omega))).trans ?_
  refine (iter_step (k := 16) (stepO (n := 74283829+95551488*v) (m := 111425744+143327232*v) (by omega))).trans ?_
  refine (iter_step (k := 15) (stepE (n := 111425744+143327232*v) (m := 55712872+71663616*v) (by omega))).trans ?_
  refine (iter_step (k := 14) (stepE (n := 55712872+71663616*v) (m := 27856436+35831808*v) (by omega))).trans ?_
  refine (iter_step (k := 13) (stepE (n := 27856436+35831808*v) (m := 13928218+17915904*v) (by omega))).trans ?_
  refine (iter_step (k := 12) (stepE (n := 13928218+17915904*v) (m := 6964109+8957952*v) (by omega))).trans ?_
  refine (iter_step (k := 11) (stepO (n := 6964109+8957952*v) (m := 10446164+13436928*v) (by omega))).trans ?_
  refine (iter_step (k := 10) (stepE (n := 10446164+13436928*v) (m := 5223082+6718464*v) (by omega))).trans ?_
  refine (iter_step (k := 9) (stepE (n := 5223082+6718464*v) (m := 2611541+3359232*v) (by omega))).trans ?_
  refine (iter_step (k := 8) (stepO (n := 2611541+3359232*v) (m := 3917312+5038848*v) (by omega))).trans ?_
  refine (iter_step (k := 7) (stepE (n := 3917312+5038848*v) (m := 1958656+2519424*v) (by omega))).trans ?_
  refine (iter_step (k := 6) (stepE (n := 1958656+2519424*v) (m := 979328+1259712*v) (by omega))).trans ?_
  refine (iter_step (k := 5) (stepE (n := 979328+1259712*v) (m := 489664+629856*v) (by omega))).trans ?_
  refine (iter_step (k := 4) (stepE (n := 489664+629856*v) (m := 244832+314928*v) (by omega))).trans ?_
  refine (iter_step (k := 3) (stepE (n := 244832+314928*v) (m := 122416+157464*v) (by omega))).trans ?_
  refine (iter_step (k := 2) (stepE (n := 122416+157464*v) (m := 61208+78732*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepE (n := 61208+78732*v) (m := 30604+39366*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepE (n := 30604+39366*v) (m := 15302+19683*v) (by omega))).trans ?_
  rfl

theorem c2_twentyfour (v : ℕ) : shortcutStep^[24] (156515722+201326592*v) = 2267+2916*v := by
  refine (iter_step (k := 23) (stepE (n := 156515722+201326592*v) (m := 78257861+100663296*v) (by omega))).trans ?_
  refine (iter_step (k := 22) (stepO (n := 78257861+100663296*v) (m := 117386792+150994944*v) (by omega))).trans ?_
  refine (iter_step (k := 21) (stepE (n := 117386792+150994944*v) (m := 58693396+75497472*v) (by omega))).trans ?_
  refine (iter_step (k := 20) (stepE (n := 58693396+75497472*v) (m := 29346698+37748736*v) (by omega))).trans ?_
  refine (iter_step (k := 19) (stepE (n := 29346698+37748736*v) (m := 14673349+18874368*v) (by omega))).trans ?_
  refine (iter_step (k := 18) (stepO (n := 14673349+18874368*v) (m := 22010024+28311552*v) (by omega))).trans ?_
  refine (iter_step (k := 17) (stepE (n := 22010024+28311552*v) (m := 11005012+14155776*v) (by omega))).trans ?_
  refine (iter_step (k := 16) (stepE (n := 11005012+14155776*v) (m := 5502506+7077888*v) (by omega))).trans ?_
  refine (iter_step (k := 15) (stepE (n := 5502506+7077888*v) (m := 2751253+3538944*v) (by omega))).trans ?_
  refine (iter_step (k := 14) (stepO (n := 2751253+3538944*v) (m := 4126880+5308416*v) (by omega))).trans ?_
  refine (iter_step (k := 13) (stepE (n := 4126880+5308416*v) (m := 2063440+2654208*v) (by omega))).trans ?_
  refine (iter_step (k := 12) (stepE (n := 2063440+2654208*v) (m := 1031720+1327104*v) (by omega))).trans ?_
  refine (iter_step (k := 11) (stepE (n := 1031720+1327104*v) (m := 515860+663552*v) (by omega))).trans ?_
  refine (iter_step (k := 10) (stepE (n := 515860+663552*v) (m := 257930+331776*v) (by omega))).trans ?_
  refine (iter_step (k := 9) (stepE (n := 257930+331776*v) (m := 128965+165888*v) (by omega))).trans ?_
  refine (iter_step (k := 8) (stepO (n := 128965+165888*v) (m := 193448+248832*v) (by omega))).trans ?_
  refine (iter_step (k := 7) (stepE (n := 193448+248832*v) (m := 96724+124416*v) (by omega))).trans ?_
  refine (iter_step (k := 6) (stepE (n := 96724+124416*v) (m := 48362+62208*v) (by omega))).trans ?_
  refine (iter_step (k := 5) (stepE (n := 48362+62208*v) (m := 24181+31104*v) (by omega))).trans ?_
  refine (iter_step (k := 4) (stepO (n := 24181+31104*v) (m := 36272+46656*v) (by omega))).trans ?_
  refine (iter_step (k := 3) (stepE (n := 36272+46656*v) (m := 18136+23328*v) (by omega))).trans ?_
  refine (iter_step (k := 2) (stepE (n := 18136+23328*v) (m := 9068+11664*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepE (n := 9068+11664*v) (m := 4534+5832*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepE (n := 4534+5832*v) (m := 2267+2916*v) (by omega))).trans ?_
  rfl

theorem y_three (v : ℕ) : shortcutStep^[3] (671+864*v) = 2267+2916*v := by
  refine (iter_step (k := 2) (stepO (n := 671+864*v) (m := 1007+1296*v) (by omega))).trans ?_
  refine (iter_step (k := 1) (stepO (n := 1007+1296*v) (m := 1511+1944*v) (by omega))).trans ?_
  refine (iter_step (k := 0) (stepO (n := 1511+1944*v) (m := 2267+2916*v) (by omega))).trans ?_
  rfl

/-- **Steep-row normal form.** -/
theorem steep_exact {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (hK : K ≤ 196609)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (v : ℕ)
    (hit1 : sparse fuel rays (229258+294912*v) = true)
    (hit2 : sparse fuel rays (156515722+201326592*v) = true)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P (156515722+201326592*v)) :
    Q P (156515722+201326592*v) ↔ (P (795+1024*v) ↔ P 1) := by
  have q1 : P (229258+294912*v) ↔ P (9*(229258+294912*v)-1) :=
    below _ (by omega) (by omega) (by rw [rank_at_sparse hit1, rank_at_sparse hit2]; omega)
  have e1 : 9*(229258+294912*v)-1 = 2063321+2654208*v := by omega
  have e2 : 9*(156515722+201326592*v)-1 = 1408641497+1811939328*v := by omega
  rw [e1] at q1
  have up : P (1408641497+1811939328*v) ↔ P (2063321+2654208*v) := by
    have a := label hp 26 (1408641497+1811939328*v)
    have b := label hp 15 (2063321+2654208*v)
    rw [u2_twentysix] at a
    rw [u1_fifteen] at b
    exact a.trans b.symm
  have mid : P (229258+294912*v) ↔ P (795+1024*v) := by
    have a := label hp 10 (229258+294912*v)
    have b := label hp 5 (795+1024*v)
    rw [c1_ten] at a
    rw [n_five] at b
    exact a.trans b.symm
  have hi : P (9*(156515722+201326592*v)-1) ↔ P (795+1024*v) := by
    rw [e2]; exact up.trans (q1.symm.trans mid)
  have cheapY : P (671+864*v) ↔ P 1 := by
    apply interval raw bounds hp below (by omega)
    rw [rank_at_sparse hit2]
    calc K*(671+864*v) ≤ 196609*(671+864*v) := Nat.mul_le_mul_right _ hK
      _ ≤ 156515722+201326592*v := by omega
  have lo : P (156515722+201326592*v) ↔ P 1 := by
    have a := label hp 24 (156515722+201326592*v)
    have b := label hp 3 (671+864*v)
    rw [c2_twentyfour] at a
    rw [y_three] at b
    exact a.trans (b.symm.trans cheapY)
  show (P (156515722+201326592*v) ↔ P (9*(156515722+201326592*v)-1)) ↔ _
  rw [lo, hi]
  exact Iff.comm

/-- The normal form on the paper's two steepest request records of source ray
`1661904667 + 2^16·3^9·t`, for any table containing them. -/
theorem steep_of_requests {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (hK : K ≤ 196609)
    {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (mem1 : (⟨1661904667, 1289945088, 478628544394, 371504185344⟩ : RequestRay) ∈ rays)
    (mem2 : (⟨1661904667, 1289945088, 326743752981898, 253613523861504⟩ : RequestRay) ∈ rays)
    (live : drops (1661904667+1289945088*t) (fuel (1661904667+1289945088*t))
      (1661904667+1289945088*t) = false)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P
      (326743752981898+253613523861504*t)) :
    Q P (326743752981898+253613523861504*t) ↔ (P (1661904667+1289945088*t) ↔ P 1) := by
  have hn : 1661904667+1289945088*t = 795+1024*(1622953+1259712*t) := by ring
  have hc1 : 478628544394+371504185344*t = 229258+294912*(1622953+1259712*t) := by ring
  have hc2 : 326743752981898+253613523861504*t =
      156515722+201326592*(1622953+1259712*t) := by ring
  have hit1 : sparse fuel rays (478628544394+371504185344*t) = true :=
    sparse_of_request mem1 (bounds _ mem1).1 ((bounds _ mem1).2 t).2.1 live
  have hit2 : sparse fuel rays (326743752981898+253613523861504*t) = true :=
    sparse_of_request mem2 (bounds _ mem2).1 ((bounds _ mem2).2 t).2.1 live
  rw [hc1] at hit1
  rw [hc2] at hit2 below ⊢
  rw [hn]
  exact steep_exact raw bounds hK hp _ hit1 hit2 below

end CollatzConjecture.SteepRowNormalForm
