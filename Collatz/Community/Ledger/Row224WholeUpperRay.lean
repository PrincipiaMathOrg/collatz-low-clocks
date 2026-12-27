import Collatz.Community.Ledger.Row224ResidualRay19

/-! Eight affine orbit comparisons discharge the exceptional upper ray at the original rank. -/

namespace CollatzConjecture.Row224WholeUpperRay

open Function TriplingNineStackedThree ThreeRow314Height41 Row224ResidualRay19

/-- An intercept and slope for a family of labels indexed by a natural number. -/
abbrev Ray := ℕ × ℕ
def label (x : Ray) (t : ℕ) := x.1+x.2*t

private def Forward (n : ℕ) (x y : Ray) : Prop :=
  x.2 = 2^n * (x.2 / 2^n) ∧ y.1 = (arm x.1 n 0).1 ∧
    y.2 = 3^(arm x.1 n 0).2 * (x.2 / 2^n)

private theorem forward_sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n : ℕ} {x y : Ray} (h : Forward n x y) (t : ℕ) : P (label x t) ↔ P (label y t) := by
  obtain ⟨hs,hb,ht⟩ := h
  have slope := congrArg (fun a => a*t) hs
  simpa only [label, hb, ht, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc] using
    (show P (x.1+x.2*t) ↔ P ((arm x.1 n 0).1+3^(arm x.1 n 0).2*((x.2/2^n)*t)) by
      conv_lhs => rw [show x.2*t=2^n*((x.2/2^n)*t) by simpa only [Nat.mul_assoc] using slope]
      simpa using arm_iff hp x.1 n 0 ((x.2/2^n)*t))

private def Donor (b x y : Ray) : Prop :=
  0<x.1 ∧ x.1<b.1 ∧ x.2≤b.2 ∧ y.1=9*x.1-1 ∧ y.2=9*x.2 ∧
    ((x.1%288=244 ∧ x.2%288=0) ∨ (x.1%144=91 ∧ x.2%144=0) ∨
      (x.1%288=82 ∧ x.2%288=0))

private theorem donor_sound {P : ℕ → Prop} {b x y : Ray} (h : Donor b x y)
    (t : ℕ) (bt : Bottom (label b t)) (below : TriplingAgreementBelowWith rank P (label b t)) :
    P (label x t) ↔ P (label y t) := by
  obtain ⟨pos,base,slope,hy,hs,row⟩ := h
  have live : Bottom (label x t) := by
    unfold Bottom label
    rcases row with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩
    · exact Or.inl (by simp [Nat.add_mod, Nat.mul_mod, r, s])
    · exact Or.inr (.inl (by simp [Nat.add_mod, Nat.mul_mod, r, s]))
    · exact Or.inr (.inr (by simp [Nat.add_mod, Nat.mul_mod, r, s]))
  have price : rank (label x t)<rank (label b t) := by
    rw [ThreeOriginalPrices.rank_bottom _ live, ThreeOriginalPrices.rank_bottom _ bt]
    exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
  have ad : label x t%9=1 := by rcases live with h | h | h <;> omega
  have hy' : label y t=9*label x t-1 := by
    simp only [label, hy, hs, Nat.mul_add, ←Nat.mul_assoc]
    omega
  rw [hy']
  exact below _ (by unfold label; omega) ad price

/-- An ordinary forward or reversed orbit segment, or a cheaper comparison
used in either direction. -/
inductive Step
  | f (n : ℕ) | r (n : ℕ) | buy | sell

private def Edge (b x y : Ray) : Step → Prop
  | .f n => Forward n x y
  | .r n => Forward n y x
  | .buy => Donor b x y
  | .sell => Donor b y x

private instance (b x y : Ray) (s : Step) : Decidable (Edge b x y s) := by
  cases s <;> simp only [Edge, Forward, Donor] <;> infer_instance

/-- Check every edge price against the original affine caller, then check the
strict endpoint price coefficientwise, for all indices simultaneously. -/
def verifies (b x : Ray) : List (Step × Ray) → Bool
  | [] => decide (0<x.1 ∧ 1024*x.1<b.1 ∧ 1024*x.2≤b.2)
  | (s,y)::tail => decide (Edge b x y s) && verifies b y tail

theorem verifies_sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (b : Ray) (t : ℕ) (bt : Bottom (label b t)) (below : TriplingAgreementBelowWith rank P (label b t))
    (path : List (Step × Ray)) (x : Ray) (ok : verifies b x path=true) : P (label x t) ↔ P 1 := by
  induction path generalizing x with
  | nil =>
    obtain ⟨pos,base,slope⟩ := of_decide_eq_true ok
    apply NativeBottom1024.native_interval hp below (by unfold label; omega)
    rw [ThreeOriginalPrices.rank_bottom _ bt]
    simpa only [label, Nat.mul_add, ←Nat.mul_assoc] using
      Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)
  | cons entry path ih =>
    rcases entry with ⟨s,y⟩
    simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨h,rest⟩ := ok
    apply Iff.trans _ (ih y rest)
    cases s with
    | f n => exact forward_sound hp h t
    | r n => exact (forward_sound hp h t).symm
    | buy => exact donor_sound h t bt below
    | sell => exact (donor_sound h t bt below).symm

private def caller (i m : ℕ) : Ray := (physicalParent i,486388759756013568*m)
private def source (i m : ℕ) : Ray := (upperLabel i,3^33*m)

private theorem paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (i m t : ℕ) (path : List (Step × Ray)) (ok : verifies (caller i m) (source i m) path=true)
    (below : TriplingAgreementBelowWith rank P (physicalParent (i+m*t))) :
    P (upperLabel (i+m*t)) ↔ P 1 := by
  have b : label (caller i m) t=physicalParent (i+m*t) := by
    simp only [label,caller,physicalParent]; ring
  have x : label (source i m) t=upperLabel (i+m*t) := by
    simp only [label,source,upperLabel]; ring
  rw [←x]
  apply verifies_sound hp (caller i m) t (b ▸ (Or.inl (physical_row _))) (b ▸ below) path _ ok

-- Affine certificates. Each record gives the direction, clock and target ray.

private def path2mod4 : List (Step × Ray) :=
  [(.r 23, 7029279493933427378, 9476762676643233792),
   (.sell, 781031054881491931, 1052973630738137088),
   (.f 25, 37110321954245117, 50031545098999707),
   (.r 21, 1317989905112517650, 1776893001870606336),
   (.sell, 146443322790279739, 197432555763400704),
   (.f 16, 14660867932541282, 19765548681086304),
   (.r 10, 185342330406447809, 249875578388054016),
   (.sell, 20593592267383090, 27763953154228224),
   (.f 15, 1374456368675746, 1853020188851841)]

private theorem check_path2mod4 : verifies (caller 2 4) (source 2 4) path2mod4=true := by
  decide +kernel

private def path1mod4 : List (Step × Ray) :=
  [(.f 2, 8200811893165064, 16677181699666569),
   (.r 15, 368620307428302899, 749626735164162048),
   (.sell, 40957811936478100, 83291859462684672),
   (.f 14, 607467547641857, 1235346792567894)]

private theorem check_path1mod4 : verifies (caller 1 4) (source 1 4) path1mod4=true := by
  decide +kernel

private def path0mod8 : List (Step × Ray) :=
  [(.r 23, 2290898155611810482, 18953525353286467584),
   (.sell, 254544239512423387, 2105947261476274176),
   (.f 26, 6047274702372632, 50031545098999707),
   (.r 24, 190908179634317554, 1579460446107205632),
   (.buy, 1718173616708857985, 14215144014964850688),
   (.f 23, 36283648214235791, 300189270593998242),
   (.r 21, 429543404177214482, 3553786003741212672),
   (.sell, 47727044908579387, 394865111526801408),
   (.f 14, 6370791455997506, 52708129816230144),
   (.r 34, 387528036820415, 3206175906594816)]

private theorem check_path0mod8 : verifies (caller 0 8) (source 0 8) path0mod8=true := by
  decide +kernel

private def path3mod8 : List (Step × Ray) :=
  [(.f 3, 2756567123833058, 5559060566555523),
   (.r 1, 1837711415888705, 3706040377703682)]

private theorem check_path3mod8 : verifies (caller 3 8) (source 3 8) path3mod8=true := by
  decide +kernel

private def path7mod8 : List (Step × Ray) :=
  [(.f 3, 16608292221332459, 16677181699666569),
   (.r 31, 22370646328577742401, 22463437455746924544),
   (.sell, 2485627369841971378, 2495937495082991616),
   (.f 29, 2460487736493698, 2470693585135788)]

private theorem check_path7mod8 : verifies (caller 7 8) (source 7 8) path7mod8=true := by
  decide +kernel

private def path12mod16 : List (Step × Ray) :=
  [(.r 23, 30721186185541511858, 37907050706572935168),
   (.sell, 3413465131726834651, 4211894522952548352),
   (.f 27, 13515765391812032, 16677181699666569),
   (.r 2, 6007006840805347, 7412080755407364)]

private theorem check_path12mod16 : verifies (caller 12 16) (source 12 16) path12mod16=true := by
  decide +kernel

private def path4mod32 : List (Step × Ray) :=
  [(.f 5, 23297285438904365, 150094635296999121),
   (.r 48, 859946107730900059, 5540271966595842048),
   (.buy, 7739514969578100530, 49862447699362578432),
   (.f 15, 172183423242872171, 1109305553370218496),
   (.r 8, 1632553938895380578, 10517860061584293888),
   (.sell, 181394882099486731, 1168651117953810432),
   (.f 21, 1702497226888751, 10968475320188928)]

private theorem check_path4mod32 : verifies (caller 4 32) (source 4 32) path4mod32=true := by
  decide +kernel

private def path20mod32 : List (Step × Ray) :=
  [(.f 4, 65563068724935950, 100063090197999414),
   (.r 19, 1746376577536921147, 2665339502805909504),
   (.buy, 15717389197832290322, 23988055525253185536),
   (.f 20, 98344603087403924, 150094635296999121),
   (.r 16, 327445608288172706, 499751156776108032),
   (.sell, 36382845365352523, 55527906308456448),
   (.f 7, 7674506444254048, 11712917736940032)]

private theorem check_path20mod32 : verifies (caller 20 32) (source 20 32) path20mod32=true := by
  decide +kernel

/-- Every upper-ray comparison is affordable at its original physical parent. -/
theorem upperRay : Row224ResidualRay19.UpperRay := by
  intro P hp u below
  have cover : u%4=2 ∨ u%4=1 ∨ u%8=0 ∨ u%8=3 ∨ u%8=7 ∨ u%16=12 ∨ u%32=4 ∨ u%32=20 := by omega
  rcases cover with h | h | h | h | h | h | h | h
  · have form : u=2+4*(u/4) := by omega
    simpa only [←form] using paid hp 2 4 (u/4) path2mod4 check_path2mod4 (form ▸ below)
  · have form : u=1+4*(u/4) := by omega
    simpa only [←form] using paid hp 1 4 (u/4) path1mod4 check_path1mod4 (form ▸ below)
  · have form : u=0+8*(u/8) := by omega
    simpa only [←form] using paid hp 0 8 (u/8) path0mod8 check_path0mod8 (form ▸ below)
  · have form : u=3+8*(u/8) := by omega
    simpa only [←form] using paid hp 3 8 (u/8) path3mod8 check_path3mod8 (form ▸ below)
  · have form : u=7+8*(u/8) := by omega
    simpa only [←form] using paid hp 7 8 (u/8) path7mod8 check_path7mod8 (form ▸ below)
  · have form : u=12+16*(u/16) := by omega
    simpa only [←form] using paid hp 12 16 (u/16) path12mod16 check_path12mod16 (form ▸ below)
  · have form : u=4+32*(u/32) := by omega
    simpa only [←form] using paid hp 4 32 (u/32) path4mod32 check_path4mod32 (form ▸ below)
  · have form : u=20+32*(u/32) := by omega
    simpa only [←form] using paid hp 20 32 (u/32) path20mod32 check_path20mod32 (form ▸ below)

theorem doubled19 : Row224SiblingDoubling.Family 19 18874368 17543989 :=
  Row224ResidualRay19.doubled19_iff_upperRay.mpr upperRay

#print axioms upperRay
#print axioms doubled19

end CollatzConjecture.Row224WholeUpperRay

namespace CollatzConjecture.Row224WholeUpperRay

open Function TriplingNineStackedThree

abbrev Selected19 := Row224NewWholeClassIntegration.Selected 19 18874368 [17543989]

def Remaining (extra : List ℕ) (b : ℕ) : Prop :=
  Row224ResidualRay19.Remaining (fun _ => 12) extra b ∧ ¬Selected19 b

instance (extra : List ℕ) (b : ℕ) : Decidable (Remaining extra b) := by
  unfold Remaining
  infer_instance

/-- The completed projection strictly removes a parent retained by the
constant-12 upper-ray cut. -/
theorem strict19 :
    Row224ResidualRay19.Remaining (fun _ => 12) [] (Row224ResidualRay19.physicalParent 777) ∧
      Selected19 (Row224ResidualRay19.physicalParent 777) :=
  ⟨Row224ResidualRay19.still_open12, by decide +kernel⟩

def remainingRoots19 : List ℕ :=
  Row224NewWholeClassIntegration.remainingRoots19.filter (fun r => r%18874368 != 17543989)

theorem counts19 :
    (Row224NewWholeClassIntegration.remainingRoots19.length,remainingRoots19.length) = (164,163) := by
  decide +kernel

theorem newly_whole19 :
    Row224NewWholeClassIntegration.remainingRoots19.filter (fun r => r%18874368 == 17543989) =
      [36418357] := by
  decide +kernel

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n>0, ∃ m : ℕ, collatzStep^[m] n=1 := by
  apply Row224ResidualRay19.collatz_of_remaining (fun _ => 12) extra
  intro b prior below
  by_cases hit : Selected19 b
  · obtain ⟨row, fac, _, root⟩ := hit
    have form := Nat.mod_add_div b 288
    rw [row] at form
    have height := Nat.mod_add_div (56+72*(b/288)) (2^19)
    rw [fac,Nat.zero_add] at height
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
    have pay := doubled19 hp (b/288) _ height.symm (List.mem_singleton.mp root)
    rw [form] at pay
    exact pay below
  · exact cb b ⟨prior,hit⟩ below

#print axioms strict19
#print axioms counts19
#print axioms newly_whole19
#print axioms collatz_of_remaining

end CollatzConjecture.Row224WholeUpperRay
