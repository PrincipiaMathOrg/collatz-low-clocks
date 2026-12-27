import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact29Crest1865
open Row314RunOneSourceOriginalClient (Witness)
open Row314RunOneSourceOriginal (stock)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem half (n : ℕ) : shortcutStep (2*n) = n := by
  have he : Even (2*n) := ⟨n, by omega⟩
  simp [shortcutStep, he]

private theorem odd (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  have ho : ¬ Even (2*n+1) := by rintro ⟨u, hu⟩; omega
  simp [shortcutStep, ho]
  omega

private theorem before (n : ℕ) (hn : 0<n) : shortcutStep (2*n-1)=3*n-1 := by
  rw [show 2*n-1=2*(n-1)+1 by omega, odd]
  omega

/-- The terminal value after all prescribed odd steps of the actual shortcut. -/
theorem crest (a w : ℕ) (hw : 0<w) :
    shortcutStep^[a] (2^a*w-1)=3^a*w-1 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    rw [show 2^(a+1)*w=2*(2^a*w) by ring, before _ (by positivity)]
    rw [show 3*(2^a*w)=2^a*(3*w) by ring, ih _ (by omega)]
    congr 1
    ring

/-- Exact positive-character endpoints, with no cutoff on the valuation. -/
theorem normalize (a w x : ℕ) (hw : 0<w) (phase : 3^a*w=4*x+1) :
    shortcutStep^[a+2] (2^a*w-1)=x ∧
    shortcutStep^[a+2] (3*(2^a*w)-1)=9*x+2 := by
  have high : 3^a*(3*w)=12*x+3 := by rw [show 3^a*(3*w)=3*(3^a*w) by ring,phase]; omega
  rw [Nat.add_comm a 2, Function.iterate_add_apply, Function.iterate_add_apply,
      show 3*(2^a*w)=2^a*(3*w) by ring, crest a w hw, crest a (3*w) (by omega),
      phase,high]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [show 4*x+1-1=2*(2*x) by omega,half,half,
      show 12*x+3-1=2*(2*(3*x)+1) by omega,half,odd]
  omega

/-- A whole dyadic progression of the normalized pair has this synchronous value. -/
theorem six (j : ℕ) : shortcutStep^[6] (46+64*j)=shortcutStep^[6] (9*(46+64*j)+2) := by
  rw [show 9*(46+64*j)+2=416+576*j by omega]
  exact (sound 6 46 64 20 27 (by decide +kernel) j).trans
    (sound 6 416 576 20 27 (by decide +kernel) j).symm

abbrev source (k : ℕ) := 242210402292351190834+283982221662775934976*k
abbrev donor (k : ℕ) := 155691067726525641471352369137970+182541686432865033815525261574144*k
abbrev upper (k : ℕ) := 10369357013027378750+12157665459056928801*k
abbrev t (k : ℕ) := 1865+2187*k
abbrev sourceIndex (k : ℕ) := 40296+131072*t k
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k

theorem wallet (k : ℕ) : stock (donor k)=donor k := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (155691067726525641471352369137970+182541686432865033815525261574144*k)%309237645312 = 908794612018%309237645312
  omega

/-- Any meeting of the normalized upper pair funds the actual crossed donor. -/
theorem witness (k a w x : ℕ) (hw : 0<w) (shell : upper k+1=2^a*w)
    (phase : 3^a*w=4*x+1) (hit : Row314SmallerTransfers.Meets x (9*x+2)) : Witness (source k) := by
  obtain ⟨i,j,hit⟩ := hit
  obtain ⟨low,high⟩ := normalize a w x hw phase
  rw [←shell] at low high
  have ss : shortcutStep^[41] (9*source k-1)=upper k := by
    rw [show 9*source k-1=2179893620631160717505+2555839994964983414784*k by dsimp [source]; omega]
    exact sound 41 2179893620631160717505 2555839994964983414784 10369357013027378750 12157665459056928801 (by decide +kernel) k
  have dd : shortcutStep^[104] (donor k)=3*(upper k+1)-1 := by
    rw [show 3*(upper k+1)-1=31108071039082136252+36472996377170786403*k by dsimp [upper]; omega]
    exact sound 104 155691067726525641471352369137970 182541686432865033815525261574144 31108071039082136252 36472996377170786403 (by decide +kernel) k
  refine ⟨donor k, by dsimp [donor]; omega, by dsimp [donor]; omega, ?_, Or.inr ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [donor,source]; omega
  · refine ⟨41,104,?_⟩
    rw [show 9*donor k-1=1401219609538730773242171322241729+1642875177895785304339727354167296*k by dsimp [donor]; omega]
    exact (sound 41 242210402292351190834 283982221662775934976 384050259741754784 450283905890997363 (by decide +kernel) k).trans
      (sound 104 1401219609538730773242171322241729 1642875177895785304339727354167296 384050259741754784 450283905890997363 (by decide +kernel) k).symm
  · refine ⟨i+(a+2)+41,j+(a+2)+104,?_⟩
    rw [Function.iterate_add_apply shortcutStep (i+(a+2)) 41,
        Function.iterate_add_apply shortcutStep (j+(a+2)) 104, ss,dd,
        Function.iterate_add_apply shortcutStep i (a+2),
        Function.iterate_add_apply shortcutStep j (a+2)]
    simpa only [Nat.add_sub_cancel] using (show shortcutStep^[i] (shortcutStep^[a+2] (upper k+1-1))=shortcutStep^[j] (shortcutStep^[a+2] (3*(upper k+1)-1)) by rw [low,high]; exact hit)

theorem original (k a w x : ℕ) (hw : 0<w) (shell : upper k+1=2^a*w)
    (phase : 3^a*w=4*x+1) (hit : Row314SmallerTransfers.Meets x (9*x+2))
    {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*tubeIndex k))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*tubeIndex k)) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex k) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex k := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex k=source k := by dsimp [sourceIndex,t,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness k a w x hw shell phase hit)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

theorem original_six (k a w j : ℕ) (hw : 0<w) (shell : upper k+1=2^a*w)
    (phase : 3^a*w=4*(46+64*j)+1) {P : ℕ → Prop}
    (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*tubeIndex k))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*tubeIndex k)) :=
  original k a w _ hw shell phase ⟨6,6,six j⟩ inv prior

#print axioms original_six
#print axioms normalize
#print axioms six
#print axioms original
end CollatzConjecture.Row314Exact29Crest1865
