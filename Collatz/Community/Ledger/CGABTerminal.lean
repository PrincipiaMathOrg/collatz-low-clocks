import Collatz.Community.Ledger.CGTerminal
import Collatz.Community.Ledger.CGSevenRowUnique

/-! Terminal witnesses for rows A and B of the 71 pure binary-slope
helper forms (notes n-2d3dd0019b, n-43c0fecfba), completing the
terminal family A-G (`CGTerminal` has C-G): `pick (h / 8)` selects
node 1951 (row A) resp. 4229 (row B) with the certificate parameter,
the selected primitive edge (1951.1 resp. 4229.13) gives `Used`, and
the fee bound holds since `cA = 2048 * parent (hA) + 914` and
`cB = 8 * parent (hB) + 2` coefficientwise while the header fees are
at least 2049 resp. 9. Hence `terminal (h t) (c t)` on A and B.
Rows A and B are always Paid (`CGSixRowPriceIff.paid_A_stock` /
`paid_B_stock`), so this does not give a discount; the necessity
projection (every Discounted 71-form matches an unpaid C-G row) and
hence the full two iff statements remain open, and no claim that an
unpaid-row witness is satisfiable. -/
namespace CollatzConjecture.CGABTerminal
open Row314CompFiveLocate (pick pick_spec)
open ThreeHeightSixGateCertificates (value)
open private tree46 prior46 tree44 prior44 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter1
open private tree3 prior3 tree2 prior2 from Collatz.Community.Ledger.Row314CompFiveSelectorChapter0
open private choices46 choices44 from Collatz.Community.Ledger.Row314CompFiveLocateChapter1
open private choices3 choices2 from Collatz.Community.Ledger.Row314CompFiveLocateChapter0
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

theorem pick_eq_take46 (x : ℕ) : pick x = Row314CompFiveLocate.take46 x := rfl

theorem value_eq (a b u : ℕ) : value ⟨a, b⟩ u = a + b * u := rfl

theorem header1951_A : ∃ fee, 2049 ≤ fee ∧
    Row314CompFiveData.header 1951 = some ⟨⟨57394, 248832⟩, fee⟩ := by
  have h : (Row314CompFiveData.header 1951).map
      (fun cl => decide (cl.form = ⟨57394, 248832⟩ ∧ 2049 ≤ cl.fee)) =
      some true := by decide +kernel
  cases hhead : Row314CompFiveData.header 1951 with
  | none => rw [hhead] at h; simp at h
  | some cl =>
    rw [hhead] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨hform, hfee⟩ := h
    exact ⟨cl.fee, hfee, by rw [← hform]⟩

theorem header4229_B : ∃ fee, 9 ≤ fee ∧
    Row314CompFiveData.header 4229 = some ⟨⟨1349938, 1492992⟩, fee⟩ := by
  have h : (Row314CompFiveData.header 4229).map
      (fun cl => decide (cl.form = ⟨1349938, 1492992⟩ ∧ 9 ≤ cl.fee)) =
      some true := by decide +kernel
  cases hhead : Row314CompFiveData.header 4229 with
  | none => rw [hhead] at h; simp at h
  | some cl =>
    rw [hhead] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨hform, hfee⟩ := h
    exact ⟨cl.fee, hfee, by rw [← hform]⟩

theorem pick_A_index (t : ℕ) : (pick (ABWholeClassMergers.hA t / 8)).map (·.index) = some 1951 := by
  have hdiv : ABWholeClassMergers.hA t / 8 = 598235477428034412 + 7011906707722862592 * t := by show (4785883819424275303 + 56095253661782900736 * t) / 8 = _; omega
  rw [hdiv, pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_pos (by omega : (598235477428034412 + 7011906707722862592 * t) % 3 = 0)]
  rw [show (598235477428034412 + 7011906707722862592 * t) / 3 = 199411825809344804 + 2337302235907620864 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take44 (parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (199411825809344804 + 2337302235907620864 * t))).map (·.index) = some 1951
  have hpar : parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (199411825809344804 + 2337302235907620864 * t) = 199411825809344804 + 2337302235907620864 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root44, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take44, Row314EnvelopeLocate.locate, tree44, prior44, choices44]
  try dsimp only
  rw [if_neg (by omega : ¬ (199411825809344804 + 2337302235907620864 * t) % 3 = 0), if_neg (by omega : ¬ (199411825809344804 + 2337302235907620864 * t) % 3 = 1)]
  rw [show (199411825809344804 + 2337302235907620864 * t) / 3 = 66470608603114934 + 779100745302540288 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take3 (parameter Row314CompFiveSelector.root3 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 2 3) (66470608603114934 + 779100745302540288 * t))).map (·.index) = some 1951
  have hpar : parameter Row314CompFiveSelector.root3 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 2 3) (66470608603114934 + 779100745302540288 * t) = 66470608603114934 + 779100745302540288 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root3, Row314CompFiveSelector.root44]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take3, Row314EnvelopeLocate.locate, tree3, prior3, choices3]
  try dsimp only
  rw [if_neg (by omega : ¬ (66470608603114934 + 779100745302540288 * t) % 3 = 0), if_neg (by omega : ¬ (66470608603114934 + 779100745302540288 * t) % 3 = 1)]
  rw [show (66470608603114934 + 779100745302540288 * t) / 3 = 22156869534371644 + 259700248434180096 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (22156869534371644 + 259700248434180096 * t) % 2 = 0)]
  rw [show (22156869534371644 + 259700248434180096 * t) / 2 = 11078434767185822 + 129850124217090048 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (11078434767185822 + 129850124217090048 * t) % 2 = 0)]
  rw [show (11078434767185822 + 129850124217090048 * t) / 2 = 5539217383592911 + 64925062108545024 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  obtain ⟨fee, -, hheader⟩ := header1951_A
  simp only [hheader, Option.map_some]

theorem pick_B_index (t : ℕ) : (pick (ABWholeClassMergers.hB t / 8)).map (·.index) = some 4229 := by
  have hdiv : ABWholeClassMergers.hB t / 8 = 35550401748506547633 + 118192468620711297024 * t := by show (284403213988052381071 + 945539748965690376192 * t) / 8 = _; omega
  rw [hdiv, pick_eq_take46]
  simp only [Row314CompFiveLocate.take46, Row314EnvelopeLocate.locate, tree46, prior46, choices46]
  try dsimp only
  rw [if_pos (by omega : (35550401748506547633 + 118192468620711297024 * t) % 3 = 0)]
  rw [show (35550401748506547633 + 118192468620711297024 * t) / 3 = 11850133916168849211 + 39397489540237099008 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take44 (parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (11850133916168849211 + 39397489540237099008 * t))).map (·.index) = some 4229
  have hpar : parameter Row314CompFiveSelector.root44 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root46 0 3) (11850133916168849211 + 39397489540237099008 * t) = 11850133916168849211 + 39397489540237099008 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root44, Row314CompFiveSelector.root46]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take44, Row314EnvelopeLocate.locate, tree44, prior44, choices44]
  try dsimp only
  rw [if_pos (by omega : (11850133916168849211 + 39397489540237099008 * t) % 3 = 0)]
  rw [show (11850133916168849211 + 39397489540237099008 * t) / 3 = 3950044638722949737 + 13132496513412366336 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  show (Row314CompFiveLocate.take2 (parameter Row314CompFiveSelector.root2 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 0 3) (3950044638722949737 + 13132496513412366336 * t))).map (·.index) = some 4229
  have hpar : parameter Row314CompFiveSelector.root2 (Row314EnvelopeFootprintCover.sub Row314CompFiveSelector.root44 0 3) (3950044638722949737 + 13132496513412366336 * t) = 3950044638722949737 + 13132496513412366336 * t := by
    simp only [parameter, offset, stride, Row314EnvelopeFootprintCover.sub, Row314CompFiveSelector.root2, Row314CompFiveSelector.root44]
    norm_num
  rw [hpar]
  simp only [Row314CompFiveLocate.take2, Row314EnvelopeLocate.locate, tree2, prior2, choices2]
  try dsimp only
  rw [if_neg (by omega : ¬ (3950044638722949737 + 13132496513412366336 * t) % 3 = 0), if_neg (by omega : ¬ (3950044638722949737 + 13132496513412366336 * t) % 3 = 1)]
  rw [show (3950044638722949737 + 13132496513412366336 * t) / 3 = 1316681546240983245 + 4377498837804122112 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_pos (by omega : (1316681546240983245 + 4377498837804122112 * t) % 3 = 0)]
  rw [show (1316681546240983245 + 4377498837804122112 * t) / 3 = 438893848746994415 + 1459166279268040704 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (438893848746994415 + 1459166279268040704 * t) % 2 = 0)]
  rw [show (438893848746994415 + 1459166279268040704 * t) / 2 = 219446924373497207 + 729583139634020352 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (219446924373497207 + 729583139634020352 * t) % 2 = 0)]
  rw [show (219446924373497207 + 729583139634020352 * t) / 2 = 109723462186748603 + 364791569817010176 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  try dsimp only
  rw [if_neg (by omega : ¬ (109723462186748603 + 364791569817010176 * t) % 2 = 0)]
  rw [show (109723462186748603 + 364791569817010176 * t) / 2 = 54861731093374301 + 182395784908505088 * t by omega]
  try simp only [Row314EnvelopeLocate.locate]
  obtain ⟨fee, -, hheader⟩ := header4229_B
  simp only [hheader, Option.map_some]

private theorem parameter_of {t node pa pb c slope fee s : ℕ}
    (hindex : (pick t).map (·.index) = some node)
    (hheader : Row314CompFiveData.header node = some ⟨⟨c, slope⟩, fee⟩)
    (hslope : 0 < slope)
    (hvalue : value ⟨2098, 2304⟩ t = c + slope * pa + (slope * pb) * s) :
    ∃ z, pick t = some z ∧ z.index = node ∧ z.parameter = pa + pb * s := by
  obtain ⟨z, hpick, hh, hval, _⟩ := pick_spec t
  have hz : z.index = node := by rw [hpick] at hindex; simpa using hindex
  rw [hz, hheader] at hh
  have hclaim : z.claim = ⟨⟨c, slope⟩, fee⟩ := Option.some.inj hh.symm
  refine ⟨z, hpick, hz, ?_⟩
  rw [hclaim] at hval
  rw [value_eq] at hval hvalue
  have hmul : (slope * pb) * s = slope * (pb * s) := by ring
  rw [hmul] at hvalue
  have hdist : slope * (pa + pb * s) = slope * pa + slope * (pb * s) := by ring
  have heq : slope * z.parameter = slope * (pa + pb * s) := by rw [hdist]; omega
  exact Nat.mul_left_cancel hslope heq

theorem pick_A (t : ℕ) : ∃ z, pick (ABWholeClassMergers.hA t / 8) = some z ∧ z.index = 1951 ∧ z.parameter = 5539217383592911 + 64925062108545024 * t := by
  have hdiv : ABWholeClassMergers.hA t / 8 = 598235477428034412 + 7011906707722862592 * t := by show (4785883819424275303 + 56095253661782900736 * t) / 8 = _; omega
  rw [hdiv]
  obtain ⟨fee, -, hheader⟩ := header1951_A
  refine parameter_of (t := 598235477428034412 + 7011906707722862592 * t) ?_ hheader (by norm_num) (by rw [value_eq]; ring)
  have := pick_A_index t
  rwa [hdiv] at this

theorem pick_B (t : ℕ) : ∃ z, pick (ABWholeClassMergers.hB t / 8) = some z ∧ z.index = 4229 ∧ z.parameter = 54861731093374301 + 182395784908505088 * t := by
  have hdiv : ABWholeClassMergers.hB t / 8 = 35550401748506547633 + 118192468620711297024 * t := by show (284403213988052381071 + 945539748965690376192 * t) / 8 = _; omega
  rw [hdiv]
  obtain ⟨fee, -, hheader⟩ := header4229_B
  refine parameter_of (t := 35550401748506547633 + 118192468620711297024 * t) ?_ hheader (by norm_num) (by rw [value_eq]; ring)
  have := pick_B_index t
  rwa [hdiv] at this


theorem edge_A_mem : ∃ e ∈ ((Row314CompFiveGraph.book.get 1951).map (·.edges)).getD [],
    e.1.1 = ⟨117543826, 509607936⟩ ∧ e.2 = none := by
  have h : (((Row314CompFiveGraph.book.get 1951).map (·.edges)).getD []).any
      (fun e => decide (e.1.1 = ⟨117543826, 509607936⟩ ∧ e.2 = none)) = true := by
    decide +kernel
  rw [List.any_eq_true] at h
  obtain ⟨e, hmem, he⟩ := h
  exact ⟨e, hmem, by simpa using he⟩

set_option maxRecDepth 100000 in
theorem used_A (t : ℕ) :
    Row314CompFiveGraph.Used 1951 (5539217383592911 + 64925062108545024 * t) (CGSixRowPriceIff.cA t) := by
  have e : CGSixRowPriceIff.cA t = value ⟨117543826, 509607936⟩ (5539217383592911 + 64925062108545024 * t) := by
    rw [value_eq]
    show (2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t)) = 117543826 + 509607936 * (5539217383592911 + 64925062108545024 * t)
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 1951).isSome = true)
  obtain ⟨ed, hmem, hform, hnext⟩ := edge_A_mem
  rw [hn] at hmem
  simp only [Option.map_some, Option.getD_some] at hmem
  rw [← hform]
  exact Row314AffineTerminals.Terminal.primitive hn hmem hnext

theorem terminal_A (t : ℕ) :
    Row314CostedPointed.terminal (ABWholeClassMergers.hA t) (CGSixRowPriceIff.cA t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_A t
  obtain ⟨fee, hfee, hheader⟩ := header1951_A
  have hclaim : z.claim = ⟨⟨57394, 248832⟩, fee⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (ABWholeClassMergers.hA t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, hheader] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_A t
  · rw [hclaim]
    have hparent : Row314CommonRank.parent (ABWholeClassMergers.hA t) =
        1378334539994191287346 + 16155433054593475411968 * t := by
      show 82 + 288 * (4785883819424275303 + 56095253661782900736 * t) = _
      ring
    have hc : CGSixRowPriceIff.cA t = 2048 * Row314CommonRank.parent (ABWholeClassMergers.hA t) + 914 := by
      rw [hparent]
      show (2290970644338283410 + 2 ^ 61 * (1224206 + 14348907 * t)) = 2048 * (1378334539994191287346 + 16155433054593475411968 * t) + 914
      ring
    rw [hc]
    have hpos : 0 < Row314CommonRank.parent (ABWholeClassMergers.hA t) := by rw [hparent]; positivity
    nlinarith [hfee, hpos]

theorem edge_B_mem : ∃ e ∈ ((Row314CompFiveGraph.book.get 4229).map (·.edges)).getD [],
    e.1.1 = ⟨10799506, 11943936⟩ ∧ e.2 = none := by
  have h : (((Row314CompFiveGraph.book.get 4229).map (·.edges)).getD []).any
      (fun e => decide (e.1.1 = ⟨10799506, 11943936⟩ ∧ e.2 = none)) = true := by
    decide +kernel
  rw [List.any_eq_true] at h
  obtain ⟨e, hmem, he⟩ := h
  exact ⟨e, hmem, by simpa using he⟩

set_option maxRecDepth 100000 in
theorem used_B (t : ℕ) :
    Row314CompFiveGraph.Used 4229 (54861731093374301 + 182395784908505088 * t) (CGSixRowPriceIff.cB t) := by
  have e : CGSixRowPriceIff.cB t = value ⟨10799506, 11943936⟩ (54861731093374301 + 182395784908505088 * t) := by
    rw [value_eq]
    show (36655530309412587922 + 2 ^ 65 * (17760 + 59049 * t)) = 10799506 + 11943936 * (54861731093374301 + 182395784908505088 * t)
    ring
  rw [e]
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
    (by decide +kernel : (Row314CompFiveGraph.book.get 4229).isSome = true)
  obtain ⟨ed, hmem, hform, hnext⟩ := edge_B_mem
  rw [hn] at hmem
  simp only [Option.map_some, Option.getD_some] at hmem
  rw [← hform]
  exact Row314AffineTerminals.Terminal.primitive hn hmem hnext

theorem terminal_B (t : ℕ) :
    Row314CostedPointed.terminal (ABWholeClassMergers.hB t) (CGSixRowPriceIff.cB t) := by
  obtain ⟨z, hpick, hindex, hparam⟩ := pick_B t
  obtain ⟨fee, hfee, hheader⟩ := header4229_B
  have hclaim : z.claim = ⟨⟨1349938, 1492992⟩, fee⟩ := by
    obtain ⟨z2, hp2, hh, _, _⟩ := pick_spec (ABWholeClassMergers.hB t / 8)
    rw [hpick] at hp2
    cases Option.some.inj hp2
    rw [hindex, hheader] at hh
    exact Option.some.inj hh.symm
  refine ⟨z, hpick, ?_, ?_⟩
  · rw [hindex, hparam]
    exact used_B t
  · rw [hclaim]
    have hparent : Row314CommonRank.parent (ABWholeClassMergers.hB t) =
        81908125628559085748530 + 272315447702118828343296 * t := by
      show 82 + 288 * (284403213988052381071 + 945539748965690376192 * t) = _
      ring
    have hc : CGSixRowPriceIff.cB t = 8 * Row314CommonRank.parent (ABWholeClassMergers.hB t) + 2 := by
      rw [hparent]
      show (36655530309412587922 + 2 ^ 65 * (17760 + 59049 * t)) = 8 * (81908125628559085748530 + 272315447702118828343296 * t) + 2
      ring
    rw [hc]
    have hpos : 0 < Row314CommonRank.parent (ABWholeClassMergers.hB t) := by rw [hparent]; positivity
    nlinarith [hfee, hpos]

#print axioms pick_A_index
#print axioms pick_B_index
#print axioms used_A
#print axioms used_B
#print axioms terminal_A
#print axioms terminal_B

end CollatzConjecture.CGABTerminal
