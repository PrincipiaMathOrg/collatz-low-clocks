import Collatz.Community.Ledger.OneFamilySparse14310EarlierCensus

namespace CollatzConjecture.OneFamilySparse14310FrontPorts
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse14310Earlier
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

structure Ticket where
  r : ℕ
  stride : ℕ
  x : ℕ
  dx : ℕ
  meeting : ℕ
  next : ℕ
  senderClock : ℕ
  frontClock : ℕ
  deriving DecidableEq

def Valid (t : Ticket) : Prop :=
  0<t.x ∧ 196609*t.x≤buyer t.r ∧ 196609*t.dx≤12824703626379264*t.stride ∧
  replay t.senderClock t.x t.dx=some (t.meeting,t.next) ∧
  replay t.frontClock (front t.r+6) (7625597484987*t.stride)=some (t.meeting,t.next)
instance (t : Ticket) : Decidable (Valid t) := by unfold Valid; infer_instance

theorem original_of_valid (t : Ticket) (valid : Valid t) (s : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (t.r+t.stride*s))) :
    Q P (buyer (t.r+t.stride*s)) := by
  obtain ⟨pos,fee,rate,input,tgt⟩ := valid
  have price : 196609*(t.x+t.dx*s)≤buyer (t.r+t.stride*s) := by
    calc
      _ = 196609*t.x+(196609*t.dx)*s := by ring
      _ ≤ buyer t.r+(12824703626379264*t.stride)*s :=
        Nat.add_le_add fee (Nat.mul_le_mul_right s rate)
      _ = buyer (t.r+t.stride*s) := by unfold buyer;ring
  have floor : buyer (t.r+t.stride*s)≤V (buyer (t.r+t.stride*s)) := by unfold V rank;split <;> omega
  have paid := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<t.x+t.dx*s by omega) (price.trans floor)
  have h1 := (label_iterate inv t.senderClock (t.x+t.dx*s)).trans (Iff.of_eq (congrArg P
    (result t.senderClock t.x t.dx t.meeting t.next s input)))
  have h2 := (label_iterate inv t.frontClock (front t.r+6+7625597484987*t.stride*s)).trans
    (Iff.of_eq (congrArg P (result t.frontClock (front t.r+6) (7625597484987*t.stride) t.meeting t.next s tgt)))
  apply (OneFamilySparse14310EarlierCensus.one_label _ inv below).mpr
  rw [show front (t.r+t.stride*s)+6=front t.r+6+7625597484987*t.stride*s by unfold front;ring]
  exact h2.trans (h1.symm.trans paid)

def ports : List Ticket := [
  ⟨1037235, 1594323, 46879266319493631, 72057594037927936, 7909540201667655395, 12157665459056928801, 56, 0⟩,
  ⟨3154206, 4782969, 190078195718483967, 288230376151711744, 24052708935058069772, 36472996377170786403, 58, 0⟩,
  ⟨4673865, 4782969, 281655599877351423, 288230376151711744, 35641016783495929205, 36472996377170786403, 58, 0⟩,
  ⟨13903815, 43046721, 744772539260542975, 2305843009213693952, 106024900290051689855, 328256967394537077627, 61, 0⟩,
  ⟨14989871, 43046721, 802948274300026879, 2305843009213693952, 114306726192206731127, 328256967394537077627, 61, 0⟩,
  ⟨28608233, 43046721, 1532430197316681727, 2305843009213693952, 218154873209049262421, 328256967394537077627, 61, 0⟩,
  ⟨168940847, 387420489, 8043995259372044287, 18446744073709551616, 1288274901589100728439, 2954312706550833698643, 64, 0⟩,
  ⟨170474124, 387420489, 8117001125649563647, 18446744073709551616, 1299967054824089140838, 2954312706550833698643, 64, 0⟩,
  ⟨225160517, 387420489, 10720853850602635263, 18446744073709551616, 1716983475747899822729, 2954312706550833698643, 64, 0⟩,
  ⟨229408934, 387420489, 10923139128079007743, 18446744073709551616, 1749380193738275838308, 2954312706550833698643, 64, 0⟩,
  ⟨93866861, 1162261467, 5959202880686555135, 73786976294838206464, 715790902759551480257, 8862938119652501095929, 66, 0⟩,
  ⟨173189264, 1162261467, 10995040715797889023, 73786976294838206464, 1320671619579476744018, 8862938119652501095929, 66, 0⟩,
  ⟨195828869, 1162261467, 12432331759930474495, 73786976294838206464, 1493312134528575854153, 8862938119652501095929, 66, 0⟩,
  ⟨374262383, 1162261467, 23760307298607333375, 73786976294838206464, 2853974290124368508471, 8862938119652501095929, 66, 0⟩,
  ⟨476224391, 1162261467, 30233436177851252735, 73786976294838206464, 3631495521893392882367, 8862938119652501095929, 66, 0⟩,
  ⟨233, 512, 5494933769031, 12050326889856, 10431788327147, 22876792454961, 7, 9⟩
]

theorem validated : ports.all (fun t => decide (Valid t))=true := by decide +kernel

theorem original (t : Ticket) (mem : t∈ports) (s : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (t.r+t.stride*s))) :
    Q P (buyer (t.r+t.stride*s)) :=
  original_of_valid t (of_decide_eq_true (List.all_eq_true.mp validated t mem)) s inv below

#print axioms original_of_valid
#print axioms validated
#print axioms original
end CollatzConjecture.OneFamilySparse14310FrontPorts
