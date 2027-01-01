import Collatz.Community.Ledger.OneFamilySparseForwardWordClasses

namespace CollatzConjecture.OneFamilySparseDepthFortyOne
open OneFamilySparseForwardWordClasses
open OneFamilySparse2828PairedCentres (slope offset)
open OneFamilySparseForwardedRay (Selected)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

structure Input where
  clock : Fin 5
  length : ℕ
  code : ℕ
  sender : ℕ

structure Entry where
  first : ℕ
  precision : ℕ
  lower : Input
  upper : Input

private def bits : ℕ → ℕ → List Bool
  | 0,_ => []
  | h+1,n => (n%2==1)::bits h (n/2)

private def Input.tail (a : Input) := bits a.length a.code

def entries : List Entry := [
  ⟨352663762231035044, 37, ⟨0, 38, 94489280511, 186006443655167⟩, ⟨0, 43, 5222680231935, 220452081369087⟩⟩,
  ⟨52474491637036802, 39, ⟨0, 38, 94489280511, 27676769255423⟩, ⟨0, 46, 41781441855483, 29157419462503⟩⟩,
  ⟨393778552466199354, 39, ⟨0, 40, 128849018879, 276922311376895⟩, ⟨3, 49, 126993593008127, 218802813927423⟩⟩,
  ⟨903010758320031821, 39, ⟨0, 38, 94489280511, 476277513388031⟩, ⟨0, 46, 41781441855479, 501757380359407⟩⟩,
  ⟨1470034936108695167, 39, ⟨0, 38, 94489280511, 775344676143103⟩, ⟨0, 46, 41781441855471, 816824020957343⟩⟩,
  ⟨1682958084786444978, 39, ⟨0, 40, 133143986175, 1183529778020351⟩, ⟨0, 46, 41506563948543, 935134639423487⟩⟩,
  ⟨3095481987812183532, 41, ⟨0, 40, 128849018879, 2176878404173823⟩, ⟨3, 52, 1015948744065019, 1528891279748967⟩⟩,
  ⟨3354556468171017464, 41, ⟨0, 38, 94489280511, 1769303187652607⟩, ⟨0, 49, 299067162755055, 1656850904578207⟩⟩,
  ⟨3595797438802180602, 41, ⟨0, 40, 128849018879, 2528722125062143⟩, ⟨3, 52, 1015948744064991, 1776002370414015⟩⟩,
  ⟨7577763651604575007, 41, ⟨0, 43, 927712935935, 4736902250889215⟩, ⟨3, 52, 1062128232431615, 3742737580949503⟩⟩,
  ⟨8674577430364652975, 41, ⟨0, 38, 94489280511, 4575256861736959⟩, ⟨0, 49, 334251534843767, 4284465501983215⟩⟩,
  ⟨8887500579042402786, 41, ⟨0, 40, 133143986175, 6250079358812159⟩, ⟨0, 49, 332052511588343, 4389630496175343⟩⟩,
  ⟨9249362034989147493, 41, ⟨0, 40, 128849018879, 6504556171100159⟩, ⟨3, 52, 1015948744065007, 4568357694929055⟩⟩,
  ⟨12274908570783674086, 41, ⟨0, 43, 944892805119, 7673113693126655⟩, ⟨0, 49, 297967651127295, 6062707115556863⟩⟩,
  ⟨12276848677492631879, 41, ⟨0, 38, 94489280511, 6475212954533887⟩, ⟨0, 49, 334251534843771, 6063665354771559⟩⟩,
  ⟨12489771826170381690, 41, ⟨0, 40, 133143986175, 8783354149208063⟩, ⟨0, 49, 332052511588347, 6168830348963687⟩⟩,
  ⟨12777164128482628949, 41, ⟨0, 38, 94489280511, 6739095745200127⟩, ⟨0, 49, 334251534843743, 6310776445436607⟩⟩,
  ⟨12990087277160378760, 41, ⟨0, 40, 133143986175, 9135197870096383⟩, ⟨0, 49, 332052511588319, 6415941439628735⟩⟩,
  ⟨16212663558613942163, 41, ⟨0, 38, 94489280511, 8551090907774975⟩, ⟨0, 49, 334251534843831, 8007605934669935⟩⟩,
  ⟨18430728724669595840, 41, ⟨0, 38, 94489280511, 9720971279728639⟩, ⟨0, 49, 334251534843759, 9103131769951647⟩⟩,
  ⟨18643651873347345651, 41, ⟨0, 40, 133143986175, 13111031916134399⟩, ⟨0, 49, 332052511588335, 9208296764143775⟩⟩,
  ⟨19814934805741921067, 41, ⟨0, 38, 94489280511, 10451047000571903⟩, ⟨0, 49, 334251534843835, 9786805787458279⟩⟩,
  ⟨25968814852918885028, 41, ⟨0, 38, 94489280511, 13696805325766655⟩, ⟨0, 49, 334251534843823, 12826272202638367⟩⟩,
  ⟨27519792750987875945, 41, ⟨0, 38, 94489280511, 14514841976831999⟩, ⟨0, 49, 334251534843863, 13592316583700015⟩⟩,
  ⟨28298061230305649165, 41, ⟨0, 40, 377957122045, 19900435090491163⟩, ⟨0, 49, 334251534843583, 13976711613623423⟩⟩,
  ⟨30404945185030192382, 41, ⟨0, 38, 94489280511, 16036566069673983⟩, ⟨0, 49, 299067162755007, 15017323873201791⟩⟩,
  ⟨31122063998115854849, 41, ⟨0, 38, 94489280511, 16414798069628927⟩, ⟨0, 49, 334251534843867, 15371516436488359⟩⟩,
  ⟨34173988249154836976, 41, ⟨0, 38, 94489280511, 18024483092692991⟩, ⟨0, 49, 299067162755039, 16878894089545151⟩⟩,
  ⟨35966207117854991031, 41, ⟨0, 40, 128849018879, 25293010866536447⟩, ⟨3, 52, 1015948744065015, 17764089936442607⟩⟩]

private def paidAt (r : Rail) (w : List Bool) (x v : ℕ) : Bool := decide (
    196609 * 2^w.length * r.stride ≤ 144 * slope w ∧
    0 < x ∧ slope w * (x+1) + offset w = 2^w.length * (r.base+r.stride*v+1) ∧
    196609*x ≤ buyer v)

private def verified (a : Entry) : Bool :=
  decide (a.precision = exponent a.lower.clock a.upper.clock a.lower.tail a.upper.tail) &&
  paidAt (forward false a.lower.clock) (true::a.lower.tail) a.lower.sender a.first &&
  paidAt (forward true a.upper.clock) (true::a.upper.tail) a.upper.sender a.first

private theorem verified_all : entries.all verified = true := by decide +kernel

private theorem accepts {r : Rail} {w : List Bool} {x v : ℕ} (ok : paidAt r w x v = true) :
    Accepts r w v := by
  unfold paidAt at ok
  obtain ⟨fee,pos,eqn,price⟩ := of_decide_eq_true ok
  exact ⟨fee,x,pos,eqn,price⟩

/-- Every coefficient on this table pays the two actual original interval labels. -/
theorem selected_original (v : ℕ)
    (reading : ∃ a ∈ entries, Selected (buyer v) (buyer a.first) 4 (2+a.precision))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer v)) : Q P (buyer v) := by
  obtain ⟨a,mem,read⟩ := reading
  have ok := List.all_eq_true.mp verified_all a mem
  simp only [verified, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨prec,lo⟩,hi⟩ := ok
  have first : Good a.lower.clock a.upper.clock a.lower.tail a.upper.tail a.first :=
    ⟨accepts lo, accepts hi⟩
  obtain ⟨z,hz⟩ := (physical_reading a.first v a.precision).1 read
  apply original a.lower.clock a.upper.clock a.lower.tail a.upper.tail _ inv below
  rw [hz]
  apply (both_shift _ _ _ _ first _).2
  rw [←prec]
  exact dvd_mul_right _ _

#print axioms verified_all
#print axioms selected_original
end CollatzConjecture.OneFamilySparseDepthFortyOne
