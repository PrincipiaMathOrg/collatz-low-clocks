import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314EarlierClockAllSigns
open Row314AffineWordReplay (sound)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginalClient (Witness)
open Row314RunOneSourceOriginal (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

inductive Side where | contracted | centre | expanded
abbrev shape (b : Side) (x : ℕ) : ℕ := match b with
  | .contracted => (x-2)/3
  | .centre => x
  | .expanded => 3*x+2

abbrev w (k : ℕ) := (26563403+33554432*k)
abbrev source (k : ℕ) := (13797045081260427750229810+17428188652935605013970944*k)
abbrev sourceIndex (k : ℕ) := (13926873800040+17592186044416*k)
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82+576*(14923+16384*tubeIndex k)
abbrev lower (k : ℕ) := (5395556257852892069177+6815573319906622439424*k)
theorem lower_contact (b : Side) (k : ℕ) : Meets (source k) (shape b (lower k)) := by
  cases b
  · refine ⟨68,44,?_⟩
    have left := sound 68 13797045081260427750229810 17428188652935605013970944 9624629487427374692 12157665459056928801 (by decide +kernel) k
    have right := sound 44 1798518752617630689725 2271857773302207479808 9624629487427374692 12157665459056928801 (by decide +kernel) k
    rw [show source k=(13797045081260427750229810+17428188652935605013970944*k) by dsimp [source] <;> omega,
        show shape .contracted (lower k)=(1798518752617630689725+2271857773302207479808*k) by dsimp [shape,lower] <;> omega]
    exact left.trans right.symm
  · refine ⟨24,0,?_⟩
    have left := sound 24 13797045081260427750229810 17428188652935605013970944 5395556257852892069177 6815573319906622439424 (by decide +kernel) k
    have right := sound 0 5395556257852892069177 6815573319906622439424 5395556257852892069177 6815573319906622439424 (by decide +kernel) k
    rw [show source k=(13797045081260427750229810+17428188652935605013970944*k) by dsimp [source] <;> omega,
        show shape .centre (lower k)=(5395556257852892069177+6815573319906622439424*k) by dsimp [shape,lower] <;> omega]
    exact left.trans right.symm
  · refine ⟨27,3,?_⟩
    have left := sound 27 13797045081260427750229810 17428188652935605013970944 6070000790084503577825 7667519984894950244352 (by decide +kernel) k
    have right := sound 3 16186668773558676207533 20446719959719867318272 6070000790084503577825 7667519984894950244352 (by decide +kernel) k
    rw [show source k=(13797045081260427750229810+17428188652935605013970944*k) by dsimp [source] <;> omega,
        show shape .expanded (lower k)=(16186668773558676207533+20446719959719867318272*k) by dsimp [shape,lower] <;> omega]
    exact left.trans right.symm
abbrev upper (k : ℕ) := (11800081535924274955288577+14905658850635783275020288*k)
theorem upper_contact (b : Side) (k : ℕ) : Meets (9*source k-1) (shape b (upper k)) := by
  cases b
  · refine ⟨68,44,?_⟩
    have left := sound 68 124173405731343849752068289 156853697876420445125738496 9624629487427374692 12157665459056928801 (by decide +kernel) k
    have right := sound 44 3933360511974758318429525 4968552950211927758340096 9624629487427374692 12157665459056928801 (by decide +kernel) k
    rw [show 9*source k-1=(124173405731343849752068289+156853697876420445125738496*k) by dsimp [source] <;> omega,
        show shape .contracted (upper k)=(3933360511974758318429525+4968552950211927758340096*k) by dsimp [shape,upper] <;> omega]
    exact left.trans right.symm
  · refine ⟨24,0,?_⟩
    have left := sound 24 124173405731343849752068289 156853697876420445125738496 11800081535924274955288577 14905658850635783275020288 (by decide +kernel) k
    have right := sound 0 11800081535924274955288577 14905658850635783275020288 11800081535924274955288577 14905658850635783275020288 (by decide +kernel) k
    rw [show 9*source k-1=(124173405731343849752068289+156853697876420445125738496*k) by dsimp [source] <;> omega,
        show shape .centre (upper k)=(11800081535924274955288577+14905658850635783275020288*k) by dsimp [shape,upper] <;> omega]
    exact left.trans right.symm
  · refine ⟨27,3,?_⟩
    have left := sound 27 124173405731343849752068289 156853697876420445125738496 13275091727914809324699650 16768866206965256184397824 (by decide +kernel) k
    have right := sound 3 35400244607772824865865733 44716976551907349825060864 13275091727914809324699650 16768866206965256184397824 (by decide +kernel) k
    rw [show 9*source k-1=(124173405731343849752068289+156853697876420445125738496*k) by dsimp [source] <;> omega,
        show shape .expanded (upper k)=(35400244607772824865865733+44716976551907349825060864*k) by dsimp [shape,upper] <;> omega]
    exact left.trans right.symm
private theorem compose {a b c : ℕ} (p : Meets a b) (q : Meets b c) : Meets a c := by
  obtain ⟨i,j,x⟩ := p
  obtain ⟨m,n,y⟩ := q
  refine ⟨m+i,j+n,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, x, ←y]
  rw [←Function.iterate_add_apply, ←Function.iterate_add_apply, Nat.add_comm m j]

abbrev Ticket (k : ℕ) := ∃ d : ℕ, 0<d ∧ d%9=1 ∧ stock d<2^65*source k ∧
  ∃ lo hi : Side, (Meets (shape lo (lower k)) d ∧ Meets (shape hi (upper k)) (9*d-1)) ∨
    (Meets (shape lo (lower k)) (9*d-1) ∧ Meets (shape hi (upper k)) d)

theorem witness (k : ℕ) (fund : Ticket k) : Witness (source k) := by
  obtain ⟨d,hp,hr,p,lo,hi,h⟩ := fund
  refine ⟨d,hp,hr,p,?_⟩
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact Or.inl ⟨compose (lower_contact lo k) l, compose (upper_contact hi k) r⟩
  · exact Or.inr ⟨compose (lower_contact lo k) l, compose (upper_contact hi k) r⟩

theorem original (k : ℕ) (fund : Ticket k) {P : ℕ → Prop}
    (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer k)) : ThreeLowPairRank.Q P (buyer k) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex k) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex k := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex k=source k := by dsimp [sourceIndex,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness k fund)
  rw [←hs]; exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms lower_contact
#print axioms upper_contact
#print axioms original
end CollatzConjecture.Row314EarlierClockAllSigns
