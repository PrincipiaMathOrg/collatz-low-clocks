import Collatz.Community.Ledger.OneFamilyOwnerAnchor

namespace CollatzConjecture.OneFamilyOwnerEightyFiveUnitTable
open Function OneFamilyOwnerAnchor
open private run transport from Collatz.Community.Ledger.OneFamilyThirdOrdinarySources
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private structure Word where
  residue : ℕ
  modulus : ℕ
  base : ℕ
  stride : ℕ
  ownerClock : ℕ
  unitClock : ℕ

private def words : List Word := [
  ⟨0, 4, 9754222161830034715426417, 58149737003040059690390169, 63, 0⟩,
  ⟨14, 32, 239938089381529024085766010, 523347633027360537213511521, 66, 0⟩,
  ⟨30, 128, 376208929421406969519391328, 1570042899082081611640534563, 68, 0⟩,
  ⟨254, 512, 2342838002111287342417745110, 4710128697246244834921603689, 70, 0⟩,
  ⟨478, 512, 4403519307156519457695946724, 4710128697246244834921603689, 70, 0⟩,
  ⟨62, 1024, 864809610965918293983215590, 14130386091738734504764811067, 71, 0⟩,
  ⟨94, 1024, 1306384176332753747257115936, 14130386091738734504764811067, 71, 0⟩,
  ⟨170, 1024, 2355123769078987948782629257, 14130386091738734504764811067, 71, 0⟩,
  ⟨354, 1024, 4894177519938291805107556246, 14130386091738734504764811067, 71, 0⟩,
  ⟨510, 1024, 7046853526101614639817820432, 14130386091738734504764811067, 71, 0⟩,
  ⟨706, 1024, 9751497738973481791120460050, 14130386091738734504764811067, 71, 0⟩,
  ⟨734, 1024, 10137875483669462812735122853, 14130386091738734504764811067, 71, 0⟩,
  ⟨794, 1024, 10965827793732279287623686001, 14130386091738734504764811067, 71, 0⟩,
  ⟨894, 1024, 12345748310503640079104624582, 14130386091738734504764811067, 71, 0⟩,
  ⟨74, 2048, 1085524356718071138987644543, 29772665345556510561479766528, 72, 9⟩,
  ⟨346, 2048, 4783783878596582941789081159, 28260772183477469009529622134, 72, 1⟩,
  ⟨482, 2048, 6660475781405633618203157629, 28260772183477469009529622134, 72, 1⟩,
  ⟨574, 2048, 9398521667360338425322217627, 33494248513751074381664737344, 72, 6⟩,
  ⟨638, 2048, 8813151787568956452913421815, 28260772183477469009529622134, 72, 1⟩,
  ⟨958, 2048, 15678693263688664871884355879, 33494248513751074381664737344, 72, 6⟩,
  ⟨1022, 2048, 12544041397307539459733534191, 25120686385313305786248553008, 72, 4⟩,
  ⟨1214, 2048, 19865474327907549169592448047, 33494248513751074381664737344, 72, 6⟩,
  ⟨1282, 2048, 17699839915576519950050666275, 28260772183477469009529622134, 72, 1⟩,
  ⟨1598, 2048, 26145645924235875616154586299, 33494248513751074381664737344, 72, 6⟩,
  ⟨1886, 2048, 26034559836875539130595535303, 28260772183477469009529622134, 72, 1⟩,
  ⟨1982, 2048, 32425817520564202062716724551, 33494248513751074381664737344, 72, 6⟩,
  ⟨2046, 2048, 25104384589964192352857810695, 25120686385313305786248553008, 72, 4⟩]

/-- Pairs of residue and modulus for the cofactor in the owner parameter 85 + 128 t. -/
def phases : List (ℕ × ℕ) := words.map fun w => (w.residue, w.modulus)

private def nb (w : Word) := owner (85+128*w.residue)
private def ns (w : Word) := 86162309624498535530496*(128*w.modulus)

private def Valid (w : Word) : Prop :=
  2^w.ownerClock ∣ ns w ∧ 2^w.unitClock ∣ w.stride ∧
  shortcutStep^[w.ownerClock] (nb w) = shortcutStep^[w.unitClock] w.base ∧
  shortcutSlope w.ownerClock (nb w)*(ns w/2^w.ownerClock) =
    shortcutSlope w.unitClock w.base*(w.stride/2^w.unitClock) ∧
  0<w.base ∧ w.base%3≠0 ∧ w.stride%3=0 ∧
  2*w.base+2≤3*nb w+1 ∧ 2*w.stride≤3*ns w

private instance (w : Word) : Decidable (Valid w) := by unfold Valid; infer_instance
private theorem checked : words.all (fun w => decide (Valid w)) = true := by decide +kernel

/-- Every listed residue has a positive ternary unit strictly below the buyer at either original start. -/
theorem unit_donor {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r h t x : ℕ} (listed : (r,h)∈phases) (phase : t%h=r)
    (hit : x=owner (85+128*t) ∨ x=rowStart (85+128*t)) :
    ∃ v : ℕ, 0<v ∧ v%3≠0 ∧ v<(3*x+1)/2 ∧ (P x ↔ P v) := by
  obtain ⟨w,mem,eqPair⟩ := List.mem_map.mp listed
  change (w.residue,w.modulus)=(r,h) at eqPair
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqPair
  obtain ⟨hdN,hdV,hbase,hslope,pos,unit,sunit,cost,growth⟩ :=
    (of_decide_eq_true ((List.all_eq_true.mp checked) w mem) : Valid w)
  let j := t/w.modulus
  have split : t=w.residue+w.modulus*j := by
    rw [←phase]
    exact (Nat.mod_add_div _ _).symm
  have address : owner (85+128*t)=nb w+ns w*j := by
    calc
      owner (85+128*t)=owner (85+128*(w.residue+w.modulus*j)) := congrArg (fun z => owner (85+128*z)) split
      _ = nb w+ns w*j := by dsimp [nb,ns,owner]; ring
  let v := w.base+w.stride*j
  have meeting : shortcutStep^[w.ownerClock] (owner (85+128*t)) = shortcutStep^[w.unitClock] v := by
    rw [address]
    exact (run w.ownerClock (nb w) (ns w) _ _ j hdN hbase hslope).trans
      (run w.unitClock w.base w.stride _ _ j hdV rfl rfl).symm
  have unitV : v%3≠0 := by
    simpa [v,Nat.add_mod,Nat.mul_mod,sunit] using unit
  have margin : 2*v+2≤3*owner (85+128*t)+1 := by
    rw [address]
    calc
      2*v+2 = (2*w.base+2)+(2*w.stride)*j := by dsimp [v]; ring
      _ ≤ (3*nb w+1)+(3*ns w)*j := Nat.add_le_add cost (Nat.mul_le_mul_right j growth)
      _ = 3*(nb w+ns w*j)+1 := by ring
  have smaller : owner (85+128*t)≤x := by
    rcases hit with rfl|rfl
    · exact Nat.le_refl _
    · dsimp [owner,rowStart]; omega
  have ownerToV := transport hp w.ownerClock (owner (85+128*t))
  rw [meeting] at ownerToV
  have ownerToAnchor : P (owner (85+128*t)) ↔ P (anchor (85+128*t)) :=
    OneFamilyOwnerAnchor.labels hp (Or.inl rfl)
  refine ⟨v,?_,unitV,by omega,?_⟩
  · dsimp [v]; omega
  · exact (OneFamilyOwnerAnchor.labels hp hit).trans
      (ownerToAnchor.symm.trans (ownerToV.trans (transport hp w.unitClock v).symm))

#print axioms unit_donor
end CollatzConjecture.OneFamilyOwnerEightyFiveUnitTable
