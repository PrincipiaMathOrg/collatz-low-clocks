import Collatz.Community.Ledger.Row224OffsetCoverage19B
import Collatz.Community.Ledger.Row224SiblingDoubling

/-! A checked partial doubling at height 19, composed with the height-21 closure. -/

namespace CollatzConjecture.Row224ConditionalCover

open TriplingNineStackedThree Row224OffsetWalks Row224OffsetCoverTree
open Row224OptimizedIntervalAudit
open private Tree.sound leafCheck leafCheck_sound offsetCovered from
  Collatz.Community.Ledger.Row224OffsetCoverTree
open private hit from Collatz.Community.Ledger.Row224OffsetWalks

private def excludedLeaf (excluded : List (ℕ × ℕ)) (a s : ℕ) : Bool :=
  excluded.any (fun e => decide (e.1 ∣ s) && decide (a%e.1=e.2))

/-- Check each leaf by a paid certificate or a containing excluded cylinder
in quotient coordinates. Old codes and fresh cells use their usual checks. -/
def check (j d : ℕ) (row : Row) (tree : Tree) (excluded : List (ℕ × ℕ)) : Bool :=
  (row.fresh.all (Cell.check j) && fastSlices j d (row.root,row.grid,row.oldCodes)) &&
    tree.check (fun a s => leafCheck j d row a s || excludedLeaf excluded a s) 0 1

private theorem checkedLeaf (j d : ℕ) (row : Row) (excluded : List (ℕ × ℕ)) (a s : ℕ)
    (ok : (leafCheck j d row a s || excludedLeaf excluded a s) = true) (m : ℕ) :
    offsetCovered j d row (a+s*m) = true ∨
      ∃ e ∈ excluded, (a+s*m)%e.1=e.2 := by
  rcases Bool.or_eq_true_iff.mp ok with paid | hole
  · exact Or.inl (leafCheck_sound j d row a s paid m)
  · simp only [excludedLeaf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hole
    obtain ⟨e, mem, dvd, res⟩ := hole
    refine Or.inr ⟨e, mem, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd m),
      Nat.add_zero, Nat.mod_mod, res]

private theorem covers_or_excludes (j d : ℕ) (row : Row) (tree : Tree)
    (excluded : List (ℕ × ℕ)) (q : ℕ)
    (checked : tree.check (fun a s => leafCheck j d row a s || excludedLeaf excluded a s) 0 1 = true) :
    offsetCovered j d row q = true ∨ ∃ e ∈ excluded, q%e.1=e.2 := by
  simpa only [Nat.one_mul, Nat.zero_add] using
    (Tree.sound (P := fun i => offsetCovered j d row i = true ∨
      ∃ e ∈ excluded, i%e.1=e.2) (checkedLeaf j d row excluded) tree 0 1 checked q)

/-- Outside the excluded quotient cylinders, every cofactor in the chosen
root receives an original-rank callback. -/
theorem sound {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j d : ℕ) (row : Row) (tree : Tree) (excluded : List (ℕ × ℕ))
    (checked : check j d row tree excluded = true) (k n : ℕ)
    (height : 56+72*k=2^j*n) (root : n%(9*2^d)=row.root)
    (outside : excluded.all (fun e => decide ((n/(9*2^d))%e.1 ≠ e.2))=true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp only [check, Bool.and_eq_true, fastSlices_eq] at checked
  let D := 9*2^d
  let q := n/D
  have union := covers_or_excludes j d row tree excluded q checked.2
  have cover : offsetCovered j d row q = true := by
    rcases union with hit | ⟨e, mem, eq⟩
    · exact hit
    · have miss := of_decide_eq_true (List.all_eq_true.mp outside e mem)
      exact (miss eq).elim
  have form : row.root+D*q=n := by
    simpa only [root, q, D] using Nat.mod_add_div n D
  have project {period residue : ℕ}
      (h : hit (row.root+D*q) (D*row.grid) period residue = true) :
      n%period=residue := by
    simp only [form, hit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  simp only [offsetCovered, Bool.or_eq_true, List.any_eq_true] at cover
  rcases cover with ⟨c, mem, hit⟩ | ⟨c, mem, hit⟩
  · exact c.sound hp j (List.all_eq_true.mp checked.1.1 c mem) k n height (project hit) below
  · exact c.sound hp j (List.all_eq_true.mp checked.1.2 c mem) k n height (project hit) below

end CollatzConjecture.Row224ConditionalCover

namespace CollatzConjecture.Row224SiblingResidual

open TriplingNineStackedThree Row224OffsetWalks Row224OffsetCoverTree

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

open private row41 from Collatz.Community.Ledger.Row224OffsetCoverage19B

private def forms19Sibling0 : Array (GateForm) := #[
  ⟨-34,21,10460353203,17179869184,903158008324⟩, ⟨6,-4,64,81,5012⟩, ⟨6,-4,64,81,-1198⟩, ⟨5,-4,32,81,-437⟩,
  ⟨1,-4,2,81,-4052⟩, ⟨-37,23,94143178827,137438953472,7802004560420⟩, ⟨-39,23,94143178827,549755813888,6977370839588⟩, ⟨0,0,1,1,-576⟩,
  ⟨-20,10,59049,1048576,-132404⟩, ⟨-39,24,282429536481,549755813888,41391591020⟩, ⟨-23,14,4782969,8388608,-30647668⟩, ⟨5,-4,32,81,-4460⟩,
  ⟨5,-4,32,81,427⟩, ⟨-35,21,10460353203,34359738368,-7375058428⟩, ⟨-8,1,3,256,-1340⟩, ⟨-41,23,94143178827,2199023255552,-1268966368732⟩,
  ⟨0,0,1,1,-297⟩, ⟨4,-4,16,81,-9196⟩, ⟨6,-4,64,81,-901⟩, ⟨-35,20,3486784401,34359738368,123527354540⟩,
  ⟨-40,25,847288609443,1099511627776,19365628259140⟩, ⟨-39,23,94143178827,549755813888,2029568514596⟩, ⟨-21,13,1594323,2097152,45708164⟩, ⟨-6,-1,1,192,-4372⟩,
  ⟨-32,20,3486784401,4294967296,170771994796⟩, ⟨2,-4,4,81,-2110⟩, ⟨-35,21,10460353203,34359738368,301862586884⟩, ⟨-26,16,43046721,67108864,168767212⟩,
  ⟨-23,14,4782969,8388608,44849804⟩, ⟨4,-3,16,27,-12004⟩, ⟨5,-4,32,81,-3596⟩, ⟨3,-2,8,9,595⟩,
  ⟨-34,21,10460353203,17179869184,1057776830980⟩, ⟨-12,5,243,4096,-185084⟩, ⟨-16,10,59049,65536,4782796⟩, ⟨4,-3,16,27,-8548⟩,
  ⟨4,-4,16,81,3467⟩, ⟨3,-2,8,9,-5804⟩, ⟨6,-4,64,81,4850⟩, ⟨4,-4,16,81,-15973⟩,
  ⟨6,-4,64,81,-33733⟩, ⟨-42,25,847288609443,4398046511104,52350977092420⟩, ⟨-36,22,31381059609,68719476736,1798940958220⟩, ⟨5,-4,32,81,1291⟩,
  ⟨-1,-2,1,18,-172⟩, ⟨-36,22,31381059609,68719476736,2417416248844⟩, ⟨0,-1,1,3,2⟩, ⟨6,-4,64,81,-5356⟩]

private def forms19Sibling1 : Array (GateForm) := #[
  ⟨-13,8,6561,8192,540524⟩, ⟨5,-4,32,81,-17420⟩, ⟨1,-1,2,3,244⟩, ⟨-31,19,1162261467,2147483648,122064335588⟩,
  ⟨-15,9,19683,32768,2293316⟩, ⟨-18,9,19683,262144,6946372⟩, ⟨5,-4,32,81,-68693⟩, ⟨-4,2,9,16,1276⟩,
  ⟨6,-4,64,81,5579⟩, ⟨-11,6,729,2048,-123124⟩, ⟨-44,25,847288609443,17592186044416,105127535225668⟩, ⟨-5,3,27,32,2372⟩,
  ⟨5,-4,32,81,5179⟩, ⟨6,-4,64,81,-72613⟩, ⟨4,-4,16,81,-32524⟩, ⟨1,-2,2,9,-3557⟩,
  ⟨3,-2,8,9,-4076⟩, ⟨2,-3,4,27,-13450⟩, ⟨-11,4,81,2048,-91732⟩, ⟨3,-2,8,9,2755⟩,
  ⟨7,-5,128,243,790⟩, ⟨7,-5,128,243,-74⟩, ⟨7,-5,128,243,-2207⟩, ⟨7,-5,128,243,11644⟩,
  ⟨7,-5,128,243,1681⟩, ⟨7,-5,128,243,-1775⟩, ⟨5,-4,32,81,-18284⟩, ⟨7,-5,128,243,-1802⟩,
  ⟨5,-5,32,243,-3407⟩, ⟨4,-3,16,27,-1636⟩, ⟨-42,26,2541865828329,4398046511104,346168931254732⟩, ⟨-3,0,1,8,124⟩,
  ⟨-33,20,3486784401,8589934592,484304607404⟩, ⟨7,-5,128,243,19798⟩, ⟨6,-5,64,243,-9892⟩, ⟨7,-5,128,243,18529⟩,
  ⟨8,-6,256,729,-3550⟩, ⟨9,-6,512,729,35668⟩, ⟨7,-6,128,729,-317⟩, ⟨9,-6,512,729,42499⟩,
  ⟨8,-6,256,729,-1822⟩, ⟨9,-6,512,729,26434⟩, ⟨9,-6,512,729,28675⟩, ⟨9,-6,512,729,6562⟩,
  ⟨8,-6,256,729,20372⟩, ⟨9,-6,512,729,-5885⟩, ⟨9,-6,512,729,29890⟩, ⟨9,-6,512,729,-4157⟩]

private def forms19Sibling2 : Array (GateForm) := #[
  ⟨-16,10,59049,65536,-14091572⟩, ⟨9,-6,512,729,33940⟩, ⟨9,-6,512,729,2836⟩, ⟨9,-6,512,729,10882⟩,
  ⟨7,-6,128,729,9538⟩, ⟨9,-6,512,729,-1997⟩, ⟨9,-6,512,729,12610⟩, ⟨8,-6,256,729,-3901⟩,
  ⟨9,-6,512,729,-80702⟩, ⟨9,-6,512,729,42931⟩, ⟨-16,10,59049,65536,4192972⟩, ⟨8,-6,256,729,5954⟩,
  ⟨8,-6,256,729,-522220⟩, ⟨9,-6,512,729,45442⟩, ⟨9,-6,512,729,-3725⟩, ⟨9,-6,512,729,40339⟩,
  ⟨-51,29,68630377364883,2251799813685248,6492228958171268⟩, ⟨-10,6,729,1024,69388⟩, ⟨-8,5,243,256,-237308⟩, ⟨7,-5,128,243,60001⟩,
  ⟨4,-3,16,27,14105⟩, ⟨-16,10,59049,65536,52558540⟩, ⟨6,-4,64,81,56123⟩, ⟨7,-5,128,243,-423434⟩,
  ⟨9,-6,512,729,-1693790⟩, ⟨5,-5,32,243,-96746⟩, ⟨4,-6,16,729,-33901⟩, ⟨9,-6,512,729,-1722221⟩,
  ⟨7,-6,128,729,-249149⟩, ⟨8,-6,256,729,-298525⟩, ⟨9,-6,512,729,451171⟩, ⟨8,-6,256,729,-517981⟩,
  ⟨9,-6,512,729,202339⟩, ⟨8,-6,256,729,-774238⟩, ⟨11,-7,2048,2187,-29156⟩, ⟨10,-7,1024,2187,-34435204⟩,
  ⟨11,-7,2048,2187,155686⟩, ⟨11,-7,2048,2187,114457⟩, ⟨11,-7,2048,2187,170374⟩, ⟨10,-7,1024,2187,-16036⟩,
  ⟨10,-7,1024,2187,-11959⟩, ⟨11,-7,2048,2187,38425⟩, ⟨9,-7,512,2187,-3428⟩, ⟨11,-7,2048,2187,56137⟩,
  ⟨11,-7,2048,2187,-11876⟩, ⟨11,-7,2048,2187,120316⟩, ⟨11,-7,2048,2187,185305⟩, ⟨11,-7,2048,2187,-34583⟩]

private def forms19Sibling3 : Array (GateForm) := #[
  ⟨9,-7,512,2187,19900⟩, ⟨11,-7,2048,2187,78169⟩, ⟨11,-7,2048,2187,-39578⟩, ⟨11,-7,2048,2187,149449⟩,
  ⟨3,-3,8,27,-1412⟩, ⟨11,-7,2048,2187,-36311⟩, ⟨11,-7,2048,2187,-331556⟩, ⟨11,-7,2048,2187,39046⟩,
  ⟨11,-7,2048,2187,143401⟩, ⟨11,-7,2048,2187,65020⟩, ⟨10,-7,1024,2187,-7450⟩, ⟨9,-7,512,2187,2377⟩,
  ⟨10,-7,1024,2187,22601⟩, ⟨9,-7,512,2187,10153⟩, ⟨11,-7,2048,2187,185926⟩, ⟨10,-7,1024,2187,-8314⟩,
  ⟨11,-7,2048,2187,183145⟩, ⟨11,-7,2048,2187,274108⟩, ⟨10,-7,1024,2187,85916⟩, ⟨8,-7,256,2187,-4279⟩,
  ⟨4,-5,16,243,-29284⟩, ⟨4,-6,16,729,-31660⟩, ⟨6,-6,64,729,-125452⟩, ⟨8,-6,256,729,-437278⟩,
  ⟨12,-8,4096,6561,103796⟩, ⟨12,-8,4096,6561,231371⟩, ⟨11,-8,2048,6561,151636⟩, ⟨10,-8,1024,6561,59483⟩,
  ⟨11,-8,2048,6561,-9068⟩, ⟨12,-8,4096,6561,-74053⟩, ⟨12,-8,4096,6561,158930⟩, ⟨12,-8,4096,6561,369179⟩,
  ⟨10,-8,1024,6561,-10501⟩, ⟨12,-8,4096,6561,145403⟩, ⟨12,-8,4096,6561,269819⟩, ⟨12,-8,4096,6561,322955⟩,
  ⟨9,-8,512,6561,-9989⟩, ⟨12,-8,4096,6561,339803⟩, ⟨12,-8,4096,6561,-37900⟩, ⟨12,-8,4096,6561,526427⟩,
  ⟨11,-7,2048,2187,1088806⟩, ⟨12,-8,4096,6561,-82828⟩, ⟨6,-8,64,6561,-137845⟩, ⟨12,-8,4096,6561,-36901⟩,
  ⟨-25,15,14348907,33554432,-234549340⟩, ⟨12,-8,4096,6561,-922636⟩, ⟨12,-8,4096,6561,114002⟩, ⟨11,-8,2048,6561,-34853⟩]

private def forms19Sibling4 : Array (GateForm) := #[
  ⟨9,-8,512,6561,-92366⟩, ⟨14,-9,16384,19683,366449⟩, ⟨14,-9,16384,19683,614417⟩, ⟨13,-9,8192,19683,613105⟩,
  ⟨14,-9,16384,19683,-175306⟩, ⟨9,-7,512,2187,-93095⟩, ⟨14,-9,16384,19683,624380⟩, ⟨14,-9,16384,19683,72662⟩,
  ⟨14,-9,16384,19683,211793⟩, ⟨14,-9,16384,19683,1244273⟩, ⟨14,-9,16384,19683,958289⟩, ⟨14,-9,16384,19683,-112234⟩,
  ⟨14,-9,16384,19683,454550⟩, ⟨14,-9,16384,19683,1077089⟩, ⟨10,-9,1024,19683,-6127⟩, ⟨14,-9,16384,19683,1203233⟩,
  ⟨14,-9,16384,19683,-153220⟩, ⟨13,-9,8192,19683,469654⟩, ⟨14,-9,16384,19683,610556⟩, ⟨12,-9,4096,19683,323036⟩,
  ⟨13,-9,8192,19683,-62084⟩, ⟨14,-9,16384,19683,1063265⟩, ⟨13,-9,8192,19683,311164⟩, ⟨13,-9,8192,19683,59478262⟩,
  ⟨14,-9,16384,19683,81302⟩, ⟨14,-9,16384,19683,379841⟩, ⟨14,-9,16384,19683,946625⟩, ⟨14,-9,16384,19683,1214870⟩,
  ⟨14,-9,16384,19683,1371740⟩, ⟨13,-9,8192,19683,-120458⟩, ⟨14,-9,16384,19683,1186844⟩, ⟨13,-9,8192,19683,639889⟩,
  ⟨13,-9,8192,19683,548764⟩, ⟨14,-9,16384,19683,-301423⟩, ⟨11,-8,2048,6561,-373109⟩, ⟨12,-9,4096,19683,-44191⟩,
  ⟨-17,10,59049,131072,11926220⟩, ⟨12,-9,4096,19683,-30340⟩, ⟨-8,5,243,256,18436⟩, ⟨14,-9,16384,19683,1410998⟩,
  ⟨14,-9,16384,19683,410081⟩, ⟨14,-9,16384,19683,1007132⟩, ⟨14,-9,16384,19683,1354865⟩, ⟨15,-10,32768,59049,418483⟩,
  ⟨15,-10,32768,59049,634483⟩, ⟨14,-9,16384,19683,1147478⟩, ⟨14,-10,16384,59049,-194989⟩, ⟨15,-10,32768,59049,-206270⟩]

private def forms19Sibling5 : Array (GateForm) := #[
  ⟨12,-10,4096,59049,-31069⟩, ⟨12,-10,4096,59049,-112717⟩, ⟨15,-10,32768,59049,1584883⟩, ⟨15,-10,32768,59049,166195⟩,
  ⟨14,-10,16384,59049,367907⟩, ⟨15,-10,32768,59049,-230381⟩, ⟨15,-10,32768,59049,2137492⟩, ⟨15,-10,32768,59049,401203⟩,
  ⟨14,-10,16384,59049,-131917⟩, ⟨15,-10,32768,59049,-247148⟩, ⟨14,-10,16384,59049,-183325⟩, ⟨15,-10,32768,59049,3531988⟩,
  ⟨15,-10,32768,59049,-626174⟩, ⟨15,-10,32768,59049,1164979⟩, ⟨-41,23,94143178827,2199023255552,18522242931236⟩, ⟨17,-11,131072,177147,11997436⟩,
  ⟨12,-10,4096,59049,313748⟩, ⟨16,-11,65536,177147,2034713⟩, ⟨15,-11,32768,177147,-265319⟩, ⟨17,-11,131072,177147,-1868279⟩,
  ⟨16,-11,65536,177147,-440878714⟩, ⟨17,-11,131072,177147,8501881⟩, ⟨15,-11,32768,177147,-685223⟩, ⟨17,-11,131072,177147,2833177⟩,
  ⟨16,-11,65536,177147,-1239226⟩, ⟨12,-11,4096,177147,-27911674⟩, ⟨17,-11,131072,177147,2849593⟩, ⟨17,-11,131072,177147,5040454⟩,
  ⟨17,-11,131072,177147,-626279⟩, ⟨15,-11,32768,177147,-189287⟩, ⟨17,-11,131072,177147,-1238423⟩, ⟨14,-9,16384,19683,-555844⟩,
  ⟨15,-11,32768,177147,574489⟩, ⟨17,-11,131072,177147,11352649⟩, ⟨17,-11,131072,177147,-1249223⟩, ⟨17,-11,131072,177147,20366950⟩,
  ⟨-4,1,3,16,6772⟩]

private def forms19Sibling (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19Sibling0[index % 48]?.getD default
  | 1 => forms19Sibling1[index % 48]?.getD default
  | 2 => forms19Sibling2[index % 48]?.getD default
  | 3 => forms19Sibling3[index % 48]?.getD default
  | 4 => forms19Sibling4[index % 48]?.getD default
  | 5 => forms19Sibling5[index % 48]?.getD default
  | _ => default


private def recipes19Sibling0 : Array (Recipe) := #[
  ⟨false,[],[0,1]⟩, ⟨false,[],[2]⟩, ⟨false,[],[3,4]⟩, ⟨false,[],[0,5,6,7]⟩,
  ⟨false,[],[8,9,10,11]⟩, ⟨false,[],[12]⟩, ⟨false,[],[8,13,14]⟩, ⟨false,[],[8,9,15,16]⟩,
  ⟨false,[],[5,6,17]⟩, ⟨false,[],[18]⟩, ⟨false,[],[19,20,21,22]⟩, ⟨false,[],[3,23]⟩,
  ⟨false,[],[19,24,22]⟩, ⟨false,[],[8,13,17]⟩, ⟨false,[],[5,6,25]⟩, ⟨false,[],[26,27,28]⟩,
  ⟨false,[],[5,6,29]⟩, ⟨false,[],[8,9,28]⟩, ⟨false,[],[8,13,30]⟩, ⟨false,[],[31,32,33]⟩,
  ⟨false,[],[8,9,10]⟩, ⟨false,[],[8,13,29]⟩, ⟨false,[],[0,34,32,35]⟩, ⟨false,[],[3,36]⟩,
  ⟨false,[],[0,5,6,29]⟩, ⟨false,[],[8,9,10,16]⟩, ⟨false,[],[5,6,37]⟩, ⟨false,[],[5,6,14]⟩,
  ⟨false,[],[5,38]⟩, ⟨false,[],[0,34,32,39]⟩, ⟨false,[],[1]⟩, ⟨false,[],[0,5,6,40]⟩,
  ⟨false,[],[0,41,42,43,44]⟩, ⟨false,[],[45,1]⟩, ⟨false,[],[5,6,43,29]⟩, ⟨false,[],[3,46]⟩,
  ⟨false,[],[31,32,47]⟩, ⟨false,[],[0,48,38]⟩, ⟨false,[],[5,6,40]⟩, ⟨false,[],[8,13,40]⟩,
  ⟨false,[],[31,32,49]⟩, ⟨false,[],[0,5,6,17]⟩, ⟨false,[],[0,5,6,30]⟩, ⟨false,[],[8,13,37]⟩,
  ⟨false,[],[50]⟩, ⟨false,[],[51,52,53]⟩, ⟨false,[],[54]⟩, ⟨false,[],[8,13,23]⟩]

private def recipes19Sibling1 : Array (Recipe) := #[
  ⟨false,[],[55]⟩, ⟨false,[],[56]⟩, ⟨false,[],[45,57]⟩, ⟨false,[],[58,59]⟩,
  ⟨false,[],[60]⟩, ⟨false,[],[61]⟩, ⟨false,[],[62]⟩, ⟨false,[],[63]⟩,
  ⟨false,[],[8,13,64]⟩, ⟨false,[],[65]⟩, ⟨false,[],[66]⟩, ⟨false,[],[51,52,67]⟩,
  ⟨false,[],[68]⟩, ⟨false,[],[69]⟩, ⟨false,[],[70,44]⟩, ⟨false,[],[71]⟩,
  ⟨false,[],[72]⟩, ⟨false,[],[73,64]⟩, ⟨false,[],[73,74]⟩, ⟨false,[],[73,46]⟩,
  ⟨false,[],[75]⟩, ⟨false,[],[59]⟩, ⟨false,[],[26,27,76]⟩, ⟨false,[],[26,27,57]⟩,
  ⟨false,[],[26,27,77]⟩, ⟨false,[],[51,52]⟩, ⟨false,[],[78,79]⟩, ⟨false,[],[57]⟩,
  ⟨false,[],[80,78,79]⟩, ⟨false,[],[81]⟩, ⟨false,[],[26,27,82]⟩, ⟨false,[],[83]⟩,
  ⟨false,[],[84]⟩, ⟨false,[],[85]⟩, ⟨false,[],[86]⟩, ⟨false,[],[51,87]⟩,
  ⟨false,[],[88]⟩, ⟨false,[],[0,34,6,89]⟩, ⟨false,[],[90]⟩, ⟨false,[],[91]⟩,
  ⟨false,[],[45,92]⟩, ⟨false,[],[93]⟩, ⟨false,[],[94]⟩, ⟨false,[],[95,96]⟩,
  ⟨false,[],[31,97]⟩, ⟨false,[],[45,89]⟩, ⟨false,[],[98]⟩, ⟨false,[],[99]⟩]

private def recipes19Sibling2 : Array (Recipe) := #[
  ⟨false,[],[100]⟩, ⟨false,[],[101,46]⟩, ⟨false,[],[102]⟩, ⟨false,[],[103,104]⟩,
  ⟨false,[],[0,34,87]⟩, ⟨false,[],[0,48,105]⟩, ⟨false,[],[95,10]⟩, ⟨false,[],[0,92]⟩,
  ⟨false,[],[51,106,87]⟩, ⟨false,[],[107]⟩, ⟨false,[],[101,64]⟩, ⟨false,[],[45,48,105]⟩,
  ⟨false,[],[51,97]⟩, ⟨false,[],[103,108]⟩, ⟨false,[],[51,109]⟩, ⟨false,[],[110]⟩,
  ⟨false,[],[51,6,89]⟩, ⟨false,[],[0,111]⟩, ⟨false,[],[112,113,44]⟩, ⟨false,[],[19,24,15]⟩,
  ⟨false,[],[114]⟩, ⟨false,[],[51,52,115]⟩, ⟨false,[],[51,96]⟩, ⟨false,[],[45,65]⟩,
  ⟨false,[],[51,52,116]⟩, ⟨false,[],[51,52,117]⟩, ⟨false,[],[51,52,118]⟩, ⟨false,[],[45,119]⟩,
  ⟨false,[],[45,66]⟩, ⟨false,[],[45,120]⟩, ⟨false,[],[45,121]⟩, ⟨false,[],[45,122]⟩,
  ⟨false,[],[45,123]⟩, ⟨false,[],[45,124]⟩, ⟨false,[],[125]⟩, ⟨false,[],[51,52,126]⟩,
  ⟨false,[],[45,127]⟩, ⟨false,[],[51,52,128]⟩, ⟨false,[],[45,129]⟩, ⟨false,[],[45,61]⟩,
  ⟨false,[],[130]⟩, ⟨true,[131,132,45],[]⟩, ⟨false,[],[133]⟩, ⟨false,[],[51,134]⟩,
  ⟨false,[],[135]⟩, ⟨false,[],[136]⟩, ⟨false,[],[137,21,22]⟩, ⟨false,[],[138]⟩]

private def recipes19Sibling3 : Array (Recipe) := #[
  ⟨false,[],[139]⟩, ⟨false,[],[140]⟩, ⟨false,[],[141]⟩, ⟨false,[],[142]⟩,
  ⟨false,[],[143]⟩, ⟨false,[],[144]⟩, ⟨false,[],[145]⟩, ⟨false,[],[146]⟩,
  ⟨false,[],[147,148]⟩, ⟨false,[],[149,150]⟩, ⟨false,[],[151]⟩, ⟨false,[],[51,152]⟩,
  ⟨false,[],[19,153]⟩, ⟨false,[],[154]⟩, ⟨false,[],[155]⟩, ⟨false,[],[156]⟩,
  ⟨false,[],[157,21,22]⟩, ⟨false,[],[158]⟩, ⟨false,[],[159,96]⟩, ⟨false,[],[160]⟩,
  ⟨false,[],[161]⟩, ⟨false,[],[45,48,162]⟩, ⟨false,[],[163]⟩, ⟨false,[],[112,113,23]⟩,
  ⟨false,[],[112,113,164]⟩, ⟨false,[],[112,113,64]⟩, ⟨false,[],[112,113,165]⟩, ⟨false,[],[112,113,166]⟩,
  ⟨false,[],[112,113,167]⟩, ⟨false,[],[168]⟩, ⟨false,[],[51,6,169]⟩, ⟨false,[],[170]⟩,
  ⟨false,[],[51,6,171]⟩, ⟨false,[],[172]⟩, ⟨false,[],[173]⟩, ⟨false,[],[174]⟩,
  ⟨false,[],[175]⟩, ⟨false,[],[176]⟩, ⟨false,[],[177]⟩, ⟨false,[],[31,178]⟩,
  ⟨false,[],[45,179]⟩, ⟨false,[],[180]⟩, ⟨false,[],[31,181]⟩, ⟨false,[],[182]⟩,
  ⟨false,[],[183,184]⟩, ⟨false,[],[185,186]⟩, ⟨false,[],[187,188,189]⟩, ⟨false,[],[190]⟩]

private def recipes19Sibling4 : Array (Recipe) := #[
  ⟨false,[],[191,192]⟩, ⟨false,[],[193]⟩, ⟨false,[],[194]⟩, ⟨false,[],[45,195]⟩,
  ⟨false,[],[196,197]⟩, ⟨false,[],[198]⟩, ⟨false,[],[199]⟩, ⟨false,[],[200]⟩,
  ⟨false,[],[45,201]⟩, ⟨false,[],[202]⟩, ⟨false,[],[203]⟩, ⟨false,[],[204]⟩,
  ⟨false,[],[31,205]⟩, ⟨false,[],[206]⟩, ⟨false,[],[207]⟩, ⟨false,[],[208]⟩,
  ⟨false,[],[209]⟩, ⟨false,[],[210]⟩, ⟨false,[],[45,211]⟩, ⟨false,[],[212]⟩,
  ⟨false,[],[45,213]⟩, ⟨false,[],[214,215]⟩, ⟨false,[],[216]⟩, ⟨false,[],[217]⟩,
  ⟨false,[],[51,6,218]⟩, ⟨false,[],[219]⟩, ⟨false,[],[45,48,220]⟩, ⟨false,[],[221]⟩,
  ⟨false,[],[0,48,222]⟩, ⟨false,[],[45,223]⟩, ⟨false,[],[45,224]⟩, ⟨false,[],[225,226]⟩,
  ⟨false,[],[227]⟩, ⟨false,[],[228,55]⟩, ⟨false,[],[229]⟩, ⟨false,[],[230,231]⟩,
  ⟨false,[],[232]⟩, ⟨false,[],[51,6,233]⟩, ⟨false,[],[51,234]⟩, ⟨false,[],[235]⟩,
  ⟨false,[],[236,21,22]⟩, ⟨false,[],[0,48,237]⟩, ⟨false,[],[238]⟩, ⟨false,[],[239]⟩,
  ⟨false,[],[240]⟩, ⟨false,[],[241]⟩, ⟨false,[],[45,34,6,242]⟩, ⟨false,[],[243]⟩]

private def recipes19Sibling5 : Array (Recipe) := #[
  ⟨false,[],[244]⟩, ⟨false,[],[245]⟩, ⟨false,[],[31,246]⟩, ⟨false,[],[247]⟩,
  ⟨false,[],[248]⟩, ⟨false,[],[249]⟩, ⟨false,[],[250]⟩, ⟨false,[],[31,251]⟩,
  ⟨false,[],[252]⟩, ⟨false,[],[253,197]⟩, ⟨false,[],[254]⟩, ⟨false,[],[255]⟩,
  ⟨false,[],[0,256]⟩, ⟨false,[],[19,257]⟩, ⟨false,[],[258]⟩, ⟨false,[],[259,260]⟩,
  ⟨false,[],[45,34,261]⟩, ⟨false,[],[262]⟩, ⟨false,[],[263]⟩, ⟨false,[],[264,265]⟩,
  ⟨false,[],[266,188,23]⟩, ⟨false,[],[267]⟩, ⟨false,[],[8,268]⟩, ⟨false,[],[8,269]⟩,
  ⟨false,[],[270,271]⟩, ⟨false,[],[272]⟩, ⟨false,[],[273]⟩, ⟨false,[],[274]⟩,
  ⟨false,[],[275,276]⟩]

private def recipes19Sibling (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19Sibling0[index % 48]?.getD default
  | 1 => recipes19Sibling1[index % 48]?.getD default
  | 2 => recipes19Sibling2[index % 48]?.getD default
  | 3 => recipes19Sibling3[index % 48]?.getD default
  | 4 => recipes19Sibling4[index % 48]?.getD default
  | 5 => recipes19Sibling5[index % 48]?.getD default
  | _ => default


private def tree19Sibling1 : Tree := .three .leaf .leaf .leaf

private def tree19Sibling2 : Tree := .three tree19Sibling1 tree19Sibling1 tree19Sibling1

private def tree19Sibling3 : Tree := .two tree19Sibling1 tree19Sibling1

private def tree19Sibling4 : Tree := .two tree19Sibling1 .leaf

private def tree19Sibling5 : Tree := .two tree19Sibling3 tree19Sibling4

private def tree19Sibling6 : Tree := .three .leaf .leaf tree19Sibling5

private def tree19Sibling7 : Tree := .two .leaf tree19Sibling1

private def tree19Sibling8 : Tree := .two tree19Sibling3 tree19Sibling7

private def tree19Sibling9 : Tree := .three .leaf tree19Sibling8 .leaf

private def tree19Sibling10 : Tree := .two .leaf .leaf

private def tree19Sibling11 : Tree := .three tree19Sibling10 tree19Sibling10 .leaf

private def tree19Sibling12 : Tree := .three tree19Sibling11 tree19Sibling3 tree19Sibling11

private def tree19Sibling13 : Tree := .two .leaf tree19Sibling2

private def tree19Sibling14 : Tree := .two tree19Sibling12 tree19Sibling13

private def tree19Sibling15 : Tree := .three tree19Sibling6 tree19Sibling9 tree19Sibling14

private def tree19Sibling16 : Tree := .two .leaf tree19Sibling11

private def tree19Sibling17 : Tree := .three .leaf .leaf tree19Sibling16

private def tree19Sibling18 : Tree := .two tree19Sibling11 .leaf

private def tree19Sibling19 : Tree := .three .leaf .leaf tree19Sibling10

private def tree19Sibling20 : Tree := .two tree19Sibling19 .leaf

private def tree19Sibling21 : Tree := .three tree19Sibling18 .leaf tree19Sibling20

private def tree19Sibling22 : Tree := .three tree19Sibling10 .leaf tree19Sibling10

private def tree19Sibling23 : Tree := .two tree19Sibling22 .leaf

private def tree19Sibling24 : Tree := .two .leaf tree19Sibling3

private def tree19Sibling25 : Tree := .three .leaf tree19Sibling23 tree19Sibling24

private def tree19Sibling26 : Tree := .three tree19Sibling17 tree19Sibling21 tree19Sibling25

private def tree19Sibling27 : Tree := .three tree19Sibling18 tree19Sibling16 .leaf

private def tree19Sibling28 : Tree := .three .leaf .leaf tree19Sibling27

private def tree19Sibling29 : Tree := .three .leaf .leaf tree19Sibling24

private def tree19Sibling30 : Tree := .three tree19Sibling29 .leaf .leaf

private def tree19Sibling31 : Tree := .three tree19Sibling26 tree19Sibling28 tree19Sibling30

private def tree19Sibling32 : Tree := .two tree19Sibling31 .leaf

private def tree19Sibling33 : Tree := .two tree19Sibling32 .leaf

private def tree19Sibling34 : Tree := .two tree19Sibling15 tree19Sibling33

private def tree19Sibling35 : Tree := .three tree19Sibling1 .leaf .leaf

private def tree19Sibling36 : Tree := .three tree19Sibling35 tree19Sibling1 tree19Sibling2

private def tree19Sibling37 : Tree := .two .leaf tree19Sibling36

private def tree19Sibling38 : Tree := .two tree19Sibling10 tree19Sibling37

private def tree19Sibling39 : Tree := .two .leaf tree19Sibling38

private def tree19Sibling40 : Tree := .two tree19Sibling34 tree19Sibling39

private def tree19Sibling41 : Tree := .two tree19Sibling3 tree19Sibling10

private def tree19Sibling42 : Tree := .three tree19Sibling41 .leaf .leaf

private def tree19Sibling43 : Tree := .three tree19Sibling3 tree19Sibling11 tree19Sibling22

private def tree19Sibling44 : Tree := .two tree19Sibling10 tree19Sibling43

private def tree19Sibling45 : Tree := .three tree19Sibling42 tree19Sibling44 tree19Sibling42

private def tree19Sibling46 : Tree := .two tree19Sibling10 tree19Sibling45

private def tree19Sibling47 : Tree := .two tree19Sibling22 tree19Sibling27

private def tree19Sibling48 : Tree := .two .leaf tree19Sibling10

private def tree19Sibling49 : Tree := .two tree19Sibling10 .leaf

private def tree19Sibling50 : Tree := .three tree19Sibling48 tree19Sibling49 .leaf

private def tree19Sibling51 : Tree := .two .leaf tree19Sibling50

private def tree19Sibling52 : Tree := .three .leaf .leaf tree19Sibling49

private def tree19Sibling53 : Tree := .two .leaf tree19Sibling52

private def tree19Sibling54 : Tree := .three tree19Sibling51 .leaf tree19Sibling53

private def tree19Sibling55 : Tree := .two .leaf tree19Sibling54

private def tree19Sibling56 : Tree := .three .leaf tree19Sibling48 .leaf

private def tree19Sibling57 : Tree := .two tree19Sibling56 .leaf

private def tree19Sibling58 : Tree := .two .leaf tree19Sibling56

private def tree19Sibling59 : Tree := .three tree19Sibling57 tree19Sibling58 .leaf

private def tree19Sibling60 : Tree := .two tree19Sibling59 .leaf

private def tree19Sibling61 : Tree := .three .leaf tree19Sibling55 tree19Sibling60

private def tree19Sibling62 : Tree := .three tree19Sibling10 .leaf .leaf

private def tree19Sibling63 : Tree := .two tree19Sibling19 tree19Sibling62

private def tree19Sibling64 : Tree := .three .leaf tree19Sibling10 .leaf

private def tree19Sibling65 : Tree := .two tree19Sibling64 tree19Sibling19

private def tree19Sibling66 : Tree := .three .leaf tree19Sibling63 tree19Sibling65

private def tree19Sibling67 : Tree := .two .leaf tree19Sibling35

private def tree19Sibling68 : Tree := .three .leaf .leaf tree19Sibling1

private def tree19Sibling69 : Tree := .two .leaf tree19Sibling68

private def tree19Sibling70 : Tree := .three tree19Sibling67 .leaf tree19Sibling69

private def tree19Sibling71 : Tree := .two tree19Sibling66 tree19Sibling70

private def tree19Sibling72 : Tree := .three .leaf tree19Sibling10 tree19Sibling10

private def tree19Sibling73 : Tree := .two tree19Sibling11 tree19Sibling72

private def tree19Sibling74 : Tree := .three tree19Sibling65 tree19Sibling73 .leaf

private def tree19Sibling75 : Tree := .three .leaf tree19Sibling35 .leaf

private def tree19Sibling76 : Tree := .three .leaf .leaf tree19Sibling68

private def tree19Sibling77 : Tree := .three tree19Sibling75 .leaf tree19Sibling76

private def tree19Sibling78 : Tree := .three .leaf .leaf tree19Sibling77

private def tree19Sibling79 : Tree := .three .leaf tree19Sibling78 .leaf

private def tree19Sibling80 : Tree := .two .leaf tree19Sibling79

private def tree19Sibling81 : Tree := .three .leaf tree19Sibling1 tree19Sibling1

private def tree19Sibling82 : Tree := .three .leaf tree19Sibling81 .leaf

private def tree19Sibling83 : Tree := .three tree19Sibling82 .leaf .leaf

private def tree19Sibling84 : Tree := .three tree19Sibling83 .leaf .leaf

private def tree19Sibling85 : Tree := .three tree19Sibling84 .leaf tree19Sibling1

private def tree19Sibling86 : Tree := .two tree19Sibling85 .leaf

private def tree19Sibling87 : Tree := .three .leaf tree19Sibling80 tree19Sibling86

private def tree19Sibling88 : Tree := .two tree19Sibling74 tree19Sibling87

private def tree19Sibling89 : Tree := .three tree19Sibling71 .leaf tree19Sibling88

private def tree19Sibling90 : Tree := .two tree19Sibling61 tree19Sibling89

private def tree19Sibling91 : Tree := .two tree19Sibling47 tree19Sibling90

private def tree19Sibling92 : Tree := .three tree19Sibling91 .leaf .leaf

private def tree19Sibling93 : Tree := .three tree19Sibling22 tree19Sibling11 tree19Sibling19

private def tree19Sibling94 : Tree := .three .leaf tree19Sibling11 tree19Sibling72

private def tree19Sibling95 : Tree := .two tree19Sibling93 tree19Sibling94

private def tree19Sibling96 : Tree := .three tree19Sibling35 .leaf .leaf

private def tree19Sibling97 : Tree := .three tree19Sibling96 .leaf .leaf

private def tree19Sibling98 : Tree := .three tree19Sibling48 .leaf .leaf

private def tree19Sibling99 : Tree := .three .leaf tree19Sibling81 tree19Sibling98

private def tree19Sibling100 : Tree := .three tree19Sibling99 .leaf tree19Sibling81

private def tree19Sibling101 : Tree := .three .leaf tree19Sibling97 tree19Sibling100

private def tree19Sibling102 : Tree := .three .leaf tree19Sibling68 .leaf

private def tree19Sibling103 : Tree := .three .leaf tree19Sibling82 tree19Sibling102

private def tree19Sibling104 : Tree := .three .leaf tree19Sibling1 .leaf

private def tree19Sibling105 : Tree := .three .leaf tree19Sibling104 .leaf

private def tree19Sibling106 : Tree := .three .leaf tree19Sibling49 .leaf

private def tree19Sibling107 : Tree := .three .leaf tree19Sibling106 .leaf

private def tree19Sibling108 : Tree := .three .leaf tree19Sibling107 .leaf

private def tree19Sibling109 : Tree := .three tree19Sibling105 tree19Sibling108 .leaf

private def tree19Sibling110 : Tree := .three tree19Sibling103 .leaf tree19Sibling109

private def tree19Sibling111 : Tree := .three tree19Sibling110 .leaf tree19Sibling1

private def tree19Sibling112 : Tree := .two .leaf tree19Sibling72

private def tree19Sibling113 : Tree := .three tree19Sibling112 .leaf .leaf

private def tree19Sibling114 : Tree := .three .leaf tree19Sibling35 tree19Sibling113

private def tree19Sibling115 : Tree := .two tree19Sibling114 .leaf

private def tree19Sibling116 : Tree := .three .leaf tree19Sibling115 .leaf

private def tree19Sibling117 : Tree := .three tree19Sibling101 tree19Sibling111 tree19Sibling116

private def tree19Sibling118 : Tree := .two tree19Sibling1 tree19Sibling117

private def tree19Sibling119 : Tree := .two tree19Sibling95 tree19Sibling118

private def tree19Sibling120 : Tree := .three .leaf tree19Sibling119 .leaf

private def tree19Sibling121 : Tree := .three tree19Sibling49 .leaf tree19Sibling49

private def tree19Sibling122 : Tree := .three tree19Sibling98 tree19Sibling121 tree19Sibling50

private def tree19Sibling123 : Tree := .two tree19Sibling122 tree19Sibling1

private def tree19Sibling124 : Tree := .two tree19Sibling123 .leaf

private def tree19Sibling125 : Tree := .three .leaf .leaf tree19Sibling124

private def tree19Sibling126 : Tree := .two tree19Sibling120 tree19Sibling125

private def tree19Sibling127 : Tree := .three .leaf tree19Sibling24 .leaf

private def tree19Sibling128 : Tree := .two tree19Sibling62 tree19Sibling127

private def tree19Sibling129 : Tree := .two tree19Sibling126 tree19Sibling128

private def tree19Sibling130 : Tree := .three .leaf .leaf tree19Sibling129

private def tree19Sibling131 : Tree := .two tree19Sibling21 tree19Sibling11

private def tree19Sibling132 : Tree := .three tree19Sibling1 tree19Sibling1 .leaf

private def tree19Sibling133 : Tree := .three tree19Sibling132 .leaf .leaf

private def tree19Sibling134 : Tree := .three .leaf tree19Sibling133 .leaf

private def tree19Sibling135 : Tree := .two .leaf tree19Sibling134

private def tree19Sibling136 : Tree := .three .leaf tree19Sibling135 .leaf

private def tree19Sibling137 : Tree := .two tree19Sibling22 tree19Sibling11

private def tree19Sibling138 : Tree := .three .leaf .leaf tree19Sibling137

private def tree19Sibling139 : Tree := .two tree19Sibling136 tree19Sibling138

private def tree19Sibling140 : Tree := .two tree19Sibling62 tree19Sibling64

private def tree19Sibling141 : Tree := .three tree19Sibling137 tree19Sibling140 .leaf

private def tree19Sibling142 : Tree := .three .leaf tree19Sibling68 tree19Sibling1

private def tree19Sibling143 : Tree := .three tree19Sibling1 tree19Sibling142 .leaf

private def tree19Sibling144 : Tree := .three .leaf .leaf tree19Sibling143

private def tree19Sibling145 : Tree := .three tree19Sibling144 .leaf tree19Sibling35

private def tree19Sibling146 : Tree := .two .leaf tree19Sibling145

private def tree19Sibling147 : Tree := .three .leaf tree19Sibling96 .leaf

private def tree19Sibling148 : Tree := .three .leaf .leaf tree19Sibling147

private def tree19Sibling149 : Tree := .three .leaf .leaf tree19Sibling148

private def tree19Sibling150 : Tree := .two tree19Sibling149 .leaf

private def tree19Sibling151 : Tree := .three .leaf tree19Sibling146 tree19Sibling150

private def tree19Sibling152 : Tree := .two tree19Sibling141 tree19Sibling151

private def tree19Sibling153 : Tree := .three .leaf tree19Sibling139 tree19Sibling152

private def tree19Sibling154 : Tree := .three tree19Sibling49 .leaf .leaf

private def tree19Sibling155 : Tree := .two .leaf tree19Sibling154

private def tree19Sibling156 : Tree := .two tree19Sibling1 tree19Sibling10

private def tree19Sibling157 : Tree := .two .leaf tree19Sibling156

private def tree19Sibling158 : Tree := .three tree19Sibling155 .leaf tree19Sibling157

private def tree19Sibling159 : Tree := .two .leaf tree19Sibling158

private def tree19Sibling160 : Tree := .two .leaf tree19Sibling121

private def tree19Sibling161 : Tree := .three .leaf tree19Sibling160 .leaf

private def tree19Sibling162 : Tree := .two .leaf tree19Sibling161

private def tree19Sibling163 : Tree := .three tree19Sibling159 .leaf tree19Sibling162

private def tree19Sibling164 : Tree := .two tree19Sibling153 tree19Sibling163

private def tree19Sibling165 : Tree := .two tree19Sibling131 tree19Sibling164

private def tree19Sibling166 : Tree := .three tree19Sibling49 tree19Sibling48 .leaf

private def tree19Sibling167 : Tree := .three .leaf .leaf tree19Sibling48

private def tree19Sibling168 : Tree := .three tree19Sibling166 tree19Sibling167 tree19Sibling56

private def tree19Sibling169 : Tree := .two tree19Sibling168 tree19Sibling1

private def tree19Sibling170 : Tree := .two .leaf tree19Sibling169

private def tree19Sibling171 : Tree := .two tree19Sibling170 .leaf

private def tree19Sibling172 : Tree := .two tree19Sibling10 tree19Sibling10

private def tree19Sibling173 : Tree := .two tree19Sibling171 tree19Sibling172

private def tree19Sibling174 : Tree := .two tree19Sibling35 .leaf

private def tree19Sibling175 : Tree := .three tree19Sibling104 tree19Sibling104 .leaf

private def tree19Sibling176 : Tree := .three .leaf tree19Sibling175 tree19Sibling1

private def tree19Sibling177 : Tree := .three tree19Sibling176 tree19Sibling1 .leaf

private def tree19Sibling178 : Tree := .two .leaf tree19Sibling177

private def tree19Sibling179 : Tree := .three .leaf tree19Sibling174 tree19Sibling178

private def tree19Sibling180 : Tree := .three tree19Sibling73 .leaf tree19Sibling63

private def tree19Sibling181 : Tree := .two tree19Sibling179 tree19Sibling180

private def tree19Sibling182 : Tree := .three .leaf tree19Sibling48 tree19Sibling49

private def tree19Sibling183 : Tree := .two .leaf tree19Sibling182

private def tree19Sibling184 : Tree := .three .leaf tree19Sibling57 tree19Sibling183

private def tree19Sibling185 : Tree := .two .leaf tree19Sibling184

private def tree19Sibling186 : Tree := .two tree19Sibling181 tree19Sibling185

private def tree19Sibling187 : Tree := .two tree19Sibling23 tree19Sibling10

private def tree19Sibling188 : Tree := .two tree19Sibling186 tree19Sibling187

private def tree19Sibling189 : Tree := .three tree19Sibling173 .leaf tree19Sibling188

private def tree19Sibling190 : Tree := .two tree19Sibling10 tree19Sibling16

private def tree19Sibling191 : Tree := .three tree19Sibling190 .leaf tree19Sibling10

private def tree19Sibling192 : Tree := .two tree19Sibling191 .leaf

private def tree19Sibling193 : Tree := .three tree19Sibling165 tree19Sibling189 tree19Sibling192

private def tree19Sibling194 : Tree := .three tree19Sibling92 tree19Sibling130 tree19Sibling193

private def tree19Sibling195 : Tree := .two tree19Sibling194 .leaf

private def tree19Sibling196 : Tree := .two tree19Sibling46 tree19Sibling195

private def tree19Sibling197 : Tree := .two tree19Sibling40 tree19Sibling196

private def tree19Sibling198 : Tree := .two tree19Sibling2 tree19Sibling197

private def tree19Sibling199 : Tree := .two tree19Sibling1 tree19Sibling198

private def tree19Sibling200 : Tree := .three .leaf tree19Sibling5 .leaf

private def tree19Sibling201 : Tree := .two tree19Sibling2 .leaf

private def tree19Sibling202 : Tree := .two tree19Sibling12 tree19Sibling201

private def tree19Sibling203 : Tree := .three tree19Sibling200 tree19Sibling202 tree19Sibling9

private def tree19Sibling204 : Tree := .two .leaf tree19Sibling203

private def tree19Sibling205 : Tree := .two .leaf tree19Sibling22

private def tree19Sibling206 : Tree := .two tree19Sibling3 tree19Sibling205

private def tree19Sibling207 : Tree := .three .leaf tree19Sibling206 .leaf

private def tree19Sibling208 : Tree := .two tree19Sibling64 .leaf

private def tree19Sibling209 : Tree := .two tree19Sibling3 tree19Sibling208

private def tree19Sibling210 : Tree := .three tree19Sibling209 .leaf .leaf

private def tree19Sibling211 : Tree := .three tree19Sibling64 tree19Sibling19 tree19Sibling11

private def tree19Sibling212 : Tree := .two tree19Sibling211 .leaf

private def tree19Sibling213 : Tree := .three tree19Sibling3 tree19Sibling22 tree19Sibling72

private def tree19Sibling214 : Tree := .two tree19Sibling212 tree19Sibling213

private def tree19Sibling215 : Tree := .three tree19Sibling207 tree19Sibling210 tree19Sibling214

private def tree19Sibling216 : Tree := .two tree19Sibling215 .leaf

private def tree19Sibling217 : Tree := .two tree19Sibling204 tree19Sibling216

private def tree19Sibling218 : Tree := .two .leaf tree19Sibling217

private def tree19Sibling219 : Tree := .two tree19Sibling48 .leaf

private def tree19Sibling220 : Tree := .two tree19Sibling218 tree19Sibling219

private def tree19Sibling221 : Tree := .two tree19Sibling1 tree19Sibling220

private def tree19Sibling222 : Tree := .two tree19Sibling199 tree19Sibling221

private def tree19Sibling223 : Tree := .two .leaf tree19Sibling49

private def tree19Sibling224 : Tree := .two tree19Sibling4 tree19Sibling223

private def tree19Sibling225 : Tree := .two tree19Sibling224 tree19Sibling1

private def tree19Sibling226 : Tree := .two tree19Sibling4 tree19Sibling1

private def tree19Sibling227 : Tree := .two tree19Sibling1 tree19Sibling226

private def tree19Sibling228 : Tree := .two tree19Sibling227 tree19Sibling1

private def tree19Sibling229 : Tree := .two tree19Sibling1 tree19Sibling228

private def tree19Sibling230 : Tree := .two tree19Sibling225 tree19Sibling229

private def tree19Sibling231 : Tree := .three tree19Sibling222 tree19Sibling230 .leaf

private def fresh19Sibling0 : List Cell := [(8,4,114,0),(8,4,138,1),(8,4,273,2),(8,4,321,3),(8,4,402,4),(8,4,522,5),(8,4,657,6),(8,4,705,1),(8,4,738,7),(8,4,786,1),(8,4,897,8),(8,4,906,9),(8,4,1041,10),(8,4,1089,5),(8,4,1170,5),(8,4,1434,1),(8,4,1473,9),(8,4,1554,9),(8,4,1650,11),(8,4,1818,5),(8,4,2001,1),(8,4,2058,12),(8,4,2193,13),(8,4,2202,9),(8,4,2274,7),(8,4,2433,14),(8,4,2625,0),(8,4,2706,0),(8,4,2769,9),(8,4,2898,15),(8,4,3201,16),(8,4,3210,17),(8,4,3594,2),(8,4,3729,18),(8,4,3777,19),(8,4,3858,20),(8,4,3978,17),(8,4,4113,10),(8,4,4161,2),(8,4,4242,11),(8,4,4362,12),(8,4,4497,21),(8,4,4545,22),(8,4,4578,7),(8,4,4626,20),(8,4,4890,23),(8,4,4929,24),(8,4,5010,25)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling0_checked : fresh19Sibling0.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling1 : List Cell := [(8,4,5505,26),(8,4,5514,17),(8,4,5970,1),(8,4,6081,19),(8,4,6162,20),(8,4,6273,27),(8,4,6618,1),(8,4,6738,9),(8,4,6801,28),(8,4,6882,7),(8,4,7002,5),(8,4,7050,17),(8,4,7185,1),(8,4,7386,9),(8,4,7434,12),(8,4,7569,5),(8,4,7617,29),(8,4,7650,5),(8,4,7698,20),(8,4,7809,30),(8,4,7818,17),(8,4,7953,9),(8,4,8001,31),(8,4,8082,25),(8,4,8385,32),(8,4,8466,20),(8,4,8538,33),(8,4,8562,1),(8,4,9042,15),(8,4,9105,30),(8,4,9186,0),(8,4,9330,9),(8,4,9345,27),(8,4,9681,34),(8,4,9810,15),(8,4,10074,35),(8,4,10113,16),(8,4,10122,17),(8,4,10257,10),(8,4,10506,1),(8,4,10641,2),(8,4,10689,36),(8,4,10770,37),(8,4,10890,5),(8,4,11025,10),(8,4,11073,1),(8,4,11154,1),(8,4,11274,9)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling1_checked : fresh19Sibling1.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling2 : List Cell := [(8,4,11346,15),(8,4,11409,21),(8,4,11418,37),(8,4,11457,5),(8,4,11490,7),(8,4,11538,5),(8,4,11802,1),(8,4,11841,9),(8,4,11922,9),(8,4,12186,5),(8,4,12426,17),(8,4,12561,10),(8,4,12570,9),(8,4,12753,5),(8,4,12882,15),(8,4,12993,0),(8,4,13074,0),(8,4,13185,38),(8,4,13578,12),(8,4,13650,15),(8,4,13962,2),(8,4,14097,10),(8,4,14145,3),(8,4,14226,25),(8,4,14289,30),(8,4,14346,12),(8,4,14481,39),(8,4,14529,2),(8,4,14562,7),(8,4,14610,35),(8,4,14730,17),(8,4,14865,10),(8,4,14913,3),(8,4,14994,25),(8,4,15258,23),(8,4,15297,40),(8,4,15378,20),(8,4,15825,2),(8,4,15882,12),(8,4,15954,15),(8,4,16257,1),(8,4,16449,41),(8,4,16530,25),(8,4,16722,5),(8,4,16986,1),(8,4,17025,16),(8,4,17169,10),(8,4,17370,5)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling2_checked : fresh19Sibling2.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling3 : List Cell := [(8,4,17418,12),(8,4,17553,1),(8,4,17754,9),(8,4,17802,17),(8,4,17937,5),(8,4,17985,42),(8,4,18066,25),(8,4,18186,12),(8,4,18258,0),(8,4,18321,9),(8,4,18369,22),(8,4,18402,9),(8,4,18450,20),(8,4,18753,24),(8,4,18834,25),(8,4,18906,0),(8,4,19314,5),(8,4,19329,26),(8,4,19473,30),(8,4,19794,35),(8,4,20097,27),(8,4,20442,35),(8,4,20490,12),(8,4,20562,15),(8,4,20625,43),(8,4,20706,7),(9,4,90,44),(9,4,1050,45),(9,4,1626,44),(9,4,3162,44),(9,4,3930,46),(9,4,5073,47),(9,4,5658,45),(9,4,5841,48),(9,4,6234,49),(9,4,7377,48),(9,4,8730,45),(9,4,8913,48),(9,4,10458,50),(9,4,10842,44),(9,4,11985,48),(9,4,11994,50),(9,4,12402,51),(9,4,13530,50),(9,4,13914,44),(9,4,13938,51),(9,4,14874,45),(9,4,15474,51)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling3_checked : fresh19Sibling3.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling4 : List Cell := [(9,4,16593,52),(9,4,16602,50),(9,4,18546,51),(9,4,19482,45),(9,4,19665,48),(9,4,20058,44),(9,4,20826,53),(9,4,21210,50),(9,4,22362,54),(9,4,23154,51),(9,4,23898,55),(9,4,24282,50),(9,4,24666,44),(9,4,25809,48),(9,4,26226,51),(9,4,26577,56),(9,4,26970,57),(9,4,28113,47),(9,4,29649,18),(9,4,30426,50),(9,4,31578,58),(9,4,32370,51),(9,4,32721,47),(9,4,34650,58),(9,4,35034,50),(9,4,36378,45),(9,4,36978,51),(9,4,37329,21),(9,4,37338,37),(9,4,39450,59),(9,4,40401,39),(9,4,40794,57),(9,5,4506,60),(9,5,5274,61),(9,5,9114,62),(9,5,14298,63),(9,5,16242,63),(9,5,29850,63),(9,5,35610,60),(9,5,36762,64),(9,5,39834,65),(9,5,40218,62),(9,5,51162,60),(9,5,53106,60),(9,5,55770,62),(9,5,57714,62),(9,5,66714,60),(9,5,67482,61)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling4_checked : fresh19Sibling4.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling5 : List Cell := [(9,5,67866,64),(9,5,70938,65),(9,5,71322,62),(9,5,83418,64),(9,5,85362,64),(9,5,86490,66),(9,5,88434,67),(9,5,92058,63),(9,5,98586,61),(9,5,98970,64),(9,5,102042,67),(9,5,114138,61),(9,5,115674,68),(9,5,116082,61),(9,5,117618,68),(9,5,123162,63),(10,5,474,69),(10,5,2418,70),(10,5,3546,69),(10,5,5490,71),(10,5,9690,69),(10,5,11634,72),(10,5,26010,73),(10,5,26394,74),(10,5,29082,73),(10,5,29466,74),(10,5,31194,69),(10,5,32730,75),(10,5,33138,71),(10,5,34266,69),(10,5,34674,76),(10,5,36210,71),(10,5,39282,72),(10,5,41946,75),(10,5,43890,76),(10,5,45018,75),(10,5,46962,76),(10,5,49818,77),(10,5,50586,73),(10,5,57114,74),(10,5,60186,74),(10,5,63258,74),(10,5,72666,75),(10,5,74202,69),(10,5,74610,76),(10,5,75738,75),(10,5,76146,71),(10,5,77682,76)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling5_checked : fresh19Sibling5.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling6 : List Cell := [(10,5,78234,73),(10,5,80754,76),(10,5,81306,73),(10,5,81690,74),(10,5,87450,73),(10,5,92634,69),(10,5,94578,72),(10,5,97242,75),(10,5,99186,76),(10,5,108954,73),(10,5,109338,74),(10,5,112026,73),(10,5,112410,74),(10,5,117210,69),(10,5,118554,74),(10,5,119154,71),(10,5,122226,72),(10,5,124890,75),(10,5,126834,76),(10,5,127962,75),(10,5,129906,76),(10,5,134106,75),(10,5,136050,76),(10,5,140058,74),(10,5,143130,74),(10,5,146202,74),(10,5,155610,75),(10,5,157146,69),(10,5,157554,76),(10,5,158682,75),(10,5,159090,78),(10,5,160626,76),(10,5,163698,79),(10,5,166362,69),(10,5,168306,71),(10,5,169434,69),(10,5,170394,73),(10,5,171378,71),(10,5,194970,73),(10,5,197082,69),(10,5,198618,75),(10,5,199026,71),(10,5,200154,69),(10,5,200562,76),(10,5,201498,74),(10,5,202098,71),(10,5,205170,72),(10,5,217050,75)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling6_checked : fresh19Sibling6.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling7 : List Cell := [(10,5,218994,76),(10,5,221658,69),(10,5,223602,71),(10,5,226074,74),(10,5,229146,74),(10,5,241626,75),(10,5,243570,76),(10,5,244122,73),(10,5,246642,76),(10,5,247194,73),(10,6,15642,80),(10,6,19098,81),(10,6,46746,82),(10,6,70554,83),(10,6,77082,84),(10,6,88218,85),(10,6,104730,86),(10,6,108186,87),(10,6,119706,88),(10,6,143514,89),(10,6,149658,90),(10,6,174234,91),(10,6,175002,92),(10,6,181530,93),(10,6,181914,94),(10,6,184986,95),(10,6,187674,96),(10,6,205722,81),(10,6,212634,97),(10,6,215706,98),(10,6,233370,82),(10,6,236442,99),(10,6,236826,89),(10,6,242970,90),(10,6,257178,100),(10,6,264858,101),(10,6,267546,102),(10,6,294810,87),(10,6,295578,80),(10,6,306330,103),(10,6,350490,104),(10,6,353562,105),(10,6,357018,84),(10,6,361626,92),(10,6,368538,94),(10,6,371610,95),(10,6,392346,81),(10,6,399258,106)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling7_checked : fresh19Sibling7.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling8 : List Cell := [(10,6,399642,103),(10,6,402330,98),(10,6,419994,82),(10,6,423066,99),(10,6,451482,107),(10,6,454938,108),(10,6,461466,85),(10,6,481434,87),(10,6,482202,80),(10,6,485658,81),(10,6,513306,82),(10,6,516378,109),(10,6,516762,89),(10,6,519450,110),(10,6,522906,90),(10,6,543642,84),(10,6,555162,111),(10,6,558234,95),(10,6,574746,87),(10,6,585882,97),(10,6,588954,98),(10,6,630426,100),(10,6,638106,101),(10,6,648090,112),(10,6,648474,94),(10,6,651546,95),(10,6,668826,80),(10,6,679194,106),(10,6,679578,103),(10,6,682266,98),(10,6,685338,113),(10,6,703386,89),(10,6,709530,90),(10,6,730266,84),(10,6,734106,91),(10,6,734874,92),(12,5,482586,114),(12,5,980250,115),(11,6,8346,116),(11,6,16026,117),(11,6,18714,118),(11,6,25242,119),(11,6,57498,116),(11,6,60570,69),(11,6,91290,69),(11,6,112794,116),(11,6,132762,120),(11,6,140442,69)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling8_checked : fresh19Sibling8.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling9 : List Cell := [(11,6,153882,118),(11,6,171162,69),(11,6,184602,118),(11,6,232602,69),(11,6,233754,118),(11,6,237210,121),(11,6,264474,118),(11,6,267930,121),(11,6,270618,118),(11,6,274074,122),(11,6,309402,116),(11,6,325914,118),(11,6,337050,69),(11,6,340122,116),(11,6,381594,123),(11,6,389274,116),(11,6,398490,69),(11,6,430362,118),(11,6,430746,124),(11,6,433818,121),(11,6,436506,118),(11,6,464538,120),(11,6,486042,125),(11,6,491802,118),(11,6,506010,116),(11,6,513690,117),(11,6,544410,121),(11,6,602394,118),(11,6,605850,122),(11,6,610458,116),(11,6,641178,116),(11,6,647322,116),(11,6,671898,116),(11,6,682650,124),(11,6,710298,121),(11,6,713370,126),(11,6,731418,118),(11,6,754842,69),(11,6,762522,127),(11,6,768282,118),(11,6,771738,122),(11,6,803994,69),(11,6,807066,116),(11,6,837786,116),(11,6,848154,118),(11,6,859290,69),(11,6,879258,123),(11,6,886938,116)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling9_checked : fresh19Sibling9.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling10 : List Cell := [(11,6,897306,118),(11,6,917658,116),(11,6,952602,118),(11,6,979098,116),(11,6,983706,128),(11,6,1014426,129),(11,6,1020570,119),(11,6,1055898,69),(11,6,1083546,116),(11,6,1086618,69),(11,6,1128090,120),(11,6,1135770,69),(11,6,1144986,130),(11,6,1149210,118),(11,6,1177242,131),(11,6,1179930,118),(11,6,1180314,132),(11,6,1211034,126),(11,6,1229082,118),(11,6,1231770,77),(11,6,1232538,133),(11,6,1252506,69),(11,6,1260186,134),(11,6,1290906,135),(11,6,1345818,118),(11,6,1352346,119),(11,6,1356954,69),(11,6,1387674,69),(11,6,1393818,69),(11,6,1418394,69),(11,6,1429146,121),(11,6,1450266,118),(11,6,1456794,135),(11,6,1459866,120),(11,6,1480986,118),(11,6,1487130,118),(10,7,45978,136),(10,7,202650,137),(10,7,211866,138),(10,7,454554,139),(10,7,460698,140),(10,7,485274,141),(10,7,620442,142),(10,7,651162,143),(10,7,792474,144),(10,7,869274,145),(10,7,896922,146),(10,7,899994,147)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling10_checked : fresh19Sibling10.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling11 : List Cell := [(10,7,949146,148),(10,7,1065882,149),(10,7,1170330,150),(10,7,1201050,151),(10,7,1207194,152),(10,7,1314714,153),(10,7,1363866,154),(10,7,1366938,155),(10,7,1397658,156),(10,7,1446810,157),(10,7,1477530,158),(10,7,1538970,159),(10,7,1615770,160),(10,7,1643418,161),(10,7,1812378,162),(10,7,1916826,163),(10,7,1953690,164),(10,7,2113434,165),(10,7,2224026,166),(12,6,21786,115),(12,6,101658,167),(12,6,150810,168),(12,6,206106,115),(12,6,402714,115),(12,6,433434,167),(12,6,599322,115),(12,6,703770,167),(12,6,734490,115),(12,6,740634,167),(12,6,765210,167),(12,6,900378,169),(12,6,931098,115),(12,6,1010970,170),(12,6,1017114,115),(12,6,1072410,167),(12,6,1176858,115),(12,6,1183002,167),(12,6,1238298,115),(12,6,1348890,115),(12,6,1514778,167),(12,6,1594650,115),(12,6,1643802,115),(12,6,1699098,167),(12,6,1895706,169),(12,6,1926426,115),(12,6,2092314,167),(12,6,2196762,115),(12,6,2227482,169)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling11_checked : fresh19Sibling11.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling12 : List Cell := [(12,6,2233626,115),(12,6,2258202,115),(12,6,2393370,115),(12,6,2424090,171),(12,6,2503962,115),(12,6,2510106,172),(12,6,2565402,115),(12,6,2669850,169),(12,6,2675994,115),(12,6,2731290,167),(12,6,2841882,167),(10,8,153498,173),(10,8,568218,174),(10,8,1704858,175),(10,8,2061210,176),(10,8,2110362,177),(10,8,2362266,178),(10,8,3944346,179),(10,8,4187034,180),(10,8,4798362,181),(10,8,4902810,182),(10,8,5179290,183),(10,8,5437338,184),(10,8,6125466,185),(10,8,6174618,186),(10,8,6183834,187),(10,8,6589338,188),(11,8,6457242,189),(11,8,7950234,190),(11,8,10936218,191),(11,8,12429210,192),(10,9,122778,193),(10,9,423834,194),(10,9,958362,195),(10,9,1646490,196),(10,9,1695642,197),(10,9,1947546,198),(10,9,2392986,199),(10,9,2663322,200),(10,9,2807706,201),(10,9,3197850,202),(10,9,3885978,203),(10,9,3935130,204),(10,9,4300698,205),(10,9,7037850,206),(10,9,7142298,207),(10,9,8414106,208),(10,9,11019162,209)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling12_checked : fresh19Sibling12.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling13 : List Cell := [(10,9,11068314,210),(10,9,13144986,211),(10,9,13258650,212),(10,9,13559706,213),(10,9,13756314,214),(10,9,14395290,215),(10,9,15083418,216),(10,9,15132570,217),(10,9,15384474,218),(10,9,15829914,219),(10,9,16634778,220),(10,9,17737626,221),(10,9,18069402,222),(10,9,18484122,223),(10,9,19977114,224),(12,8,3471258,225),(11,9,1978266,226),(11,9,5047194,227),(11,9,15415194,228),(11,9,16908186,229),(11,9,28852122,230),(10,10,319386,231),(10,10,6841242,232),(10,10,7676826,233),(10,10,8364954,234),(10,10,9111450,235),(10,10,9526170,236),(10,10,10604442,237),(10,10,11350938,238),(10,10,17372058,239),(10,10,19863450,240),(10,10,24505242,241),(10,10,27832218,242),(10,10,28821402,243),(10,10,30071706,244),(10,10,30808986,245),(10,10,36400026,246),(10,10,37527450,247),(10,10,47987610,233),(10,10,48675738,248),(10,10,50915226,249),(12,9,65513370,250),(13,9,43782042,116),(13,9,70655898,44),(13,9,124403610,44),(13,9,151277466,116),(10,11,8666010,251),(10,11,29266842,252)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling13_checked : fresh19Sibling13.all (Cell.check 19)=true := by decide +kernel

private def fresh19Sibling14 : List Cell := [(10,11,30759834,253),(10,11,49422234,254),(10,11,51661722,255),(10,11,87462810,256),(10,11,88986522,257),(10,11,89733018,252),(10,11,107618202,258),(10,11,109888410,259),(10,11,111430554,260),(10,11,112127898,261),(10,11,125282202,262),(10,11,129598362,263),(10,11,150199194,264),(10,11,151692186,265),(10,11,171896730,266),(10,11,181106586,267),(11,11,272624538,268),(12,11,454023066,250)].map (decode forms19Sibling recipes19Sibling 19 23 36418357)

private theorem fresh19Sibling14_checked : fresh19Sibling14.all (Cell.check 19)=true := by decide +kernel

private def tree19Sibling : Tree := tree19Sibling231

def holes19Sibling : List (ℕ × ℕ) := [(746496, 672666), (2239488, 150426), (2239488, 617370), (2239488, 731034), (2239488, 2144154), (2239488, 2193306), (6718464, 700314), (6718464, 2558874), (6718464, 2939802), (6718464, 4601754), (20155392, 4632474), (20155392, 6426522), (20155392, 6540186), (20155392, 9381786), (20155392, 11765658), (20155392, 13860762), (20155392, 16100250), (20155392, 17322906), (20155392, 17786778), (60466176, 9916314), (60466176, 10653594), (60466176, 16244634), (60466176, 20474778), (60466176, 29681562), (60466176, 31506330), (60466176, 40018842), (60466176, 40630170), (60466176, 44660634), (60466176, 48976794), (60466176, 49836954), (60466176, 50227098), (60466176, 56555418), (60466176, 57682842), (80621568, 25202586), (181398528, 4349850), (181398528, 26996634), (181398528, 28520346), (181398528, 47152026), (181398528, 50964378), (181398528, 60174234), (181398528, 64816026), (181398528, 69132186), (181398528, 120640410), (181398528, 147928986), (181398528, 149452698), (181398528, 168084378), (181398528, 170354586), (181398528, 172594074), (725594112, 91226010)]

private def row19Sibling : Row :=
  ⟨36418357, 1451188224, true, [36280,19955,74376,128797,3633,330152,221315,384574,3599012,551492,116132,2728292,1422212,11804,501585,66225,229484,447164,283905],
    row41.fresh ++ fresh19Sibling0 ++ fresh19Sibling1 ++ fresh19Sibling2 ++ fresh19Sibling3 ++ fresh19Sibling4 ++ fresh19Sibling5 ++ fresh19Sibling6 ++ fresh19Sibling7 ++ fresh19Sibling8 ++ fresh19Sibling9 ++ fresh19Sibling10 ++ fresh19Sibling11 ++ fresh19Sibling12 ++ fresh19Sibling13 ++ fresh19Sibling14⟩

private theorem priorFreshChecked : row41.fresh.all (Cell.check 19)=true := by
  decide +kernel

private theorem freshChecked : row19Sibling.fresh.all (Cell.check 19)=true := by
  simp only [row19Sibling, List.all_append, priorFreshChecked, fresh19Sibling0_checked, fresh19Sibling1_checked, fresh19Sibling2_checked, fresh19Sibling3_checked, fresh19Sibling4_checked, fresh19Sibling5_checked, fresh19Sibling6_checked, fresh19Sibling7_checked, fresh19Sibling8_checked, fresh19Sibling9_checked, fresh19Sibling10_checked, fresh19Sibling11_checked, fresh19Sibling12_checked, fresh19Sibling13_checked, fresh19Sibling14_checked, Bool.and_self]


private theorem checked : Row224ConditionalCover.check 19 23 row19Sibling tree19Sibling
    holes19Sibling = true := by
  unfold Row224ConditionalCover.check
  simp only [freshChecked, Bool.true_and]
  decide +kernel

theorem callback19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k=2^19*n) (cofactor : n%75497472=36418357)
    (outside : holes19Sibling.all (fun h => decide ((n/75497472)%h.1 ≠ h.2))=true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  Row224ConditionalCover.sound hp 19 23 row19Sibling tree19Sibling holes19Sibling
    checked k n height cofactor outside below

#print axioms callback19

open Function

abbrev Outside (q : ℕ) : Bool := holes19Sibling.all (fun h => decide (q % h.1 ≠ h.2))

/-- On the common grid each hole represents its grid size divided by its period.
Distinct holes are disjoint by reduction modulo the gcd of their periods. -/
theorem hole_census :
    holes19Sibling.length = 49 ∧
    holes19Sibling.all (fun h => decide (0 < h.1 ∧ h.2 < h.1 ∧ h.1 ∣ 1451188224)) = true ∧
    holes19Sibling.Pairwise (fun a b => a.2 % Nat.gcd a.1 b.1 ≠ b.2 % Nat.gcd a.1 b.1) ∧
    (holes19Sibling.map (fun h => 1451188224 / h.1)).sum = 7164 := by decide +kernel

theorem outside_of_mod32 {q : ℕ} (phase : q % 32 ≠ 26) : Outside q = true := by
  have all : holes19Sibling.all (fun h => decide (32 ∣ h.1 ∧ h.2 % 32 = 26)) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro h mem
  obtain ⟨divides, residue⟩ := of_decide_eq_true (List.all_eq_true.mp all h mem)
  apply decide_eq_true
  intro hit
  apply phase
  rwa [← Nat.mod_mod_of_dvd q divides, hit]

/-- The attempted double at height 19. The remaining test only applies to
the single newly treated fine root. -/
theorem projected19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k=2^19*n) (cofactor : n % 18874368=17543989)
    (safe : n % 75497472 = 36418357 → Outside (n / 75497472) = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  have odd : n % 2 = 1 := by omega
  have cases : n % 37748736 = 17543989 ∨ n % 75497472 = 36418357 ∨
      n % 75497472 = 74167093 := by omega
  rcases cases with prior | fresh | prior
  · exact Row224CoarseFamilies.callback19_17543989 hp k n height odd prior below
  · exact callback19 hp k n height fresh (safe fresh) below
  · exact Row224CoarseFamilies.callback19 hp k n 75497472 74167093 height odd
      (dvd_refl _) prior (by decide +kernel) below

theorem progression19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k t : ℕ) (height : 56+72*k=2^19*(17543989+18874368*t)) (phase : t%128 ≠ 105)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  projected19 hp k _ height (by omega) (fun _ => outside_of_mod32 (by omega)) below

def Paid19 (b : ℕ) : Prop :=
  let n := (56+72*(b/288))/2^19
  Row224NewWholeClassIntegration.Selected 19 18874368 [17543989] b ∧
    (n % 75497472 = 36418357 → Outside (n/75497472) = true)

instance (b : ℕ) : Decidable (Paid19 b) := by unfold Paid19; infer_instance

def Remaining (extra : List ℕ) (b : ℕ) : Prop :=
  Row224SiblingDoubling.Remaining extra b ∧ ¬Paid19 b

instance (extra : List ℕ) (b : ℕ) : Decidable (Remaining extra b) := by
  unfold Remaining
  infer_instance

theorem strict19 : Row224SiblingDoubling.Remaining [] 14326045526196244 ∧
    Paid19 14326045526196244 := by decide +kernel

/-- A physical parent in the requested progression still belongs to the new residual. -/
theorem live19 : Remaining [] 23816975976086110228 ∧
    23816975976086110228 = 20 + 2^21 * (36418357 + 75497472*150426) ∧
    23816975976086110228 % 729 = 703 := by decide +kernel

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  apply Row224SiblingDoubling.collatz_of_remaining extra
  intro b prior below
  by_cases hit : Paid19 b
  · obtain ⟨⟨row, fac, _, root⟩, safe⟩ := hit
    have form := Nat.mod_add_div b 288
    rw [row] at form
    have height := Nat.mod_add_div (56+72*(b/288)) (2^19)
    rw [fac, Nat.zero_add] at height
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
    have pay := projected19 hp (b/288) _ height.symm (List.mem_singleton.mp root) safe
    rw [form] at pay
    exact pay below
  · exact cb b ⟨prior, hit⟩ below

#print axioms hole_census
#print axioms progression19
#print axioms live19
#print axioms collatz_of_remaining

end CollatzConjecture.Row224SiblingResidual
