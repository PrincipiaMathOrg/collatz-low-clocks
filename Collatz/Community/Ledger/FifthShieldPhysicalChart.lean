import Collatz.Community.Ledger.FifthShieldTemplate
import Collatz.Community.Ledger.FifthRowBook

namespace CollatzConjecture.FifthShieldPhysicalChart
open FifthShieldTemplate (b d q)
open FifthRowBook (rows select)
open TriplingAffineRoute (Form value)
open EightGateMixedRow (source)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

private theorem sheets (r : Fin 9) :
    rows.find? (fun s=>(35+54*r.val)%s.old.step==s.old.first)=some FifthRowSheetB.row11 := by
  fin_cases r <;> rfl

theorem selected (z : ℕ) : select (q z)=FifthRowSheetB.row11 := by
  let r : Fin 9 := ⟨(q z%486)/54,by omega⟩
  have ph : q z%486=35+54*r.val := by dsimp [r];unfold q;omega
  unfold select
  rw [ph,sheets]
  rfl

def gate : Form := (9197650,14155776)

theorem endpoint (z : ℕ) :
    gate∈(select (q z)).endpoints ∧
    value gate (q z/(select (q z)).old.step)=b z ∧
    (select (q z)).endpoints.length=32 := by
  rw [selected]
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  change 9197650+14155776*(q z/54)=b z
  unfold b q;omega

theorem remaining_count (z : ℕ) :
    ((select (q z)).endpoints.filter (fun f => f != gate)).length=31 := by
  rw [selected]
  decide +kernel

theorem remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z : ℕ)
    (donor : P (d z) ↔ P (9*d z-1))
    (rest : ∀ f∈(select (q z)).endpoints, f≠gate →
      let n:=value f (q z/(select (q z)).old.step)
      P n ↔ P (9*n-1)) :
    P (source (q z)) ↔ P (9*source (q z)-1) := by
  apply FifthRowBook.exact_endpoints inv
  intro f mem
  by_cases eq : f=gate
  · rw [eq,(endpoint z).2.1]
    exact FifthShieldTemplate.purchase inv z donor
  exact rest _ mem eq


def period : ℕ := 5509980288

def classes : List (ℕ×ℕ) := [(38875814,102036672),(109026026,204073344),(248718950,306110016),(420905834,612220032),(146682278,306110016),(12759146,612220032),(55983014,306110016),(534279914,612220032),(1344175910,2754990144),(4271352938,5509980288)]

private def expand (p : ℕ×ℕ) := (List.range (period/p.2)).map fun i=>p.1+p.2*i

def residues : List ℕ := [38875814,140912486,242949158,344985830,447022502,549059174,651095846,753132518,855169190,957205862,1059242534,1161279206,1263315878,1365352550,1467389222,1569425894,1671462566,1773499238,1875535910,1977572582,2079609254,2181645926,2283682598,2385719270,2487755942,2589792614,2691829286,2793865958,2895902630,2997939302,3099975974,3202012646,3304049318,3406085990,3508122662,3610159334,3712196006,3814232678,3916269350,4018306022,4120342694,4222379366,4324416038,4426452710,4528489382,4630526054,4732562726,4834599398,4936636070,5038672742,5140709414,5242746086,5344782758,5446819430,109026026,313099370,517172714,721246058,925319402,1129392746,1333466090,1537539434,1741612778,1945686122,2149759466,2353832810,2557906154,2761979498,2966052842,3170126186,3374199530,3578272874,3782346218,3986419562,4190492906,4394566250,4598639594,4802712938,5006786282,5210859626,5414932970,248718950,554828966,860938982,1167048998,1473159014,1779269030,2085379046,2391489062,2697599078,3003709094,3309819110,3615929126,3922039142,4228149158,4534259174,4840369190,5146479206,5452589222,420905834,1033125866,1645345898,2257565930,2869785962,3482005994,4094226026,4706446058,5318666090,146682278,452792294,758902310,1065012326,1371122342,1677232358,1983342374,2289452390,2595562406,2901672422,3207782438,3513892454,3820002470,4126112486,4432222502,4738332518,5044442534,5350552550,12759146,624979178,1237199210,1849419242,2461639274,3073859306,3686079338,4298299370,4910519402,55983014,362093030,668203046,974313062,1280423078,1586533094,1892643110,2198753126,2504863142,2810973158,3117083174,3423193190,3729303206,4035413222,4341523238,4647633254,4953743270,5259853286,534279914,1146499946,1758719978,2370940010,2983160042,3595380074,4207600106,4819820138,5432040170,1344175910,4099166054,4271352938]

private theorem expansion : residues=classes.flatMap expand := by decide +kernel

theorem census : residues.length=165 ∧ residues.Nodup ∧
    residues.all (fun r=>decide (r<period))=true := by decide +kernel

local instance (r : ℕ) : Decidable (FifthShieldTemplate.Caller r) := by unfold FifthShieldTemplate.Caller;infer_instance
local instance (r : ℕ) : Decidable (FifthShieldTemplate.Donor r) := by unfold FifthShieldTemplate.Donor;infer_instance

private theorem ok (r : ℕ) (mem : r∈residues) : FifthShieldTemplate.Caller r ∧ FifthShieldTemplate.Donor r := by
  have table : residues.all (fun r=>decide (FifthShieldTemplate.Caller r ∧ FifthShieldTemplate.Donor r))=true := by
    unfold FifthShieldTemplate.Caller FifthShieldTemplate.Donor
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table r mem)

theorem periodic (r k : ℕ) (mem : r∈residues) :
    FifthShieldTemplate.Caller (r+period*k) ∧ FifthShieldTemplate.Donor (r+period*k) := by
  have shift (m : ℕ) (dv : m∣period) : (r+period*k)%m=r%m := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd dv,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  simpa only [FifthShieldTemplate.Caller,FifthShieldTemplate.Donor,
    shift 1594323 (by decide),shift 4782969 (by decide),shift 43046721 (by decide),
    shift 64 (by decide),shift 128 (by decide)] using ok r mem

private theorem canonical {A M : ℕ} (z : ℕ) (mem : (A,M)∈classes) (hit : z%M=A) :
    z%period∈residues := by
  have table : classes.all (fun p=>decide (0<p.2 ∧ p.1<p.2 ∧ p.2∣period))=true := by decide +kernel
  obtain ⟨pos,small,dv⟩:=of_decide_eq_true (List.all_eq_true.mp table (A,M) mem)
  have rr : z%period%M=A := by rw [Nat.mod_mod_of_dvd z dv,hit]
  have limit := Nat.mod_lt z (by decide : 0<period)
  have mult:=Nat.div_mul_cancel dv
  have j : z%period/M<period/M := (Nat.div_lt_iff_lt_mul pos).mpr (lt_of_lt_of_eq limit mult.symm)
  rw [expansion]
  apply List.mem_flatMap.mpr
  refine ⟨(A,M),mem,List.mem_map.mpr ⟨z%period/M,List.mem_range.mpr j,?_⟩⟩
  have eq:=Nat.mod_add_div (z%period) M
  rwa [rr] at eq

theorem complete (z : ℕ) : FifthShieldTemplate.Caller z ∧ FifthShieldTemplate.Donor z ↔ z%period∈residues := by
  constructor
  · rintro ⟨cp,dp⟩
    have in_cell {A M B N C : ℕ} (left : z%M=A) (right : z%N=B)
        (consistent : C%M=A ∧ C%N=B ∧ M.Coprime N ∧ C<M*N) (mem : (C,M*N)∈classes) :
        z%period∈residues := by
      have joint:= (Nat.modEq_and_modEq_iff_modEq_mul consistent.2.2.1).mp
        (show z ≡ C [MOD M] ∧ z ≡ C [MOD N] from ⟨left.trans consistent.1.symm,right.trans consistent.2.1.symm⟩)
      exact canonical z mem ((show z%(M*N)=C%(M*N) from joint).trans (Nat.mod_eq_of_lt consistent.2.2.2))
    rcases cp with x|x|x|x|x <;> rcases dp with y|y
    · exact in_cell (C:=38875814) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=109026026) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=248718950) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=420905834) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=146682278) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=12759146) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=55983014) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=534279914) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=1344175910) x y (by decide +kernel) (by decide +kernel)
    · exact in_cell (C:=4271352938) x y (by decide +kernel) (by decide +kernel)

  · intro hit
    have paid:=periodic (z%period) (z/period) hit
    rwa [Nat.mod_add_div] at paid

#print axioms census
#print axioms complete
#print axioms endpoint
#print axioms remaining
end CollatzConjecture.FifthShieldPhysicalChart
