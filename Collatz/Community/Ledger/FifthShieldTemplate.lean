import Collatz.Community.Ledger.FifthShieldNovelty
namespace CollatzConjecture.FifthShieldTemplate
open Function
open RebookedCrossedCuts (separated excludes)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
def q (z : ℕ) := 32344685+56623104*z
def b (z : ℕ) := 8478965127250+14843406974976*z
def d (z : ℕ) := 14163539986+24794911296*z
def h (z : ℕ) := 29440851136+51539607552*z

theorem lower (z : ℕ) : shortcutStep^[33] (b z)=9*d z-1 := by
  have eq : b z=8478965127250+2^33*(1728*z) := by unfold b;omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[33] 8478965127250=127471859873 by decide +kernel,
    show shortcutSlope 33 8478965127250=129140163 by decide +kernel]
  unfold d;omega

theorem upper (z : ℕ) : shortcutStep^[33] (9*b z-1)=d z := by
  have eq : 9*b z-1=76310686145249+2^33*(15552*z) := by unfold b;omega
  rw [eq,shortcutIterate_add_pow,
    show shortcutStep^[33] 76310686145249=14163539986 by decide +kernel,
    show shortcutSlope 33 76310686145249=1594323 by decide +kernel]
  unfold d;omega

theorem source (z : ℕ) : b z=82+288*h z ∧ h z%2=0 ∧ h z%32768≠20871 ∧
    b z%576=82 ∧ d z%576=82 ∧ 0<d z ∧ d z%9=1 ∧ 598*d z<b z ∧ b z<599*d z := by
  unfold b d h;omega

theorem purchase {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z : ℕ)
    (donor : P (d z) ↔ P (9*d z-1)) : P (b z) ↔ P (9*b z-1) := by
  have lo:=OriginalGate54Contacts.labels inv 33 (b z)
  have hi:=OriginalGate54Contacts.labels inv 33 (9*b z-1)
  rw [lower] at lo;rw [upper] at hi
  exact lo.trans (donor.symm.trans hi.symm)
def Caller (z : ℕ) : Prop := z%1594323=612062 ∨ z%4782969=4562 ∨ z%4782969=3193208 ∨ z%4782969=3370355 ∨ z%43046721=9727559
def Donor (z : ℕ) : Prop := z%64=38 ∨ z%128=106
def cell : Fin 5 → ℕ×ℕ := ![(612062,1594323),(4562,4782969),(3193208,4782969),(3370355,4782969),(9727559,43046721)]
theorem covered {z : ℕ} (yes : Caller z) : ∃ i : Fin 5, ∃ t,z=(cell i).1+(cell i).2*t := by
  rcases yes with p|p|p|p|p
  · exact ⟨0,z/1594323,show z=612062+1594323*(z/1594323) by omega⟩
  · exact ⟨1,z/4782969,show z=4562+4782969*(z/4782969) by omega⟩
  · exact ⟨2,z/4782969,show z=3193208+4782969*(z/4782969) by omega⟩
  · exact ⟨3,z/4782969,show z=3370355+4782969*(z/4782969) by omega⟩
  · exact ⟨4,z/43046721,show z=9727559+43046721*(z/43046721) by omega⟩

private theorem mb : ∀ i : Fin 5, RebookedCrossedCuts.oldOne.all (fun p=>
    decide (separated (h (cell i).1) (51539607552*(cell i).2) p.1 p.2))=true := by decide +kernel

theorem old_clear {z A M : ℕ} (caller : Caller z) (mem : (A,M)∈RebookedCrossedCuts.oldOne) :
    h z%M≠A%M := by
  obtain ⟨i,t,eq⟩:=covered caller
  have off:=excludes (of_decide_eq_true (List.all_eq_true.mp (mb i) (A,M) mem)) t
  rw [eq]
  rw [show h ((cell i).1+(cell i).2*t)=h (cell i).1+51539607552*(cell i).2*t by unfold h;ring]
  exact off

theorem original_chart (t : ℕ) : let z:=38875814+102036672*t
    b z=FifthShieldContacts.b t ∧ d z=FifthShieldContacts.d t ∧ q z=FifthShieldContacts.q t ∧
    Caller z ∧ Donor z := by
  dsimp;unfold b d q FifthShieldContacts.b FifthShieldContacts.d FifthShieldContacts.q Caller Donor
  omega
private theorem ab : ∀ i : Fin 36, separated 8478965127250 14843406974976 (Original54Crossed.cell i).b (Original54Crossed.cell i).bs := by decide +kernel
private theorem ac : ∀ i : Fin 37, separated 8478965127250 14843406974976 (Original54HeightOneBook.cell i).b (Original54HeightOneBook.cell i).bs := by decide +kernel

theorem crosses_no_prior (z : ℕ) (i : Fin 36) (v : ℕ) : b z≠Original54Crossed.B i v := by
  intro eq
  have off:=excludes (ab i) z
  change b z%(Original54Crossed.cell i).bs ≠ _ at off
  rw [eq] at off
  exact off (by simp [Original54Crossed.B])

theorem direct_no_prior (z : ℕ) (i : Fin 37) (v : ℕ) : b z≠Original54HeightOneBook.B i v := by
  intro eq
  have off:=excludes (ac i) z
  change b z%(Original54HeightOneBook.cell i).bs ≠ _ at off
  rw [eq] at off
  exact off (by simp [Original54HeightOneBook.B])

#print axioms lower
#print axioms upper
#print axioms old_clear
#print axioms original_chart
#print axioms crosses_no_prior
#print axioms direct_no_prior
end CollatzConjecture.FifthShieldTemplate
