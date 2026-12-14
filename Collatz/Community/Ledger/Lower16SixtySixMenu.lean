import Collatz.Community.Ledger.Lower16DutyAdjacent
namespace CollatzConjecture.Lower16SixtySixMenu
open Lower16DutyEndpoints (X z)
open Lower16DutyIsolation (eval peers)
open NativeUpperPathAPI (Form value upper)
open Lower16SiblingPaths (B D F accepts)
open Lower16DutyContraction (steps1 steps2 period)
open private solveIndex from Collatz.Community.Ledger.Lower16DutyAdjacent
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 16000
def Status (f : Form) (c m : ℕ) := ∀ t u,X t=66+2^75*u → eval f (z t) 95=c+m*u
private theorem addr {t u : ℕ} (hit : X t=66+2^75*u) : ∃ n,t=10460685702127961435897+37778931862957161709568*n ∧ u=1122120283867451482+4052555153018976267*n :=by
  have raw : (89603608130323343:ℤ)+4052555153018976267*(t:ℤ)=66+37778931862957161709568*(u:ℤ) :=by exact_mod_cast (show 89603608130323343+4052555153018976267*t=66+37778931862957161709568*u from hit)
  obtain ⟨n,ht,hu⟩:=solveIndex (r:=10460685702127961435897) (v:=1122120283867451482) (i:=28205321996226378126243) (k:=3025591708442217535) (by decide) (by decide) (Int.natCast_nonneg _) (by decide +kernel) (by decide +kernel) raw
  exact ⟨n,by exact_mod_cast ht,by exact_mod_cast hu⟩
theorem bl : Status B 2 (3^44) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[125] (value B (z (10460685702127961435897+37778931862957161709568*v)))=2+3^44*(1122120283867451482+4052555153018976267*v)
  have left : value B (z (10460685702127961435897+37778931862957161709568*v))=56332302521957142025222070796638932753633426+203445001528684265206619172841664621322436608*v :=by dsimp [z,value,B,upper];omega
  rw [left,show 2+3^44*(1122120283867451482+4052555153018976267*v)=1105031404302680133132057225397470579644+3990838394187339929534246675572349035227*v by ring]
  exact lift (i:=125) (j:=0) (b:=56332302521957142025222070796638932753633426) (n:=1105031404302680133132057225397470579644) (bs:=203445001528684265206619172841664621322436608) (ns:=3990838394187339929534246675572349035227) (by decide +kernel) v
theorem bu : Status (upper B) 1 (3^41) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[125] (value (upper B) (z (10460685702127961435897+37778931862957161709568*v)))=1+3^41*(1122120283867451482+4052555153018976267*v)
  have left : value (upper B) (z (10460685702127961435897+37778931862957161709568*v))=506990722697614278226998637169750394782700833+1831005013758158386859572555574981591901929472*v :=by dsimp [z,value,B,upper];omega
  rw [left,show 1+3^41*(1122120283867451482+4052555153018976267*v)=40927089048247412338224341681387799247+147808829414345923316083210206383297601*v by ring]
  exact lift (i:=125) (j:=0) (b:=506990722697614278226998637169750394782700833) (n:=40927089048247412338224341681387799247) (bs:=1831005013758158386859572555574981591901929472) (ns:=147808829414345923316083210206383297601) (by decide +kernel) v
theorem dl : Status D 1 (3^41) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[144] (value D (z (10460685702127961435897+37778931862957161709568*v)))=1+3^41*(1122120283867451482+4052555153018976267*v)
  have left : value D (z (10460685702127961435897+37778931862957161709568*v))=55574090491008157214290258097941695833661586+200706706786775608273821464453835253553823744*v :=by dsimp [z,value,D,upper];omega
  rw [left,show 1+3^41*(1122120283867451482+4052555153018976267*v)=40927089048247412338224341681387799247+147808829414345923316083210206383297601*v by ring]
  exact lift (i:=144) (j:=0) (b:=55574090491008157214290258097941695833661586) (n:=40927089048247412338224341681387799247) (bs:=200706706786775608273821464453835253553823744) (ns:=147808829414345923316083210206383297601) (by decide +kernel) v
theorem du : Status (upper D) 1 (3^33) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[144] (value (upper D) (z (10460685702127961435897+37778931862957161709568*v)))=1+3^33*(1122120283867451482+4052555153018976267*v)
  have left : value (upper D) (z (10460685702127961435897+37778931862957161709568*v))=500166814419073414928612322881475262502954273+1806360361080980474464393180084517281984413696*v :=by dsimp [z,value,D,upper];omega
  rw [left,show 1+3^33*(1122120283867451482+4052555153018976267*v)=6237934620979639130959357061635087+22528399544939174411840147874772641*v by ring]
  exact lift (i:=144) (j:=0) (b:=500166814419073414928612322881475262502954273) (n:=6237934620979639130959357061635087) (bs:=1806360361080980474464393180084517281984413696) (ns:=22528399544939174411840147874772641) (by decide +kernel) v
theorem fl : Status F 1 (3^33) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[141] (value F (z (10460685702127961435897+37778931862957161709568*v)))=1+3^33*(1122120283867451482+4052555153018976267*v)
  have left : value F (z (10460685702127961435897+37778931862957161709568*v))=6946761311376019651786282262242711979207698+25088338348346951034227683056729406694227968*v :=by dsimp [z,value,F,upper];omega
  rw [left,show 1+3^33*(1122120283867451482+4052555153018976267*v)=6237934620979639130959357061635087+22528399544939174411840147874772641*v by ring]
  exact lift (i:=141) (j:=0) (b:=6946761311376019651786282262242711979207698) (n:=6237934620979639130959357061635087) (bs:=25088338348346951034227683056729406694227968) (ns:=22528399544939174411840147874772641) (by decide +kernel) v
theorem fu : Status (upper F) 1 (3^36) :=by
  intro t u eq
  obtain ⟨v,rfl,rfl⟩:=addr eq
  clear eq
  change shortcutStep^[141] (value (upper F) (z (10460685702127961435897+37778931862957161709568*v)))=1+3^36*(1122120283867451482+4052555153018976267*v)
  have left : value (upper F) (z (10460685702127961435897+37778931862957161709568*v))=62520851802384176866076540360184407812869281+225795045135122559308049147510564660248051712*v :=by dsimp [z,value,F,upper];omega
  rw [left,show 1+3^36*(1122120283867451482+4052555153018976267*v)=168424234766450256535902640664147323+608266787713357709119683992618861307*v by ring]
  exact lift (i:=141) (j:=0) (b:=62520851802384176866076540360184407812869281) (n:=168424234766450256535902640664147323) (bs:=225795045135122559308049147510564660248051712) (ns:=608266787713357709119683992618861307) (by decide +kernel) v
theorem word {f : Form} {c m : ℕ} (st : Status f c m)
    (cy : ∀ n,shortcutStep^[2] (c+4*n)=c+3*n) {t j w : ℕ}
    (hit : X t=66+2^75*(4^j*w)) : eval f (z t) (95+2*j)=c+m*(3^j*w) :=by
  have init:=st t (4^j*w) hit
  change shortcutStep^[f.e+95] (value f (z t))=_ at init
  unfold eval
  rw [show f.e+(95+2*j)=2*j+(f.e+95) by omega,Function.iterate_add_apply,init,
    show m*(4^j*w)=4^j*(m*w) by ring,period c cy];ring
private theorem less (n : ℕ) {q : ℕ} (le : q≤3^44) : 1+q*n<2+3^44*n :=by
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right n le) 1).trans_lt (Nat.add_lt_add_right (by decide : 1<2) _)
theorem no_menu {t j w H : ℕ} (hit : X t=66+2^75*(4^j*w)) (early : H≤95+2*j) :
    accepts (z t%2^H) H=false :=by
  cases proof : accepts (z t%2^H) H
  · rfl
  · obtain ⟨f,mem,good⟩:=Lower16DutyIsolation.first proof
    have same:=Lower16DutyIsolation.forward good early
    have a:=word bl steps2 hit
    have strict : eval f (z t) (95+2*j)<eval B (z t) (95+2*j) :=by
      rw [a]
      simp only [peers,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · rw [word bu steps1 hit];exact less _ (by decide)
      · rw [word dl steps1 hit];exact less _ (by decide)
      · rw [word du steps1 hit];exact less _ (by decide)
      · rw [word fl steps1 hit];exact less _ (by decide)
      · rw [word fu steps1 hit];exact less _ (by decide)
    exact False.elim ((Nat.ne_of_lt strict) same.symm)
#print axioms no_menu
end CollatzConjecture.Lower16SixtySixMenu
