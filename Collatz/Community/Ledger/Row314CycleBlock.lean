import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314CycleBlock
open ThreeHeightSixGateCertificates (Form endpoint value)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (line)
open Function
set_option maxRecDepth 85000
set_option maxHeartbeats 63000000
set_option exponentiation.threshold 10000

/-- At index r, the two 13-bit fields are T^8(r) and its affine slope. -/
def digits : ℕ := 362480158347131104380116909694647773587681681630796605016641062943315670704048699549764404124507987198719341141104881966267053496345468365439433331029820148763399971357420595504684286644959294430231174503575906928735540828019610715594357320928853971346107846996257957804959307330034564479929268699186347714685883842971953132266648899238467204914836936109618183414383277144495862788421433084710291473977889863618756494070741892035182350375448116641399768892721295505881835736358872633500667970821911668187121408380526960563744136035815808952910238526493387883627575520753071382958793813531339265208577706816523772687813212078065440552176949878293764478049609319255223425454349947370239560434239051125654212130130709627706865146967141513174756466405677567200006428855679247276448283145972148074486638198645949500953583163024652853856953255119845491710585215638928752713326632177777522685997845314546056268605120395087793968336143235228181360846397704293430586844879753552110450059434933411478405299198796731172249569600770858865873789694807472405069051730609369289602823916781944954042575679208069373578539788152825760203436018270023767493984042755856801467116848128498695809794317827201899447036455505450954598491956675529856401373081240057973929410634394350866827333009554973836888057102150548533985663933565418096837683274252276995477223347461673038423757540170383891413978583690574042765086964058314557220861510539475081921833659054896087678679935504464767575155941170079126655104048778288836909330680269626792946350891823136664249764879108959449451608110750231345131461776043179973802423018068669036092516601685317795426211976139665438880883409883026273522457024502341223777642520886103517629153986395558539802564829795619132805163929014510572998976920010140251302314370900888971261935511984452699219080371841568575388372608190805688361248758147431086967840722633753733961506127601334949805897734571057992590235299439968357146104999747494543751742940669315027870554151326046662279949306453249553866752

def entry (r : ℕ) : ℕ := digits / 2^(26*r)

def jump (n : ℕ) :=
  let block := entry (n%256)
  block%8192 + (block/8192%8192)*(n/256)

theorem entries : ∀ r : Fin 256,
    entry r.val%8192=shortcutStep^[8] r.val ∧
    entry r.val/8192%8192=shortcutSlope 8 r.val := by decide +kernel

theorem jump_eq (n : ℕ) : jump n=shortcutStep^[8] n := by
  obtain ⟨a,b⟩ := entries ⟨n%256,Nat.mod_lt _ (by decide)⟩
  change entry (n%256)%8192=shortcutStep^[8] (n%256) at a
  change entry (n%256)/8192%8192=shortcutSlope 8 (n%256) at b
  unfold jump
  dsimp only
  rw [a,b,←shortcutIterate_add_pow,show n%256+2^8*(n/256)=n by omega]

def tail (x : ℕ) := if x%2=0 then x/2 else (3*x+1)/2

theorem tail_eq : tail=shortcutStep := by
  funext x
  simp only [shortcutStep,Nat.even_iff,tail]

def fast (i n : ℕ) : ℕ := tail^[i%8] (jump^[i/8] n)

theorem fast_eq (i n : ℕ) : fast i n=shortcutStep^[i] n := by
  have jumps (k : ℕ) : jump^[k] n=shortcutStep^[8*k] n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',jump_eq,ih,show 8*(k+1)=8+8*k by omega,iterate_add_apply]
  rw [fast,tail_eq,jumps,←iterate_add_apply,Nat.mod_add_div]

/-- An upper bound just for the constant term. -/
theorem growth (i n : ℕ) : shortcutStep^[i] n ≤ 2^i*n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step (z : ℕ) : shortcutStep z ≤ 2*z := by
      rw [←tail_eq,tail]
      split <;> omega
    rw [iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (step _).trans (Nat.mul_le_mul_left _ ih)

abbrev span : ℕ := 2^512

def Safe (x : Form) (i : ℕ) : Prop :=
  x.slope%2^i=0 ∧ 2^i*x.constant < span

instance (x : Form) (i : ℕ) : Decidable (Safe x i) := by unfold Safe;infer_instance

def evalAt (x : Form) (i : ℕ) : ℕ := fast i (value x span)

def Match (x y : Form) (i j : ℕ) : Prop :=
  Safe x i ∧ Safe y j ∧ evalAt x i=evalAt y j

instance (x y : Form) (i j : ℕ) : Decidable (Match x y i j) := by
  unfold Match;infer_instance

variable {x y : Form} {i j : ℕ} {P : ℕ → Prop}

theorem separate (a : x.constant < span) (b : y.constant < span)
    (h : value x span=value y span) : x=y := by
  have read (z : Form) (k : z.constant < span) :
      value z span%span=z.constant := by
    rw [value,Nat.mul_comm z.slope,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k]
  have e : x.constant=y.constant := by rw [←read x a,←read y b,h]
  unfold value at h
  rw [e] at h
  have f := Nat.eq_of_mul_eq_mul_right (by decide +kernel : 0 < span) (Nat.add_left_cancel h)
  cases x;cases y
  dsimp only at e f
  subst_vars
  rfl

theorem equality (m : Match x y i j) : endpoint x i=endpoint y j := by
  obtain ⟨⟨p,a⟩,⟨q,b⟩,e⟩ := m
  apply separate ((growth i x.constant).trans_lt a) ((growth j y.constant).trans_lt b)
  rw [evalAt,evalAt,fast_eq,fast_eq,endpoint_value _ _ _ (Nat.dvd_of_mod_eq_zero p),
    endpoint_value _ _ _ (Nat.dvd_of_mod_eq_zero q)] at e
  exact e

theorem labels (inv : Inv P) (m : Match x y i j) (t : ℕ) :
    P (value x t) ↔ P (value y t) := by
  have a := line inv i (value x t)
  have b := line inv j (value y t)
  rw [endpoint_value _ _ _ (Nat.dvd_of_mod_eq_zero m.1.1),equality m] at a
  rw [endpoint_value _ _ _ (Nat.dvd_of_mod_eq_zero m.2.1.1)] at b
  exact a.trans b.symm

#print axioms entries
#print axioms jump_eq
#print axioms fast_eq
#print axioms growth
#print axioms separate
#print axioms equality
#print axioms labels
end CollatzConjecture.Row314CycleBlock
