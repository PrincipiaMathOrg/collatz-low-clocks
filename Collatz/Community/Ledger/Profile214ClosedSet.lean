import Collatz.Community.Ledger.Profile214WeightedLeaves

/-! # Profile (2;1,4): the weighted leaves with their gates exposed, and a closed-set rank

`Profile214WeightedLeaves.covered_step` asks for `Q P c` at every cheaper target parent. Here the 190 route
words are replayed with the gate test narrowed to an explicit list per route (`gates0 .. gates5`), so that a
covered parent `B` is seen to call only the listed gates (`Calls B g`, `covered_calls`), each of them a target
parent of smaller weighted rank (`calls_cheaper`).

`N` is the least set that contains the live request parents of the paper source rule and is closed under
`Calls`. The key `key c = rank c` on `N` and `17261 * (9 * 196609) * c` off `N` keeps the interval proof at
every caller outside `N` (its requests are live, hence in `N`) and every covered step inside `N`; what is left
is `Remaining`: the comparison at the uncovered members of `N`. `criterion`: Collatz is equivalent to it.
Proposal of note n-74883eb3bc (item 4). -/

namespace CollatzConjecture.Profile214ClosedSet
open Function TriplingAffineRoute
open TriplingProfile214 (Q target_iff toOne toOne_sound unpack look)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open Profile214WeightedLeaves
open private atCell paid pa ps paid_cost paid_profile route_cell_mem old_cell_mem older old_replay old_checked
  oldValid parameter caller_eq from Collatz.Community.Ledger.Profile214WeightedLeaves
open TriplingOneFamilySparseRequests (drops drops_sound source parent)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2000

def gates0 : List (List Form) := [
  [(432538714, 339738624), (1153436554, 905969664)],
  [(475006042, 339738624), (1266682762, 905969664)],
  [(644875354, 339738624), (1719667594, 905969664)],
  [(559940698, 339738624), (1493175178, 905969664)],
  [(666109018, 339738624), (1776290698, 905969664)],
  [(43712650, 42467328)],
  [(48431242, 42467328)],
  [(76742794, 42467328)],
  [(67305610, 42467328)],
  [(81461386, 42467328)],
  [(44302474, 42467328)],
  [(72614026, 42467328)],
  [(49021066, 42467328)],
  [(250778494378, 231928233984)],
  [(366742611370, 231928233984)],
  [(190578826, 127401984)],
  [(233046154, 127401984)],
  [(77332618, 42467328)],
  [(53739658, 42467328)],
  [(82051210, 42467328)],
  [(60817546, 42467328)],
  [(74973322, 42467328)],
  [(51380362, 42467328)],
  [(56098954, 42467328)],
  [(70254730, 42467328)],
  [(5402273194, 2717908992)],
  [(28346046346, 14495514624)],
  [(7999007626, 7247757312)],
  [(12830845834, 7247757312)],
  [(151599759418, 77309411328)],
  [(103281377338, 77309411328)],
  [(83954024506, 77309411328)]]

def gates1 : List (List Form) := [
  [(52677895546, 32614907904), (421423164298, 260919263232)],
  [(10565921674, 7247757312)],
  [(12981840778, 7247757312)],
  [(16568440714, 14495514624)],
  [(26232117130, 14495514624)],
  [(18984359818, 14495514624)],
  [(23816198026, 14495514624)],
  [(4560619402, 3623878656)],
  [(5768578954, 3623878656)],
  [(3956639626, 3623878656)],
  [(6372558730, 3623878656)],
  [(7127533450, 3623878656)],
  [(189312058, 113246208)],
  [(132688954, 113246208)],
  [(6861034, 6718464), (14456170, 14155776)],
  [(3501802, 2239488), (7378282, 4718592)],
  [(182081098, 113246208)],
  [(23097322, 20155392), (48665962, 42467328)],
  [(36534250, 20155392), (76977514, 42467328)],
  [(11899882, 6718464), (25073002, 14155776)],
  [(10509298570, 7247757312)],
  [(12925217674, 7247757312)],
  [(7489399690, 7247757312)],
  [(12321237898, 7247757312)],
  [(47030410, 42467328)],
  [(364697002, 339738624)],
  [(188588170, 127401984)],
  [(231055498, 127401984)],
  [(68264074, 42467328)],
  [(167354506, 127401984)],
  [(252289162, 127401984)],
  [(59416714, 42467328)]]

def gates2 : List (List Form) := [
  [(73572490, 42467328)],
  [(52338826, 42467328)],
  [(80650378, 42467328)],
  [(263462069674, 231928233984)],
  [(204513418, 127401984)],
  [(246980746, 127401984)],
  [(140812426, 127401984)],
  [(183279754, 127401984)],
  [(437408245162, 231928233984)],
  [(49389706, 42467328)],
  [(63545482, 42467328)],
  [(70623370, 42467328)],
  [(84779146, 42467328)],
  [(1186483258, 1146617856)],
  [(51384394, 42467328)],
  [(79695946, 42467328)],
  [(2025111610, 1207959552)],
  [(1421131834, 1207959552)],
  [(2176106554, 1207959552)],
  [(1572126778, 1207959552)],
  [(70258762, 42467328)],
  [(169349194, 127401984)],
  [(254283850, 127401984)],
  [(1798619194, 1207959552)],
  [(2402598970, 1207959552)],
  [(4218115978, 2717908992)],
  [(197310328714, 173946175488)],
  [(686731402, 452984832)],
  [(109019185210, 77309411328)],
  [(147673890874, 77309411328)],
  [(89691832378, 77309411328)],
  [(138010214458, 77309411328)]]

def gates3 : List (List Form) := [
  [(99355508794, 77309411328)],
  [(80028155962, 77309411328)],
  [(118682861626, 77309411328)],
  [(7602645898, 7247757312)],
  [(12434484106, 7247757312)],
  [(2081734714, 1207959552)],
  [(1477754938, 1207959552)],
  [(651452554, 509607936), (8348008330, 6530347008)],
  [(670326922, 509607936), (8589873034, 6530347008)],
  [(2538889354, 1528823808), (32534478730, 19591041024)],
  [(3048497290, 1528823808), (39064825738, 19591041024)],
  [(1779744826, 1207959552)],
  [(2383724602, 1207959552)],
  [(58089610, 42467328)],
  [(72245386, 42467328)],
  [(51011722, 42467328)],
  [(79323274, 42467328)],
  [(718102666, 509607936)],
  [(130637962, 84934656)],
  [(121200778, 84934656)],
  [(508125322, 254803968)],
  [(46882954, 42467328)],
  [(61038730, 42467328)],
  [(56320138, 42467328)],
  [(84631690, 42467328)],
  [(83652034618, 77309411328)],
  [(78820196410, 77309411328)],
  [(43049098, 42467328)],
  [(64282762, 42467328)],
  [(53665930, 42467328)],
  [(32606262154, 19327352832)],
  [(22942585738, 19327352832)]]

def gates4 : List (List Form) := [
  [(35022181258, 19327352832)],
  [(25358504842, 19327352832)],
  [(33814221706, 19327352832)],
  [(24150545290, 19327352832)],
  [(28982383498, 19327352832)],
  [(38646059914, 19327352832)],
  [(1858125310858, 1855425871872)],
  [(232133537674, 173946175488)],
  [(319106625418, 173946175488)],
  [(64928458, 56623104)],
  [(272546506, 169869312)],
  [(2572949386, 1811939328)],
  [(1377961388938, 927712935936)],
  [(1841817856906, 927712935936)],
  [(1146033154954, 927712935936)],
  [(1609889622922, 927712935936)],
  [(1725853739914, 927712935936)],
  [(74733706, 42467328)],
  [(65296522, 42467328)],
  [(55859338, 42467328)],
  [(1135741834, 905969664)],
  [(298571914, 254803968), (2830904074, 2415919104)],
  [(82972557370, 77309411328)],
  [(121627263034, 77309411328)],
  [(140954615866, 77309411328)],
  [(420001930, 254803968), (3982240522, 2415919104)],
  [(78897963178, 65229815808)],
  [(122384507050, 65229815808)],
  [(427964554, 254803968), (4057737994, 2415919104)],
  [(2134120330, 1811939328)],
  [(2587105162, 1811939328)],
  [(3493074826, 1811939328)]]

def gates5 : List (List Form) := [
  [(1907627914, 1811939328)],
  [(6135486346, 5435817984)],
  [(9759365002, 5435817984)],
  [(2813597578, 1811939328)],
  [(3417577354, 1811939328)],
  [(5682501514, 5435817984)],
  [(7494440842, 5435817984)],
  [(787269168010, 463856467968)],
  [(7315786, 3981312), (117052570, 63700992)],
  [(6701717386, 5435817984)],
  [(8513656714, 5435817984)],
  [(7168330, 3981312), (114693274, 63700992)],
  [(6136138, 3981312), (98178202, 63700992)],
  [(7551063946, 5435817984)],
  [(9363003274, 5435817984)],
  [(6192109450, 5435817984)],
  [(8004048778, 5435817984)],
  [(8910018442, 5435817984)],
  [(10721957770, 5435817984)],
  [(5512632202, 5435817984)],
  [(7324571530, 5435817984)],
  [(3096713098, 1811939328)],
  [(2190743434, 1811939328)],
  [(8230541194, 5435817984)],
  [(10042480522, 5435817984)],
  [(743782624138, 463856467968)],
  [(511854390154, 463856467968)],
  [(6531848074, 5435817984)],
  [(8343787402, 5435817984)],
  [(89314345018, 77309411328)]]


/-- A route with its gate list: the words are followed with only the listed gates allowed. -/
def valid2 (r : Route) (G : List Form) : Bool :=
  decide (r.cell.a<r.cell.s) && G.all (fun c => paid r.cell c) &&
  toOne 400 (5+72*r.cell.a) && toOne 400 (101+1458*r.cell.a) &&
  (match follow (fun c => G.contains c) (5+72*(r.cell.a+r.cell.s),72*r.cell.s) (unpack 64 (look r.left)),
         follow (fun c => G.contains c) (101+1458*(r.cell.a+r.cell.s),1458*r.cell.s) (unpack 64 (look r.right)) with
   | some x, some y => decide (x=y)
   | _, _ => false)

def table : List (Route × List Form) :=
  routes0.zip gates0 ++ routes1.zip gates1 ++ routes2.zip gates2 ++ routes3.zip gates3 ++
    routes4.zip gates4 ++ routes5.zip gates5

private theorem ch0 : (routes0.zip gates0).all (fun p => valid2 p.1 p.2) = true := by decide +kernel
private theorem ch1 : (routes1.zip gates1).all (fun p => valid2 p.1 p.2) = true := by decide +kernel
private theorem ch2 : (routes2.zip gates2).all (fun p => valid2 p.1 p.2) = true := by decide +kernel
private theorem ch3 : (routes3.zip gates3).all (fun p => valid2 p.1 p.2) = true := by decide +kernel
private theorem ch4 : (routes4.zip gates4).all (fun p => valid2 p.1 p.2) = true := by decide +kernel
private theorem ch5 : (routes5.zip gates5).all (fun p => valid2 p.1 p.2) = true := by decide +kernel

theorem table_checked : table.all (fun p => valid2 p.1 p.2) = true := by
  simp only [table,List.all_append,ch0,ch1,ch2,ch3,ch4,ch5,Bool.and_true]

private theorem zip_cover {α β : Type} : ∀ (l : List α) (m : List β), l.length ≤ m.length →
    ∀ r ∈ l, ∃ g, (r,g) ∈ l.zip m
  | [], _, _, r, h => by simp at h
  | a :: l, [], h, _, _ => by simp at h
  | a :: l, b :: m, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | rest
    · exact ⟨b, by simp⟩
    · obtain ⟨g, hg⟩ := zip_cover l m (by simpa using h) r rest
      exact ⟨g, by simp [hg]⟩

private theorem len0 : routes0.length ≤ gates0.length := by decide +kernel
private theorem len1 : routes1.length ≤ gates1.length := by decide +kernel
private theorem len2 : routes2.length ≤ gates2.length := by decide +kernel
private theorem len3 : routes3.length ≤ gates3.length := by decide +kernel
private theorem len4 : routes4.length ≤ gates4.length := by decide +kernel
private theorem len5 : routes5.length ≤ gates5.length := by decide +kernel

theorem table_cover {r : Route} (h : r ∈ routes) : ∃ G, (r,G) ∈ table := by
  simp only [routes, List.mem_append] at h
  simp only [table, List.mem_append]
  rcases h with ((((h|h)|h)|h)|h)|h
  · obtain ⟨g,hg⟩ := zip_cover _ _ len0 r h; exact ⟨g, by tauto⟩
  · obtain ⟨g,hg⟩ := zip_cover _ _ len1 r h; exact ⟨g, by tauto⟩
  · obtain ⟨g,hg⟩ := zip_cover _ _ len2 r h; exact ⟨g, by tauto⟩
  · obtain ⟨g,hg⟩ := zip_cover _ _ len3 r h; exact ⟨g, by tauto⟩
  · obtain ⟨g,hg⟩ := zip_cover _ _ len4 r h; exact ⟨g, by tauto⟩
  · obtain ⟨g,hg⟩ := zip_cover _ _ len5 r h; exact ⟨g, by tauto⟩

theorem table_route {r : Route} {G : List Form} (h : (r,G) ∈ table) : r ∈ routes := by
  simp only [table, List.mem_append] at h
  simp only [routes, List.mem_append]
  rcases h with ((((h|h)|h)|h)|h)|h
  · have := (List.of_mem_zip h).1; tauto
  · have := (List.of_mem_zip h).1; tauto
  · have := (List.of_mem_zip h).1; tauto
  · have := (List.of_mem_zip h).1; tauto
  · have := (List.of_mem_zip h).1; tauto
  · have := (List.of_mem_zip h).1; tauto

/-- `Calls B g`: the covered parent `B` uses the gate `g` (a listed gate of a route cell, or the donor of an
older return cell, at the parameter of `B`). -/
def Calls (B g : ℕ) : Prop :=
  (∃ r G t, (r,G) ∈ table ∧ B = pa r.cell+ps r.cell*t ∧ ∃ c ∈ G, g = value c t) ∨
  (∃ r t, r ∈ older ∧ B = pa r.cell+ps r.cell*t ∧ g = value r.donor t)

/-- Every called gate is a target parent of smaller weighted rank. -/
theorem calls_cheaper {B g : ℕ} (h : Calls B g) : g%144=10 ∧ rank g < rank B := by
  rcases h with ⟨r,G,t,mem,rfl,c,cG,rfl⟩ | ⟨r,t,mem,rfl,rfl⟩
  · have ok := List.all_eq_true.mp table_checked _ mem
    simp only [valid2,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨normal,allPaid⟩,_⟩,_⟩,_⟩ := ok
    have pd : paid r.cell c = true := List.all_eq_true.mp allPaid c cG
    exact ⟨paid_profile pd, paid_cost (route_cell_mem (table_route mem)) normal pd⟩
  · have ok := List.all_eq_true.mp old_checked r mem
    simp only [oldValid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨normal,_⟩,_⟩,afford⟩ := ok
    exact ⟨paid_profile afford, paid_cost (old_cell_mem mem) normal afford⟩

private theorem route_sound2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r : Route} {G : List Form} (mem : (r,G) ∈ table) {k : ℕ} (hk : k%r.cell.s=r.cell.a)
    (below : ∀ g, Calls (10+144*k) g → Q P g) : Q P (10+144*k) := by
  have ok := List.all_eq_true.mp table_checked _ mem
  simp only [valid2,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨normal,_⟩,b1⟩,b2⟩,words⟩:=ok
  rw [target_iff inv]
  rcases Nat.eq_zero_or_pos (k/r.cell.s) with zero|pos
  · have eq : k=r.cell.a := by have h:=Nat.div_add_mod k r.cell.s;rw [zero,hk,Nat.mul_zero,zero_add] at h;exact h.symm
    rw [eq]
    exact (toOne_sound inv _ _ b1).trans (toOne_sound inv _ _ b2).symm
  · let t:=k/r.cell.s-1
    have money : pa r.cell+ps r.cell*t=10+144*k := caller_eq hk pos
    have payGate : ∀ c : Form, 0<value c t → value c t%9=1 → (fun c => G.contains c) c=true →
        Q P (value c t) := by
      intro c _ _ listed
      have cG : c ∈ G := by simpa using listed
      exact below _ (Or.inl ⟨r,G,t,mem,money.symm,c,cG,rfl⟩)
    split at words
    · rename_i x y left right
      have equal : x=y := of_decide_eq_true words
      have lu := walk_label inv payGate _ _ _ left
      have rv := walk_label inv payGate _ _ _ right
      have p := parameter hk pos
      change k=r.cell.a+r.cell.s+r.cell.s*t at p
      have eqL : value (5+72*(r.cell.a+r.cell.s),72*r.cell.s) t=5+72*k := by
        conv_rhs => rw [p]
        simp only [value]
        ring
      have eqR : value (101+1458*(r.cell.a+r.cell.s),1458*r.cell.s) t=101+1458*k := by
        conv_rhs => rw [p]
        simp only [value]
        ring
      rw [eqL] at lu
      rw [eqR,←equal] at rv
      exact lu.trans rv.symm
    · exact absurd words (by simp)

private theorem old_sound2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {r : OldReturn} (mem : r∈older) {k : ℕ} (hk : k%r.cell.s=r.cell.a)
    (below : ∀ g, Calls (10+144*k) g → Q P g) : Q P (10+144*k) := by
  have ok := List.all_eq_true.mp old_checked r mem
  simp only [oldValid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨normal,b1⟩,b2⟩,afford⟩:=ok
  rcases Nat.eq_zero_or_pos (k/r.cell.s) with zero|pos
  · have eq : k=r.cell.a := by have h:=Nat.div_add_mod k r.cell.s;rw [zero,hk,Nat.mul_zero,zero_add] at h;exact h.symm
    rw [target_iff inv,eq]
    exact (toOne_sound inv _ _ b1).trans (toOne_sound inv _ _ b2).symm
  · let t:=k/r.cell.s-1
    have money : pa r.cell+ps r.cell*t=10+144*k := caller_eq hk pos
    have outcome := old_replay inv mem t (below _ (Or.inr ⟨r,t,mem,money.symm,rfl⟩))
    rwa [money] at outcome

/-- The covered step with its gates exposed: only the called gates are used. -/
theorem covered_calls {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : covered k=true) (below : ∀ g, Calls (10+144*k) g → Q P g) : Q P (10+144*k) := by
  obtain ⟨r,mem,exactHit⟩:=List.any_eq_true.mp hit
  have hk : k%r.s=r.a := by
    first
      | exact beq_iff_eq.mp exactHit
      | (unfold atCell at exactHit; exact beq_iff_eq.mp exactHit)
      | (simp [atCell] at exactHit; exact exactHit)
  rcases List.mem_append.mp mem with here|olderHere
  · obtain ⟨route,present,eq⟩:=List.mem_map.mp here
    subst r
    obtain ⟨G,inTable⟩ := table_cover present
    exact route_sound2 inv inTable hk below
  · obtain ⟨record,present,eq⟩:=List.mem_map.mp olderHere
    subst r
    exact old_sound2 inv present hk below

/-! ## The closed set and its rank -/

/-- A live request parent of the paper source rule (its source does not drop within its binary length). -/
def Live (c : ℕ) : Prop :=
  ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t, parent r t = c ∧
    drops (source r t) (Nat.size (source r t)) (source r t) = false

/-- The least set containing the live request parents and closed under the gates of covered parents. -/
inductive N : ℕ → Prop
  | live {c : ℕ} : Live c → N c
  | call {B g : ℕ} : N B → Calls B g → N g

theorem N_target {c : ℕ} (h : N c) : c%144=10 := by
  cases h with
  | live l =>
    obtain ⟨r,mem,t,rfl,_⟩ := l
    exact ((OneFamilyPaperRequestBounds.paper_ray_bounds r mem).2 t).2.1
  | call _ c => exact (calls_cheaper c).1

open Classical in
/-- The closed-set key: the weighted rank on `N`, one linear tariff off `N`. -/
noncomputable def key (c : ℕ) : ℕ := if N c then rank c else (17261*(9*196609))*c

theorem key_in {c : ℕ} (h : N c) : key c = rank c := by unfold key; rw [if_pos h]
theorem key_out {c : ℕ} (h : ¬N c) : key c = (17261*(9*196609))*c := by unfold key; rw [if_neg h]

theorem request_cheaper {c B : ℕ} (inside : N c) (outside : ¬N B) (size : c < (9*196609)*B) :
    key c < key B := by
  have target := N_target inside
  rw [key_in inside, key_out outside, rank, if_pos target]
  have cap := factor_bound (c/144)
  calc factor (c/144)*c ≤ 17261*c := Nat.mul_le_mul_right c cap
    _ < 17261*((9*196609)*B) := Nat.mul_lt_mul_of_pos_left size (by norm_num)
    _ = (17261*(9*196609))*B := by ring

theorem interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (outside : ¬N B) (pn : 0 < n)
    (cash : n ≤ 9 * B) (below : TriplingAgreementBelowWith key P B) :
    P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N := n) ?_ n pn le_rfl
  intro x hx le
  cases test : drops x (Nat.size x) x with
  | true => exact drops_sound inv x _ _ test
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P inv x (by omega)
    intro r mem t src
    obtain ⟨_, h⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
    obtain ⟨pc, profile, bound⟩ := h t
    have callerBound : parent r t < (9 * 196609) * B := by
      rw [src] at bound
      exact bound.trans_le (by omega)
    have live : N (parent r t) := N.live ⟨r, mem, t, rfl, by rw [src]; exact test⟩
    exact below _ pc (by omega) (request_cheaper live outside callerBound)

theorem outside_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (pos : 0 < B) (outside : ¬N B)
    (below : TriplingAgreementBelowWith key P B) : Q P B := by
  have lo := interval inv outside pos (by omega) below
  have hi := interval inv outside (n := 9 * B - 1) (by omega) (by omega) below
  exact lo.trans hi.symm

/-- What is left: the comparison at the uncovered members of the closed set, below the closed-set key. -/
def Remaining : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ k, N (10 + 144 * k) → covered k = false →
      TriplingAgreementBelowWith key P (10 + 144 * k) → Q P (10 + 144 * k)

theorem rank_step (remaining : Remaining) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B)
    (below : TriplingAgreementBelowWith key P B) : Q P B := by
  by_cases inside : N B
  · have profile := N_target inside
    have form : B = 10 + 144 * (B / 144) := by omega
    obtain ⟨k, rfl⟩ : ∃ k, B = 10 + 144 * k := ⟨B / 144, form⟩
    cases test : covered k with
    | false => exact remaining P inv k inside test below
    | true =>
      apply covered_calls inv test
      intro g call
      obtain ⟨target, cheaper⟩ := calls_cheaper call
      have gN : N g := N.call inside call
      exact below g (by omega) (by omega) (by rw [key_in gN, key_in inside]; exact cheaper)
  · exact outside_step inv pos inside below

theorem reachesOne_of_remaining (remaining : Remaining) (n : ℕ) (pn : 0 < n) : ReachesOne n := by
  have comparisons (B : ℕ) : 0 < B → Q ReachesOne B := by
    induction B using (measure key).wf.induction with
    | h B ih =>
      intro pos
      apply rank_step remaining OneFamilyChainEndToEnd.reachesOne_shortcut_invariant pos
      intro c pc _ lt
      exact ih c lt pc
  exact OneFamilyPaperSourceRule.reachesOne_of_S (fun B pos _ => comparisons B pos) n pn

/-- Collatz is equivalent to the comparison at the uncovered members of the closed set. -/
theorem criterion : (∀ n, 0 < n → ReachesOne n) ↔ Remaining := by
  refine ⟨?_, reachesOne_of_remaining⟩
  intro all P inv k _ _ _
  have label_eq (n : ℕ) (pos : 0 < n) : P n ↔ P 1 := by
    obtain ⟨clock, hit⟩ := (reachesOne_iff_shortcut n).mp (all n pos)
    have label := OneFamilyChainEndToEnd.label_iterate inv clock n
    rwa [hit] at label
  exact (label_eq _ (by omega)).trans (label_eq _ (by omega)).symm

#print axioms covered_calls
#print axioms calls_cheaper
#print axioms criterion
end CollatzConjecture.Profile214ClosedSet
