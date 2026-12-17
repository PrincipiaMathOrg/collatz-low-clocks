import Collatz.Community.Ledger.Row314BoardB19IssuerClosed

namespace CollatzConjecture.Row314BoardB19IssuerClient

open ThreeHeightSixGateCertificates (value)
open Row314BoardB19IssuerTest (ports)

theorem physical {i v j : ℕ}
    (path : Row314CompFiveGraph.Used i v (53767954+301989888*j)) :
    ∃ p∈ports, i=p.index ∧ 53767954+301989888*j=value p.gate v ∧ ∃ w, v=value p.phase w :=
  Row314BoardB19IssuerClosed.classify path rfl

theorem source2526 {v j : ℕ}
    (path : Row314CompFiveGraph.Used 2526 v (53767954+301989888*j)) :
    53767954+301989888*j = 305365544722+743008370688*v ∧ ∃ w, v=8*w := by
  obtain ⟨p,mp,h,eqn,w,vw⟩ := physical path
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at mp
  rcases mp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at h
  exact ⟨eqn, w, by simpa [value] using vw⟩

open ThreeHeightSixGateCertificates (Form)
open Row314BoardB16IssuerTest (Port)
open Row314CompFiveGraph (book Used)

/-- Natural buyer parameters at the eleven physically realized primitive progressions. -/
def buyerPhase (i : ℕ) : Form := match i with
  | 143 => ⟨47948,59049⟩
  | 837 => ⟨210859,14348907⟩
  | 1050 => ⟨44410,59049⟩
  | 1495 => ⟨4215,6561⟩
  | 2526 => ⟨1011,19683⟩
  | 3207 => ⟨13662,59049⟩
  | 4041 => ⟨378140407,387420489⟩
  | 4244 => ⟨507,2187⟩
  | 4319 => ⟨624,729⟩
  | 4575 => ⟨21897790,43046721⟩
  | 4683 => ⟨2905622,4782969⟩
  | _ => ⟨0,0⟩

private def primitivePort (p : Port) : Bool :=
  match book.get p.index with
  | none => false
  | some n => n.edges.any (fun e => decide (e.prior = none ∧ e.gate.form = p.gate))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
private theorem actual_ports : ports.all primitivePort=true := by decide +kernel

private def agrees (p : Port) : Bool :=
  decide (value p.gate p.phase.constant = 53767954+301989888*(buyerPhase p.index).constant ∧
    p.gate.slope*p.phase.slope=301989888*(buyerPhase p.index).slope)

private theorem all_agree : ports.all agrees=true := by decide +kernel

private theorem agrees_at {p : Port} (mp : p∈ports) (w : ℕ) :
    value p.gate (value p.phase w)=53767954+301989888*value (buyerPhase p.index) w := by
  have agree := List.all_eq_true.mp all_agree p mp
  unfold agrees at agree
  obtain ⟨a,b⟩ := of_decide_eq_true agree
  unfold value at a ⊢
  calc
    _ = (p.gate.constant+p.gate.slope*p.phase.constant)+(p.gate.slope*p.phase.slope)*w := by ring
    _ = (53767954+301989888*(buyerPhase p.index).constant)+(301989888*(buyerPhase p.index).slope)*w := by rw [a,b]
    _ = _ := by ring

/-- Each listed primitive really occurs for every cofactor on its own B19 subprogression. -/
theorem realized {p : Port} (mp : p∈ports) (w : ℕ) :
    Used p.index (value p.phase w) (53767954+301989888*value (buyerPhase p.index) w) := by
  have hit := List.all_eq_true.mp actual_ports p mp
  cases g : book.get p.index with
  | none => simp [primitivePort,g] at hit
  | some n =>
    simp only [primitivePort,g] at hit
    obtain ⟨e,member,h⟩ := List.any_eq_true.mp hit
    obtain ⟨bare,form⟩ := of_decide_eq_true h
    have u : Used p.index (value p.phase w) (value e.gate.form (value p.phase w)) :=
      Row314AffineTerminals.Terminal.primitive g member bare
    rw [form] at u
    exact (agrees_at mp w) ▸ u

/-- Simultaneous parameterization of both original indices for every B19 used path. -/
theorem used_iff {i v j : ℕ} :
    Used i v (53767954+301989888*j) ↔
      ∃ p∈ports, i=p.index ∧ ∃ w, v=value p.phase w ∧ j=value (buyerPhase p.index) w := by
  constructor
  · intro u
    obtain ⟨p,mp,ip,hit,w,vw⟩ := physical u
    rw [vw] at hit
    have eqn := hit.trans (agrees_at mp w)
    exact ⟨p,mp,ip,w,vw,by omega⟩
  · rintro ⟨p,mp,rfl,w,rfl,rfl⟩
    exact realized mp w

#print axioms used_iff
#print axioms realized
#print axioms physical
#print axioms source2526

end CollatzConjecture.Row314BoardB19IssuerClient
