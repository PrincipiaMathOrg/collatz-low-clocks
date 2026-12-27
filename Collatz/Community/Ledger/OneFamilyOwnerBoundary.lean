import Collatz.Community.Ledger.OneFamilyOwnerReturns

namespace CollatzConjecture.OneFamilyOwnerBoundary
open SparseOwnerReturns (source)
open private affine_run from Collatz.Community.Ledger.OneFamilySharedTerminalReturn
open private transport from Collatz.Community.Ledger.OneFamilyOwnerReturns
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

abbrev Form := ℕ × ℕ
def value (f : Form) (t : ℕ) := f.1+f.2*t
private def compose (f g : Form) : Form := (value f g.1,f.2*g.2)

/-- Original owner phase, profile-214 leaf, parameter on that leaf, and the selected gate. -/
structure Row where
  phase : Form
  leaf : Form
  parameter : Form
  gate : Form
  leftClock : ℕ
  rightClock : ℕ
  ownerClock : ℕ
deriving DecidableEq

def rows : Vector Row 21 :=
  #v[⟨(8,9),(1,144),(291360545503889819293,295147905179352825856),(8308,1119744),34,41,11⟩,
     ⟨(2,9),(49,144),(94595275384321268722,295147905179352825856),(71542,209952),30,20,11⟩,
     ⟨(14,27),(97,432),(162708605207819456621,295147905179352825856),(141526,629856),30,20,11⟩,
     ⟨(23,81),(241,1296),(87030413422534577302,295147905179352825856),(7899355,42467328),51,44,11⟩,
     ⟨(50,81),(673,1296),(185413048482318852587,295147905179352825856),(22055131,42467328),51,44,11⟩,
     ⟨(77,81),(1105,2592),(141897841771051563936,147573952589676412928),(36210907,84934656),51,44,11⟩,
     ⟨(5,81),(385,1296),(21441990049345060445,295147905179352825856),(561430,1889568),30,20,11⟩,
     ⟨(32,81),(3409,5184),(29956156277282333932,73786976294838206464),(4970422,7558272),30,20,11⟩,
     ⟨(59,81),(1249,1296),(218207260168913611015,295147905179352825856),(3837142,3981312),49,35,7⟩,
     ⟨(6,9),(17,288),(112886061065350151218,147573952589676412928),(559288,9437184),44,54,11⟩,
     ⟨(0,9),(65,144),(29006852011131751865,295147905179352825856),(266518,589824),41,24,11⟩,
     ⟨(3,9),(113,288),(63694743535458013575,147573952589676412928),(926254,2359296),42,46,11⟩,
     ⟨(25,27),(81,864),(141477024029333452096,147573952589676412928),(664120,7077888),52,42,11⟩,
     ⟨(16,27),(369,864),(92285706499441314453,147573952589676412928),(32249782,75497472),37,47,11⟩,
     ⟨(61,81),(657,2592),(112747431382967334222,147573952589676412928),(1196155,4718592),43,50,11⟩,
     ⟨(34,81),(1521,2592),(63556113853075196579,147573952589676412928),(2217718,3779136),30,20,11⟩,
     ⟨(7,81),(2385,2592),(14364796323183058936,147573952589676412928),(3477430,3779136),30,20,11⟩,
     ⟨(4,9),(177,288),(80091849378755392789,147573952589676412928),(2901115,4718592),74,43,11⟩,
     ⟨(1,27),(273,864),(10300177282954418382,147573952589676412928),(559243,1769472),40,23,11⟩,
     ⟨(19,27),(561,864),(108682812342738693667,147573952589676412928),(1149067,1769472),40,23,11⟩,
     ⟨(10,27),(849,864),(59491494812846556024,147573952589676412928),(1738891,1769472),40,23,11⟩]

private def choices : Vector (Fin 21) 81 :=
  #v[10,18,1,11,17,6,9,16,0,10,20,1,11,17,2,9,13,0,10,19,1,11,17,3,9,12,0,10,18,1,11,17,7,9,15,0,10,20,1,11,17,2,9,13,0,10,19,1,11,17,4,9,12,0,10,18,1,11,17,8,9,14,0,10,20,1,11,17,2,9,13,0,10,19,1,11,17,5,9,12,0]

def selected (m : ℕ) : Fin 21 := choices[(⟨m%81,Nat.mod_lt m (by decide)⟩ : Fin 81)]

def request (m : ℕ) : ℕ :=
  let r := rows[selected m]
  value r.gate (value r.parameter (m/r.phase.2))

def index214 (m : ℕ) := 16496721+8388608*497935615730638+2^72*m

private theorem residueCheck : ∀ a : Fin 81, ∀ j : Fin 21,
    a.val % (rows[j]).phase.2 = (rows[j]).phase.1 ↔ j=choices[a] := by decide +kernel

private def lower (r : Row) := compose r.gate r.parameter
private def upper (r : Row) : Form := (9*(lower r).1-1,9*(lower r).2)
private def limit (r : Row) := compose (76211539649138025927327,86162309624498535530496) r.phase
private def stop (k : ℕ) (f : Form) : Form :=
  (shortcutStep^[k] f.1,shortcutSlope k f.1*(f.2/2^k))
private def Funded (f n : Form) : Prop :=
  0<f.1 ∧ f.1<n.1 ∧ f.2≤n.2 ∧ f.1%3≠0 ∧ f.2%3=0
private instance (f n : Form) : Decidable (Funded f n) := by unfold Funded; infer_instance
private def Valid (r : Row) : Prop :=
  r.phase.2∣81 ∧
  index214 r.phase.1=value r.leaf r.parameter.1 ∧ 2^72*r.phase.2=r.leaf.2*r.parameter.2 ∧
  0<(lower r).1 ∧ 2^r.leftClock ∣ (lower r).2 ∧ 2^r.rightClock ∣ (upper r).2 ∧
  2^r.ownerClock ∣ (limit r).2 ∧
    ((stop r.leftClock (lower r)=stop r.ownerClock (limit r) ∧
      Funded (stop r.rightClock (upper r)) (limit r)) ∨
     (stop r.rightClock (upper r)=stop r.ownerClock (limit r) ∧
      Funded (stop r.leftClock (lower r)) (limit r)))
private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance
private theorem checked : ∀ j : Fin 21, Valid (rows[j]) := by decide +kernel

/-- Each source parameter selects exactly one of the 21 physical phases. -/
theorem partition (m : ℕ) (j : Fin 21) :
    m % (rows[j]).phase.2 = (rows[j]).phase.1 ↔ j=selected m := by
  have h := residueCheck (⟨m%81,Nat.mod_lt m (by decide)⟩ : Fin 81) j
  simpa only [selected,Nat.mod_mod_of_dvd m (checked j).1] using h

private theorem compose_value (f g : Form) (t : ℕ) : value (compose f g) t=value f (value g t) := by
  simp only [compose,value]
  ring

private theorem parameterization (m : ℕ) :
    m=value (rows[selected m]).phase (m/(rows[selected m]).phase.2) := by
  have h := Nat.mod_add_div m (rows[selected m]).phase.2
  rw [(partition m (selected m)).mpr rfl] at h
  exact h.symm

/-- The physical source index really belongs to the selected original leaf. -/
theorem original_leaf (m : ℕ) :
    let r := rows[selected m]
    index214 m=value r.leaf (value r.parameter (m/r.phase.2)) := by
  dsimp only
  let r := rows[selected m]
  let t := m/r.phase.2
  obtain ⟨_,base,step,_⟩ := checked (selected m)
  change index214 r.phase.1=value r.leaf r.parameter.1 at base
  change 2^72*r.phase.2=r.leaf.2*r.parameter.2 at step
  change index214 m=value r.leaf (value r.parameter t)
  calc
    index214 m=index214 (value r.phase t) := congrArg index214 (parameterization m)
    _ = index214 r.phase.1+(2^72*r.phase.2)*t := by unfold index214 value; ring
    _ = _ := by rw [base,step]; unfold value; ring

private theorem funded_value (f n : Form) (t : ℕ) (h : Funded f n) :
    0<value f t ∧ value f t<value n t ∧ value f t%3≠0 := by
  obtain ⟨pos,small,growth,unit,multiple⟩ := h
  refine ⟨by unfold value; omega,
    Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t growth),?_⟩
  simpa [value,Nat.add_mod,Nat.mul_mod,multiple] using unit

/-- One arm meets the original owner and the other reaches a smaller positive ternary unit. -/
theorem clocks (m : ℕ) :
    let r := rows[selected m]
    let c := request m
    ∃ v : ℕ, 0<v ∧ v<source m ∧ v%3≠0 ∧
      ((shortcutStep^[r.leftClock] c=shortcutStep^[r.ownerClock] (source m) ∧
        shortcutStep^[r.rightClock] (9*c-1)=v) ∨
       (shortcutStep^[r.rightClock] (9*c-1)=shortcutStep^[r.ownerClock] (source m) ∧
        shortcutStep^[r.leftClock] c=v)) := by
  dsimp only
  let r := rows[selected m]
  let t := m/r.phase.2
  obtain ⟨_,_,_,positive,ld,rd,nd,pay⟩ := checked (selected m)
  have flat (k : ℕ) (f : Form) (h : 2^k ∣ f.2) :
      shortcutStep^[k] (value f t)=value (stop k f) t := affine_run k f.1 f.2 t h
  have lo := flat r.leftClock (lower r) ld
  have hi := flat r.rightClock (upper r) rd
  have n := flat r.ownerClock (limit r) nd
  have cn : value (limit r) t=source m := (compose_value _ _ t).trans (congrArg source (parameterization m).symm)
  have cl : value (lower r) t=request m := compose_value _ _ t
  have cu : value (upper r) t=9*request m-1 := by
    rw [←cl]
    change 9*(lower r).1-1+(9*(lower r).2)*t=9*((lower r).1+(lower r).2*t)-1
    change 0<(lower r).1 at positive
    rw [Nat.mul_add,Nat.mul_assoc]
    omega
  rw [cl] at lo
  rw [cu] at hi
  rw [cn] at n
  rcases pay with ⟨meeting,paid⟩ | ⟨meeting,paid⟩
  · change stop r.leftClock (lower r)=stop r.ownerClock (limit r) at meeting
    have ⟨hp,hs,hu⟩ := funded_value _ _ t paid
    exact ⟨_,hp,cn ▸ hs,hu,Or.inl ⟨lo.trans ((congrArg (fun f => value f t) meeting).trans n.symm),hi⟩⟩
  · change stop r.rightClock (upper r)=stop r.ownerClock (limit r) at meeting
    have ⟨hp,hs,hu⟩ := funded_value _ _ t paid
    exact ⟨_,hp,cn ▸ hs,hu,Or.inr ⟨hi.trans ((congrArg (fun f => value f t) meeting).trans n.symm),lo⟩⟩

/-- For every original parameter, its one selected comparison is equivalent to the source goal. -/
theorem owner_iff_request {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (m : ℕ) (earlier : ∀ y, 0<y → y<source m → y%3≠0 → (P y ↔ P 1)) :
    (P (source m) ↔ P 1) ↔ (P (request m) ↔ P (9*request m-1)) := by
  let r := rows[selected m]
  obtain ⟨v,pos,small,unit,pair⟩ := clocks m
  have lo := transport inv r.leftClock (request m)
  have hi := transport inv r.rightClock (9*request m-1)
  have hn := transport inv r.ownerClock (source m)
  have hv := earlier v pos small unit
  rcases pair with ⟨meet,donor⟩ | ⟨meet,donor⟩
  · rw [meet] at lo
    rw [donor] at hi
    exact ⟨fun h => lo.trans (hn.symm.trans (h.trans (hv.symm.trans hi.symm))),
      fun h => hn.trans (lo.symm.trans (h.trans (hi.trans hv)))⟩
  · rw [meet] at hi
    rw [donor] at lo
    exact ⟨fun h => lo.trans (hv.trans (h.symm.trans (hn.trans hi.symm))),
      fun h => hn.trans (hi.symm.trans (h.symm.trans (lo.trans hv)))⟩

#print axioms partition
#print axioms original_leaf
#print axioms clocks
#print axioms owner_iff_request
end CollatzConjecture.OneFamilyOwnerBoundary
