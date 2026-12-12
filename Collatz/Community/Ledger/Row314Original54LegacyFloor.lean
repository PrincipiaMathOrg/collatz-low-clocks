import Collatz.Community.Ledger.Row314Original54FloorScreen
import Collatz.Community.Ledger.Row314FloorOrigins

namespace CollatzConjecture.Row314Original54LegacyFloor
open Original54Crossed (B)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor parent)
open Row314FootRank (Foot)
open ThreeHeightSixGateCertificates (Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private theorem lift_phase {a m j k : ℕ} (small : a + 9*j < 9*m)
    (on : Nat.ModEq m k j) : (a + 9*k) % (9*m) = a + 9*j := by
  have lifted : (a+9*k)%(9*m)=(a+9*j)%(9*m) := (on.mul_left' 9).add_left a
  exact lifted.trans (Nat.mod_eq_of_lt small)

private theorem origin_phase {A S M R m j k : ℕ} (pos : 0<M)
    (period : M / Nat.gcd M S = m) (start : Nat.ModEq M (A+S*j) R)
    (hit : Nat.ModEq M (A+S*k) R) : Nat.ModEq m k j :=
  period ▸ (Nat.ModEq.add_left_cancel' A (hit.trans start.symm)).cancel_left_div_gcd pos

private theorem no_origin {A S M R k : ℕ} (off : Avoids A S M (R%M))
    (hit : Nat.ModEq M (A+S*k) R) : False := (avoids_at off k) hit

private theorem parent127 (u : ℕ) : parent (127+288*u)=36658+82944*u := by
  change 82+288*(127+288*u)=36658+82944*u
  ring

private theorem parent226 (u : ℕ) : parent (226+512*u)=65170+147456*u := by
  change 82+288*(226+512*u)=65170+147456*u
  ring

private theorem index_of_reduced {D C q u r : ℕ} (line : D+C*q=9*u)
    (unique : ∀ a : Fin 9, (D+C*a.val)%9=0 → a.val=r) : q=r+9*(q/9) := by
  have qmod : Nat.ModEq 9 q (q%9) := by simp [Nat.ModEq]
  have same : (D+C*q)%9=(D+C*(q%9))%9 := (qmod.mul_left C).add_left D
  have zero : (D+C*(q%9))%9=0 := by rw [←same,line]; simp
  have remainder : q%9=r := unique ⟨q%9,Nat.mod_lt _ (by decide)⟩ zero
  exact (Nat.mod_add_div q 9).symm.trans (congrArg (fun x => x+9*(q/9)) remainder)

private theorem flat_at {A S M R : ℕ} (residue : A%M=R) (flat : S%M=0) (k : ℕ) :
    (A+S*k)%M=R := by
  rw [Nat.add_mod,Nat.mul_mod,flat,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,residue]

/-- Phases separated already at their greatest common divisor cannot overlap. -/
def Separated (p q : ℕ × ℕ) : Prop :=
  p.2 % Nat.gcd p.1 q.1 ≠ q.2 % Nat.gcd p.1 q.1

instance (p q : ℕ × ℕ) : Decidable (Separated p q) := by
  unfold Separated
  infer_instance

theorem separated_no_overlap {p q : ℕ × ℕ} (separated : Separated p q) (x : ℕ) :
    ¬(x%p.1=p.2 ∧ x%q.1=q.2) := by
  rintro ⟨left,right⟩
  have l := congrArg (fun y : ℕ => y%Nat.gcd p.1 q.1) left
  have r := congrArg (fun y : ℕ => y%Nat.gcd p.1 q.1) right
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)] at l
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)] at r
  exact separated (l.symm.trans r)


def phases18 : List (ℕ × ℕ) := [(1594323,11657), (43046721,23408300), (129140163,36223310), (129140163,100724060), (1162261467,270514046)]

theorem phases18_disjoint : phases18.Pairwise Separated := by decide +kernel

private theorem address18 {q u : ℕ} (address : B 18 q=parent (127+288*u)) :
    q=2+9*(q/9) ∧ u=4931517+16777216*(q/9) := by
  rw [parent127] at address
  change 99802137394+154618822656*q=36658+82944*u at address
  have scaled : 36658+9216*(10829221+16777216*q)=36658+9216*(9*u) := by
    calc
      _ = 99802137394+154618822656*q := by ring
      _ = 36658+82944*u := address
      _ = _ := by ring
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0<9216) (Nat.add_left_cancel scaled)
  have index := index_of_reduced (r:=2) reduced (by decide +kernel)
  refine ⟨index, Nat.eq_of_mul_eq_mul_left (by decide : 0<9) (reduced.symm.trans ?_)⟩
  calc
    10829221+16777216*q = 10829221+16777216*(2+9*(q/9)) :=
      congrArg (fun q => 10829221+16777216*q) index
    _ = _ := by ring

theorem floor18 (q : ℕ) : Floor LowDonors (B 18 q) ↔ q%1594323=11657 ∨ q%43046721=23408300 ∨ q%129140163=36223310 ∨ q%129140163=100724060 ∨ q%1162261467=270514046 := by
  constructor
  · intro floor
    obtain low | ⟨u,address,⟨origin,member,con⟩⟩ := (Row314FloorOrigins.floor_iff _).mp floor
    · exact (Row314Original54FloorScreen.no_low 18 (by decide) q low).elim
    obtain ⟨index,actual⟩ := address18 address
    rw [actual] at con
    have phases : let k:=q/9; (2+9*k)%1594323=11657 ∨ (2+9*k)%43046721=23408300 ∨ (2+9*k)%129140163=36223310 ∨ (2+9*k)%129140163=100724060 ∨ (2+9*k)%1162261467=270514046 := by
      dsimp only
      simp only [Row314FloorOrigins.classes,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 12288 (5269%12288)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 16384 (2364%16384)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 73728 (72737%73728)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 165888 (139684%165888)) con).elim
      · have phase := origin_phase (m:=177147) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 177147 (4931517+16777216*1295) 95159) con
        exact Or.inl (lift_phase (a:=2) (by decide +kernel) phase)
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 497664 (230984%497664)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 1990656 (1599121%1990656)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 3538944 (53510%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 3538944 (1488471%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 4478976 (3737057%4478976)) con).elim
      · have phase := origin_phase (m:=4782969) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 4782969 (4931517+16777216*2600922) 3629481) con
        exact Or.inr (Or.inl (lift_phase (a:=2) (by decide +kernel) phase))
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 5971968 (3098257%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 5971968 (3262097%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 5971968 (4351633%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 6718464 (3928273%6718464)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 10616832 (1095255%10616832)) con).elim
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (4931517+16777216*11191562) 4082501) con
        exact Or.inr (Or.inr (Or.inr (Or.inl (lift_phase (a:=2) (by decide +kernel) phase))))
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (4931517+16777216*4024812) 6760608) con
        exact Or.inr (Or.inr (Or.inl (lift_phase (a:=2) (by decide +kernel) phase)))
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 31850496 (10925655%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 31850496 (21542487%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 53747712 (26494609%53747712)) con).elim
      · have phase := origin_phase (m:=129140163) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 129140163 (4931517+16777216*30057116) 88087904) con
        exact Or.inr (Or.inr (Or.inr (Or.inr (lift_phase (a:=2) (by decide +kernel) phase))))
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 362797056 (86207729%362797056)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 644972544 (578382961%644972544)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 4931517 16777216 1719926784 (203138460%1719926784)) con).elim
    rw [index]
    exact phases
  · intro on
    rcases on with side|side|side|side|side
    · have phase : q=11657+1594323*(q/1594323) :=
        (Nat.mod_add_div q 1594323).symm.trans (congrArg (fun x => x+1594323*(q/1594323)) side)
      refine Or.inr (Or.inl ⟨21731426237+2972033482752*(q/1594323), ?_, ?_⟩)
      · rw [parent127]
        change 99802137394+154618822656*q=36658+82944*(21731426237+2972033482752*(q/1594323))
        calc
          99802137394+154618822656*q = 99802137394+154618822656*(11657+1594323*(q/1594323)) := congrArg (fun q => 99802137394+154618822656*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b729_54
        refine ⟨gs, .of729_54, gs[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(21731426237+2972033482752*(q/1594323)))%13060694016=14031830674%13060694016
        rw [parent226]
        have payer : 65170+147456*(21731426237+2972033482752*(q/1594323))=3204429187268242+438244169232678912*(q/1594323) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=23408300+43046721*(q/43046721) :=
        (Nat.mod_add_div q 43046721).symm.trans (congrArg (fun x => x+43046721*(q/43046721)) side)
      refine Or.inr (Or.inl ⟨43636235124669+80244904034304*(q/43046721), ?_, ?_⟩)
      · rw [parent127]
        change 99802137394+154618822656*q=36658+82944*(43636235124669+80244904034304*(q/43046721))
        calc
          99802137394+154618822656*q = 99802137394+154618822656*(23408300+43046721*(q/43046721)) := congrArg (fun q => 99802137394+154618822656*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b6561_858
        refine ⟨gs, .of6561_858, gs[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(43636235124669+80244904034304*(q/43046721)))%5509980288=6230707858%5509980288
        rw [parent226]
        have payer : 65170+147456*(43636235124669+80244904034304*(q/43046721))=6434424686543257234+11832592569282330624*(q/43046721) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=36223310+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨67525145214909+240734712102912*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 99802137394+154618822656*q=36658+82944*(67525145214909+240734712102912*(q/129140163))
        calc
          99802137394+154618822656*q = 99802137394+154618822656*(36223310+129140163*(q/129140163)) := congrArg (fun q => 99802137394+154618822656*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b2187_674
        refine ⟨gs, .of2187_674, gs[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(67525145214909+240734712102912*(q/129140163)))%16529940864=21625767442%16529940864
        rw [parent226]
        have payer : 65170+147456*(67525145214909+240734712102912*(q/129140163))=9956987812809686674+35497777707846991872*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=100724060+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨187763257982909+240734712102912*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 99802137394+154618822656*q=36658+82944*(187763257982909+240734712102912*(q/129140163))
        calc
          99802137394+154618822656*q = 99802137394+154618822656*(100724060+129140163*(q/129140163)) := congrArg (fun q => 99802137394+154618822656*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b243_203
        refine ⟨gs, .of243_203, gs[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(187763257982909+240734712102912*(q/129140163)))%8264970432=15176431954%8264970432
        rw [parent226]
        have payer : 65170+147456*(187763257982909+240734712102912*(q/129140163))=27686818969127894674+35497777707846991872*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=270514046+1162261467*(q/1162261467) :=
        (Nat.mod_add_div q 1162261467).symm.trans (congrArg (fun x => x+1162261467*(q/1162261467)) side)
      refine Or.inr (Or.inl ⟨504274732400573+2166612408926208*(q/1162261467), ?_, ?_⟩)
      · rw [parent127]
        change 99802137394+154618822656*q=36658+82944*(504274732400573+2166612408926208*(q/1162261467))
        calc
          99802137394+154618822656*q = 99802137394+154618822656*(270514046+1162261467*(q/1162261467)) := congrArg (fun q => 99802137394+154618822656*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b19683_12894
        refine ⟨gs, .of19683_12894, gs[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(504274732400573+2166612408926208*(q/1162261467)))%297538935552=492454744210%297538935552
        rw [parent226]
        have payer : 65170+147456*(504274732400573+2166612408926208*(q/1162261467))=74358334940858957458+319479999370622926848*(q/1162261467) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _


def phases20 : List (ℕ × ℕ) := [(1594323,613428), (43046721,37528350), (129140163,36111579), (129140163,8681838), (1162261467,486313134)]

theorem phases20_disjoint : phases20.Pairwise Separated := by decide +kernel

private theorem address20 {q u : ℕ} (address : B 20 q=parent (127+288*u)) :
    q=6+9*(q/9) ∧ u=12292315402+17179869184*(q/9) := by
  rw [parent127] at address
  change 69595762341682+158329674399744*q=36658+82944*u at address
  have scaled : 36658+9216*(7551623514+17179869184*q)=36658+9216*(9*u) := by
    calc
      _ = 69595762341682+158329674399744*q := by ring
      _ = 36658+82944*u := address
      _ = _ := by ring
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0<9216) (Nat.add_left_cancel scaled)
  have index := index_of_reduced (r:=6) reduced (by decide +kernel)
  refine ⟨index, Nat.eq_of_mul_eq_mul_left (by decide : 0<9) (reduced.symm.trans ?_)⟩
  calc
    7551623514+17179869184*q = 7551623514+17179869184*(6+9*(q/9)) :=
      congrArg (fun q => 7551623514+17179869184*q) index
    _ = _ := by ring

theorem floor20 (q : ℕ) : Floor LowDonors (B 20 q) ↔ q%1594323=613428 ∨ q%43046721=37528350 ∨ q%129140163=36111579 ∨ q%129140163=8681838 ∨ q%1162261467=486313134 := by
  constructor
  · intro floor
    obtain low | ⟨u,address,⟨origin,member,con⟩⟩ := (Row314FloorOrigins.floor_iff _).mp floor
    · exact (Row314Original54FloorScreen.no_low 20 (by decide) q low).elim
    obtain ⟨index,actual⟩ := address20 address
    rw [actual] at con
    have phases : let k:=q/9; (6+9*k)%1594323=613428 ∨ (6+9*k)%43046721=37528350 ∨ (6+9*k)%129140163=36111579 ∨ (6+9*k)%129140163=8681838 ∨ (6+9*k)%1162261467=486313134 := by
      dsimp only
      simp only [Row314FloorOrigins.classes,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 12288 (5269%12288)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 16384 (2364%16384)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 73728 (72737%73728)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 165888 (139684%165888)) con).elim
      · have phase := origin_phase (m:=177147) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 177147 (12292315402+17179869184*68158) 95159) con
        exact Or.inl (lift_phase (a:=6) (by decide +kernel) phase)
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 497664 (230984%497664)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 1990656 (1599121%1990656)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 3538944 (53510%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 3538944 (1488471%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 4478976 (3737057%4478976)) con).elim
      · have phase := origin_phase (m:=4782969) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 4782969 (12292315402+17179869184*4169816) 3629481) con
        exact Or.inr (Or.inl (lift_phase (a:=6) (by decide +kernel) phase))
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 5971968 (3098257%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 5971968 (3262097%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 5971968 (4351633%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 6718464 (3928273%6718464)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 10616832 (1095255%10616832)) con).elim
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (12292315402+17179869184*964648) 4082501) con
        exact Or.inr (Or.inr (Or.inr (Or.inl (lift_phase (a:=6) (by decide +kernel) phase))))
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (12292315402+17179869184*4012397) 6760608) con
        exact Or.inr (Or.inr (Or.inl (lift_phase (a:=6) (by decide +kernel) phase)))
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 31850496 (10925655%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 31850496 (21542487%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 53747712 (26494609%53747712)) con).elim
      · have phase := origin_phase (m:=129140163) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 129140163 (12292315402+17179869184*54034792) 88087904) con
        exact Or.inr (Or.inr (Or.inr (Or.inr (lift_phase (a:=6) (by decide +kernel) phase))))
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 362797056 (86207729%362797056)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 644972544 (578382961%644972544)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 12292315402 17179869184 1719926784 (203138460%1719926784)) con).elim
    rw [index]
    exact phases
  · intro on
    rcases on with side|side|side|side|side
    · have phase : q=613428+1594323*(q/1594323) :=
        (Nat.mod_add_div q 1594323).symm.trans (congrArg (fun x => x+1594323*(q/1594323)) side)
      refine Or.inr (Or.inl ⟨1170957816158474+3043362286338048*(q/1594323), ?_, ?_⟩)
      · rw [parent127]
        change 69595762341682+158329674399744*q=36658+82944*(1170957816158474+3043362286338048*(q/1594323))
        calc
          69595762341682+158329674399744*q = 69595762341682+158329674399744*(613428+1594323*(q/1594323)) := congrArg (fun q => 69595762341682+158329674399744*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b729_54
        refine ⟨gs, .of729_54, gs[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(1170957816158474+3043362286338048*(q/1594323)))%13060694016=14031830674%13060694016
        rw [parent226]
        have payer : 65170+147456*(1170957816158474+3043362286338048*(q/1594323))=172664755739464007314+448762029294263205888*(q/1594323) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=37528350+43046721*(q/43046721) :=
        (Nat.mod_add_div q 43046721).symm.trans (congrArg (fun x => x+43046721*(q/43046721)) side)
      refine Or.inr (Or.inl ⟨71636905693665546+82170781731127296*(q/43046721), ?_, ?_⟩)
      · rw [parent127]
        change 69595762341682+158329674399744*q=36658+82944*(71636905693665546+82170781731127296*(q/43046721))
        calc
          69595762341682+158329674399744*q = 69595762341682+158329674399744*(37528350+43046721*(q/43046721)) := congrArg (fun q => 69595762341682+158329674399744*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b6561_858
        refine ⟨gs, .of6561_858, gs[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(71636905693665546+82170781731127296*(q/43046721)))%5509980288=6230707858%5509980288
        rw [parent226]
        have payer : 65170+147456*(71636905693665546+82170781731127296*(q/43046721))=10563291565965146816146+12116574790945106558976*(q/43046721) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=36111579+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨68932467866589450+246512345193381888*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 69595762341682+158329674399744*q=36658+82944*(68932467866589450+246512345193381888*(q/129140163))
        calc
          69595762341682+158329674399744*q = 69595762341682+158329674399744*(36111579+129140163*(q/129140163)) := congrArg (fun q => 69595762341682+158329674399744*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b2187_674
        refine ⟨gs, .of2187_674, gs[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(68932467866589450+246512345193381888*(q/129140163)))%16529940864=21625767442%16529940864
        rw [parent226]
        have payer : 65170+147456*(68932467866589450+246512345193381888*(q/129140163))=10164505981735814004370+36349724372835319676928*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=8681838+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨16572538740922634+246512345193381888*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 69595762341682+158329674399744*q=36658+82944*(16572538740922634+246512345193381888*(q/129140163))
        calc
          69595762341682+158329674399744*q = 69595762341682+158329674399744*(8681838+129140163*(q/129140163)) := congrArg (fun q => 69595762341682+158329674399744*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b243_203
        refine ⟨gs, .of243_203, gs[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(16572538740922634+246512345193381888*(q/129140163)))%8264970432=15176431954%8264970432
        rw [parent226]
        have payer : 65170+147456*(16572538740922634+246512345193381888*(q/129140163))=2443720272581487984274+36349724372835319676928*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=486313134+1162261467*(q/1162261467) :=
        (Nat.mod_add_div q 1162261467).symm.trans (congrArg (fun x => x+1162261467*(q/1162261467)) side)
      refine Or.inr (Or.inl ⟨928310670236965130+2218611106740436992*(q/1162261467), ?_, ?_⟩)
      · rw [parent127]
        change 69595762341682+158329674399744*q=36658+82944*(928310670236965130+2218611106740436992*(q/1162261467))
        calc
          69595762341682+158329674399744*q = 69595762341682+158329674399744*(486313134+1162261467*(q/1162261467)) := congrArg (fun q => 69595762341682+158329674399744*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b19683_12894
        refine ⟨gs, .of19683_12894, gs[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(928310670236965130+2218611106740436992*(q/1162261467)))%297538935552=492454744210%297538935552
        rw [parent226]
        have payer : 65170+147456*(928310670236965130+2218611106740436992*(q/1162261467))=136884978190461930274450+327147519355517877092352*(q/1162261467) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _


def phases28 : List (ℕ × ℕ) := [(1594323,1303838), (43046721,16143731), (129140163,99403631), (129140163,44544149), (1162261467,354105926)]

theorem phases28_disjoint : phases28.Pairwise Separated := by decide +kernel

private theorem address28 {q u : ℕ} (address : B 28 q=parent (127+288*u)) :
    q=8+9*(q/9) ∧ u=7777193777+8589934592*(q/9) := by
  rw [parent127] at address
  change 11752863077170+79164837199872*q=36658+82944*u at address
  have scaled : 36658+9216*(1275267257+8589934592*q)=36658+9216*(9*u) := by
    calc
      _ = 11752863077170+79164837199872*q := by ring
      _ = 36658+82944*u := address
      _ = _ := by ring
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0<9216) (Nat.add_left_cancel scaled)
  have index := index_of_reduced (r:=8) reduced (by decide +kernel)
  refine ⟨index, Nat.eq_of_mul_eq_mul_left (by decide : 0<9) (reduced.symm.trans ?_)⟩
  calc
    1275267257+8589934592*q = 1275267257+8589934592*(8+9*(q/9)) :=
      congrArg (fun q => 1275267257+8589934592*q) index
    _ = _ := by ring

theorem floor28 (q : ℕ) : Floor LowDonors (B 28 q) ↔ q%1594323=1303838 ∨ q%43046721=16143731 ∨ q%129140163=99403631 ∨ q%129140163=44544149 ∨ q%1162261467=354105926 := by
  constructor
  · intro floor
    obtain low | ⟨u,address,⟨origin,member,con⟩⟩ := (Row314FloorOrigins.floor_iff _).mp floor
    · exact (Row314Original54FloorScreen.no_low 28 (by decide) q low).elim
    obtain ⟨index,actual⟩ := address28 address
    rw [actual] at con
    have phases : let k:=q/9; (8+9*k)%1594323=1303838 ∨ (8+9*k)%43046721=16143731 ∨ (8+9*k)%129140163=99403631 ∨ (8+9*k)%129140163=44544149 ∨ (8+9*k)%1162261467=354105926 := by
      dsimp only
      simp only [Row314FloorOrigins.classes,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 12288 (5269%12288)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 16384 (2364%16384)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 73728 (72737%73728)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 165888 (139684%165888)) con).elim
      · have phase := origin_phase (m:=177147) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 177147 (7777193777+8589934592*144870) 95159) con
        exact Or.inl (lift_phase (a:=8) (by decide +kernel) phase)
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 497664 (230984%497664)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 1990656 (1599121%1990656)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 3538944 (53510%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 3538944 (1488471%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 4478976 (3737057%4478976)) con).elim
      · have phase := origin_phase (m:=4782969) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 4782969 (7777193777+8589934592*1793747) 3629481) con
        exact Or.inr (Or.inl (lift_phase (a:=8) (by decide +kernel) phase))
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 5971968 (3098257%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 5971968 (3262097%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 5971968 (4351633%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 6718464 (3928273%6718464)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 10616832 (1095255%10616832)) con).elim
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (7777193777+8589934592*4949349) 4082501) con
        exact Or.inr (Or.inr (Or.inr (Or.inl (lift_phase (a:=8) (by decide +kernel) phase))))
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (7777193777+8589934592*11044847) 6760608) con
        exact Or.inr (Or.inr (Or.inl (lift_phase (a:=8) (by decide +kernel) phase)))
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 31850496 (10925655%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 31850496 (21542487%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 53747712 (26494609%53747712)) con).elim
      · have phase := origin_phase (m:=129140163) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 129140163 (7777193777+8589934592*39345102) 88087904) con
        exact Or.inr (Or.inr (Or.inr (Or.inr (lift_phase (a:=8) (by decide +kernel) phase))))
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 362797056 (86207729%362797056)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 644972544 (578382961%644972544)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 7777193777 8589934592 1719926784 (203138460%1719926784)) con).elim
    rw [index]
    exact phases
  · intro on
    rcases on with side|side|side|side|side
    · have phase : q=1303838+1594323*(q/1594323) :=
        (Nat.mod_add_div q 1594323).symm.trans (congrArg (fun x => x+1594323*(q/1594323)) side)
      refine Or.inr (Or.inl ⟨1244431601536817+1521681143169024*(q/1594323), ?_, ?_⟩)
      · rw [parent127]
        change 11752863077170+79164837199872*q=36658+82944*(1244431601536817+1521681143169024*(q/1594323))
        calc
          11752863077170+79164837199872*q = 11752863077170+79164837199872*(1303838+1594323*(q/1594323)) := congrArg (fun q => 11752863077170+79164837199872*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b729_54
        refine ⟨gs, .of729_54, gs[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(1244431601536817+1521681143169024*(q/1594323)))%13060694016=14031830674%13060694016
        rw [parent226]
        have payer : 65170+147456*(1244431601536817+1521681143169024*(q/1594323))=183498906236212952722+224381014647131602944*(q/1594323) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=16143731+43046721*(q/43046721) :=
        (Nat.mod_add_div q 43046721).symm.trans (congrArg (fun x => x+43046721*(q/43046721)) side)
      refine Or.inr (Or.inl ⟨15408177181790001+41085390865563648*(q/43046721), ?_, ?_⟩)
      · rw [parent127]
        change 11752863077170+79164837199872*q=36658+82944*(15408177181790001+41085390865563648*(q/43046721))
        calc
          11752863077170+79164837199872*q = 11752863077170+79164837199872*(16143731+43046721*(q/43046721)) := congrArg (fun q => 11752863077170+79164837199872*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b6561_858
        refine ⟨gs, .of6561_858, gs[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(15408177181790001+41085390865563648*(q/43046721)))%5509980288=6230707858%5509980288
        rw [parent226]
        have payer : 65170+147456*(15408177181790001+41085390865563648*(q/43046721))=2272028174518026452626+6058287395472553279488*(q/43046721) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=99403631+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨94874521085841201+123256172596690944*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 11752863077170+79164837199872*q=36658+82944*(94874521085841201+123256172596690944*(q/129140163))
        calc
          11752863077170+79164837199872*q = 11752863077170+79164837199872*(99403631+129140163*(q/129140163)) := congrArg (fun q => 11752863077170+79164837199872*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b2187_674
        refine ⟨gs, .of2187_674, gs[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(94874521085841201+123256172596690944*(q/129140163)))%16529940864=21625767442%16529940864
        rw [parent226]
        have payer : 65170+147456*(94874521085841201+123256172596690944*(q/129140163))=13989817381233800199826+18174862186417659838464*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=44544149+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨42514591960174385+123256172596690944*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 11752863077170+79164837199872*q=36658+82944*(42514591960174385+123256172596690944*(q/129140163))
        calc
          11752863077170+79164837199872*q = 11752863077170+79164837199872*(44544149+129140163*(q/129140163)) := congrArg (fun q => 11752863077170+79164837199872*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b243_203
        refine ⟨gs, .of243_203, gs[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(42514591960174385+123256172596690944*(q/129140163)))%8264970432=15176431954%8264970432
        rw [parent226]
        have payer : 65170+147456*(42514591960174385+123256172596690944*(q/129140163))=6269031672079474179730+18174862186417659838464*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=354105926+1162261467*(q/1162261467) :=
        (Nat.mod_add_div q 1162261467).symm.trans (congrArg (fun x => x+1162261467*(q/1162261467)) side)
      refine Or.inr (Or.inl ⟨337971860472762161+1109305553370218496*(q/1162261467), ?_, ?_⟩)
      · rw [parent127]
        change 11752863077170+79164837199872*q=36658+82944*(337971860472762161+1109305553370218496*(q/1162261467))
        calc
          11752863077170+79164837199872*q = 11752863077170+79164837199872*(354105926+1162261467*(q/1162261467)) := congrArg (fun q => 11752863077170+79164837199872*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b19683_12894
        refine ⟨gs, .of19683_12894, gs[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(337971860472762161+1109305553370218496*(q/1162261467)))%297538935552=492454744210%297538935552
        rw [parent226]
        have payer : 65170+147456*(337971860472762161+1109305553370218496*(q/1162261467))=49835978657871617277586+163573759677758938546176*(q/1162261467) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _


def phases31 : List (ℕ × ℕ) := [(1594323,1337211), (43046721,30774267), (129140163,51152652), (129140163,128837448), (1162261467,797369382)]

theorem phases31_disjoint : phases31.Pairwise Separated := by decide +kernel

private theorem address31 {q u : ℕ} (address : B 31 q=parent (127+288*u)) :
    q=0+9*(q/9) ∧ u=44092696+1073741824*(q/9) := by
  rw [parent127] at address
  change 3657224613682+9895604649984*q=36658+82944*u at address
  have scaled : 36658+9216*(396834264+1073741824*q)=36658+9216*(9*u) := by
    calc
      _ = 3657224613682+9895604649984*q := by ring
      _ = 36658+82944*u := address
      _ = _ := by ring
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0<9216) (Nat.add_left_cancel scaled)
  have index := index_of_reduced (r:=0) reduced (by decide +kernel)
  refine ⟨index, Nat.eq_of_mul_eq_mul_left (by decide : 0<9) (reduced.symm.trans ?_)⟩
  calc
    396834264+1073741824*q = 396834264+1073741824*(0+9*(q/9)) :=
      congrArg (fun q => 396834264+1073741824*q) index
    _ = _ := by ring

theorem floor31 (q : ℕ) : Floor LowDonors (B 31 q) ↔ q%1594323=1337211 ∨ q%43046721=30774267 ∨ q%129140163=51152652 ∨ q%129140163=128837448 ∨ q%1162261467=797369382 := by
  constructor
  · intro floor
    obtain low | ⟨u,address,⟨origin,member,con⟩⟩ := (Row314FloorOrigins.floor_iff _).mp floor
    · exact (Row314Original54FloorScreen.no_low 31 (by decide) q low).elim
    obtain ⟨index,actual⟩ := address31 address
    rw [actual] at con
    have phases : let k:=q/9; (0+9*k)%1594323=1337211 ∨ (0+9*k)%43046721=30774267 ∨ (0+9*k)%129140163=51152652 ∨ (0+9*k)%129140163=128837448 ∨ (0+9*k)%1162261467=797369382 := by
      dsimp only
      simp only [Row314FloorOrigins.classes,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 12288 (5269%12288)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 16384 (2364%16384)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 73728 (72737%73728)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 165888 (139684%165888)) con).elim
      · have phase := origin_phase (m:=177147) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 177147 (44092696+1073741824*148579) 95159) con
        exact Or.inl (lift_phase (a:=0) (by decide +kernel) phase)
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 497664 (230984%497664)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 1990656 (1599121%1990656)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 3538944 (53510%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 3538944 (1488471%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 4478976 (3737057%4478976)) con).elim
      · have phase := origin_phase (m:=4782969) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 4782969 (44092696+1073741824*3419363) 3629481) con
        exact Or.inr (Or.inl (lift_phase (a:=0) (by decide +kernel) phase))
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 5971968 (3098257%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 5971968 (3262097%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 5971968 (4351633%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 6718464 (3928273%6718464)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 10616832 (1095255%10616832)) con).elim
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (44092696+1073741824*14315272) 4082501) con
        exact Or.inr (Or.inr (Or.inr (Or.inl (lift_phase (a:=0) (by decide +kernel) phase))))
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (44092696+1073741824*5683628) 6760608) con
        exact Or.inr (Or.inr (Or.inl (lift_phase (a:=0) (by decide +kernel) phase)))
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 31850496 (10925655%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 31850496 (21542487%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 53747712 (26494609%53747712)) con).elim
      · have phase := origin_phase (m:=129140163) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 129140163 (44092696+1073741824*88596598) 88087904) con
        exact Or.inr (Or.inr (Or.inr (Or.inr (lift_phase (a:=0) (by decide +kernel) phase))))
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 362797056 (86207729%362797056)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 644972544 (578382961%644972544)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 44092696 1073741824 1719926784 (203138460%1719926784)) con).elim
    rw [index]
    exact phases
  · intro on
    rcases on with side|side|side|side|side
    · have phase : q=1337211+1594323*(q/1594323) :=
        (Nat.mod_add_div q 1594323).symm.trans (congrArg (fun x => x+1594323*(q/1594323)) side)
      refine Or.inr (Or.inl ⟨159535530560792+190210142896128*(q/1594323), ?_, ?_⟩)
      · rw [parent127]
        change 3657224613682+9895604649984*q=36658+82944*(159535530560792+190210142896128*(q/1594323))
        calc
          3657224613682+9895604649984*q = 3657224613682+9895604649984*(1337211+1594323*(q/1594323)) := congrArg (fun q => 3657224613682+9895604649984*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b729_54
        refine ⟨gs, .of729_54, gs[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(159535530560792+190210142896128*(q/1594323)))%13060694016=14031830674%13060694016
        rw [parent226]
        have payer : 65170+147456*(159535530560792+190210142896128*(q/1594323))=23524471194372210322+28047626830891450368*(q/1594323) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=30774267+43046721*(q/43046721) :=
        (Nat.mod_add_div q 43046721).symm.trans (congrArg (fun x => x+43046721*(q/43046721)) side)
      refine Or.inr (Or.inl ⟨3671513108630808+5135673858195456*(q/43046721), ?_, ?_⟩)
      · rw [parent127]
        change 3657224613682+9895604649984*q=36658+82944*(3671513108630808+5135673858195456*(q/43046721))
        calc
          3657224613682+9895604649984*q = 3657224613682+9895604649984*(30774267+43046721*(q/43046721)) := congrArg (fun q => 3657224613682+9895604649984*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b6561_858
        refine ⟨gs, .of6561_858, gs[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(3671513108630808+5135673858195456*(q/43046721)))%5509980288=6230707858%5509980288
        rw [parent226]
        have payer : 65170+147456*(3671513108630808+5135673858195456*(q/43046721))=541386636946264489618+757285924434069159936*(q/43046721) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=51152652+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨6102749139750168+15407021574586368*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 3657224613682+9895604649984*q=36658+82944*(6102749139750168+15407021574586368*(q/129140163))
        calc
          3657224613682+9895604649984*q = 3657224613682+9895604649984*(51152652+129140163*(q/129140163)) := congrArg (fun q => 3657224613682+9895604649984*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b2187_674
        refine ⟨gs, .of2187_674, gs[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(6102749139750168+15407021574586368*(q/129140163)))%16529940864=21625767442%16529940864
        rw [parent226]
        have payer : 65170+147456*(6102749139750168+15407021574586368*(q/129140163))=899886977151000837778+2271857773302207479808*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=128837448+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨15370906312428824+15407021574586368*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 3657224613682+9895604649984*q=36658+82944*(15370906312428824+15407021574586368*(q/129140163))
        calc
          3657224613682+9895604649984*q = 3657224613682+9895604649984*(128837448+129140163*(q/129140163)) := congrArg (fun q => 3657224613682+9895604649984*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b243_203
        refine ⟨gs, .of243_203, gs[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(15370906312428824+15407021574586368*(q/129140163)))%8264970432=15176431954%8264970432
        rw [parent226]
        have payer : 65170+147456*(15370906312428824+15407021574586368*(q/129140163))=2266532361205504736914+2271857773302207479808*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=797369382+1162261467*(q/1162261467) :=
        (Nat.mod_add_div q 1162261467).symm.trans (congrArg (fun x => x+1162261467*(q/1162261467)) side)
      refine Or.inr (Or.inl ⟨95129872780807448+138663194171277312*(q/1162261467), ?_, ?_⟩)
      · rw [parent127]
        change 3657224613682+9895604649984*q=36658+82944*(95129872780807448+138663194171277312*(q/1162261467))
        calc
          3657224613682+9895604649984*q = 3657224613682+9895604649984*(797369382+1162261467*(q/1162261467)) := congrArg (fun q => 3657224613682+9895604649984*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b19683_12894
        refine ⟨gs, .of19683_12894, gs[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(95129872780807448+138663194171277312*(q/1162261467)))%297538935552=492454744210%297538935552
        rw [parent226]
        have payer : 65170+147456*(95129872780807448+138663194171277312*(q/1162261467))=14027470520766743117458+20446719959719867318272*(q/1162261467) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _


def phases34 : List (ℕ × ℕ) := [(1594323,700621), (43046721,20814469), (129140163,101240827), (129140163,120662026), (1162261467,998065906)]

theorem phases34_disjoint : phases34.Pairwise Separated := by decide +kernel

private theorem address34 {q u : ℕ} (address : B 34 q=parent (127+288*u)) :
    q=7+9*(q/9) ∧ u=3773270367+4294967296*(q/9) := by
  rw [parent127] at address
  change 35893207157554+39582418599936*q=36658+82944*u at address
  have scaled : 36658+9216*(3894662231+4294967296*q)=36658+9216*(9*u) := by
    calc
      _ = 35893207157554+39582418599936*q := by ring
      _ = 36658+82944*u := address
      _ = _ := by ring
  have reduced := Nat.eq_of_mul_eq_mul_left (by decide : 0<9216) (Nat.add_left_cancel scaled)
  have index := index_of_reduced (r:=7) reduced (by decide +kernel)
  refine ⟨index, Nat.eq_of_mul_eq_mul_left (by decide : 0<9) (reduced.symm.trans ?_)⟩
  calc
    3894662231+4294967296*q = 3894662231+4294967296*(7+9*(q/9)) :=
      congrArg (fun q => 3894662231+4294967296*q) index
    _ = _ := by ring

theorem floor34 (q : ℕ) : Floor LowDonors (B 34 q) ↔ q%1594323=700621 ∨ q%43046721=20814469 ∨ q%129140163=101240827 ∨ q%129140163=120662026 ∨ q%1162261467=998065906 := by
  constructor
  · intro floor
    obtain low | ⟨u,address,⟨origin,member,con⟩⟩ := (Row314FloorOrigins.floor_iff _).mp floor
    · exact (Row314Original54FloorScreen.no_low 34 (by decide) q low).elim
    obtain ⟨index,actual⟩ := address34 address
    rw [actual] at con
    have phases : let k:=q/9; (7+9*k)%1594323=700621 ∨ (7+9*k)%43046721=20814469 ∨ (7+9*k)%129140163=101240827 ∨ (7+9*k)%129140163=120662026 ∨ (7+9*k)%1162261467=998065906 := by
      dsimp only
      simp only [Row314FloorOrigins.classes,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 12288 (5269%12288)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 16384 (2364%16384)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 73728 (72737%73728)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 165888 (139684%165888)) con).elim
      · have phase := origin_phase (m:=177147) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 177147 (3773270367+4294967296*77846) 95159) con
        exact Or.inl (lift_phase (a:=7) (by decide +kernel) phase)
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 497664 (230984%497664)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 1990656 (1599121%1990656)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 3538944 (53510%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 3538944 (1488471%3538944)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 4478976 (3737057%4478976)) con).elim
      · have phase := origin_phase (m:=4782969) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 4782969 (3773270367+4294967296*2312718) 3629481) con
        exact Or.inr (Or.inl (lift_phase (a:=7) (by decide +kernel) phase))
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 5971968 (3098257%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 5971968 (3262097%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 5971968 (4351633%5971968)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 6718464 (3928273%6718464)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 10616832 (1095255%10616832)) con).elim
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (3773270367+4294967296*13406891) 4082501) con
        exact Or.inr (Or.inr (Or.inr (Or.inl (lift_phase (a:=7) (by decide +kernel) phase))))
      · have phase := origin_phase (m:=14348907) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 14348907 (3773270367+4294967296*11248980) 6760608) con
        exact Or.inr (Or.inr (Or.inl (lift_phase (a:=7) (by decide +kernel) phase)))
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 31850496 (10925655%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 31850496 (21542487%31850496)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 53747712 (26494609%53747712)) con).elim
      · have phase := origin_phase (m:=129140163) (by decide +kernel) (by decide +kernel)
          (by decide +kernel : Nat.ModEq 129140163 (3773270367+4294967296*110896211) 88087904) con
        exact Or.inr (Or.inr (Or.inr (Or.inr (lift_phase (a:=7) (by decide +kernel) phase))))
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 362797056 (86207729%362797056)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 644972544 (578382961%644972544)) con).elim
      · exact (no_origin (by decide +kernel : Avoids 3773270367 4294967296 1719926784 (203138460%1719926784)) con).elim
    rw [index]
    exact phases
  · intro on
    rcases on with side|side|side|side|side
    · have phase : q=700621+1594323*(q/1594323) :=
        (Nat.mod_add_div q 1594323).symm.trans (congrArg (fun x => x+1594323*(q/1594323)) side)
      refine Or.inr (Or.inl ⟨334349797394783+760840571584512*(q/1594323), ?_, ?_⟩)
      · rw [parent127]
        change 35893207157554+39582418599936*q=36658+82944*(334349797394783+760840571584512*(q/1594323))
        calc
          35893207157554+39582418599936*q = 35893207157554+39582418599936*(700621+1594323*(q/1594323)) := congrArg (fun q => 35893207157554+39582418599936*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b729_54
        refine ⟨gs, .of729_54, gs[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(334349797394783+760840571584512*(q/1594323)))%13060694016=14031830674%13060694016
        rw [parent226]
        have payer : 65170+147456*(334349797394783+760840571584512*(q/1594323))=49301883724645187218+112190507323565801472*(q/1594323) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=20814469+43046721*(q/43046721) :=
        (Nat.mod_add_div q 43046721).symm.trans (congrArg (fun x => x+43046721*(q/43046721)) side)
      refine Or.inr (Or.inl ⟨9933051948140895+20542695432781824*(q/43046721), ?_, ?_⟩)
      · rw [parent127]
        change 35893207157554+39582418599936*q=36658+82944*(9933051948140895+20542695432781824*(q/43046721))
        calc
          35893207157554+39582418599936*q = 35893207157554+39582418599936*(20814469+43046721*(q/43046721)) := congrArg (fun q => 35893207157554+39582418599936*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b6561_858
        refine ⟨gs, .of6561_858, gs[12]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(9933051948140895+20542695432781824*(q/43046721)))%5509980288=6230707858%5509980288
        rw [parent226]
        have payer : 65170+147456*(9933051948140895+20542695432781824*(q/43046721))=1464688108065063878290+3029143697736276639744*(q/43046721) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=101240827+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨48314004986628447+61628086298345472*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 35893207157554+39582418599936*q=36658+82944*(48314004986628447+61628086298345472*(q/129140163))
        calc
          35893207157554+39582418599936*q = 35893207157554+39582418599936*(101240827+129140163*(q/129140163)) := congrArg (fun q => 35893207157554+39582418599936*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b2187_674
        refine ⟨gs, .of2187_674, gs[6]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(48314004986628447+61628086298345472*(q/129140163)))%16529940864=21625767442%16529940864
        rw [parent226]
        have payer : 65170+147456*(48314004986628447+61628086298345472*(q/129140163))=7124189919308284346002+9087431093208829919232*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=120662026+129140163*(q/129140163) :=
        (Nat.mod_add_div q 129140163).symm.trans (congrArg (fun x => x+129140163*(q/129140163)) side)
      refine Or.inr (Or.inl ⟨57582162159307103+61628086298345472*(q/129140163), ?_, ?_⟩)
      · rw [parent127]
        change 35893207157554+39582418599936*q=36658+82944*(57582162159307103+61628086298345472*(q/129140163))
        calc
          35893207157554+39582418599936*q = 35893207157554+39582418599936*(120662026+129140163*(q/129140163)) := congrArg (fun q => 35893207157554+39582418599936*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b243_203
        refine ⟨gs, .of243_203, gs[4]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(57582162159307103+61628086298345472*(q/129140163)))%8264970432=15176431954%8264970432
        rw [parent226]
        have payer : 65170+147456*(57582162159307103+61628086298345472*(q/129140163))=8490835303362788245138+9087431093208829919232*(q/129140163) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _
    · have phase : q=998065906+1162261467*(q/1162261467) :=
        (Nat.mod_add_div q 1162261467).symm.trans (congrArg (fun x => x+1162261467*(q/1162261467)) side)
      refine Or.inr (Or.inl ⟨476295603268585823+554652776685109248*(q/1162261467), ?_, ?_⟩)
      · rw [parent127]
        change 35893207157554+39582418599936*q=36658+82944*(476295603268585823+554652776685109248*(q/1162261467))
        calc
          35893207157554+39582418599936*q = 35893207157554+39582418599936*(998065906+1162261467*(q/1162261467)) := congrArg (fun q => 35893207157554+39582418599936*q) phase
          _ = _ := by ring
      · let gs := Row314FootRank.b19683_12894
        refine ⟨gs, .of19683_12894, gs[7]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
        change parent (226+512*(476295603268585823+554652776685109248*(q/1162261467)))%297538935552=492454744210%297538935552
        rw [parent226]
        have payer : 65170+147456*(476295603268585823+554652776685109248*(q/1162261467))=70232644475572591181458+81786879838879469273088*(q/1162261467) := by ring
        rw [payer]
        exact flat_at (by decide +kernel) (by decide +kernel) _

#print axioms separated_no_overlap
#print axioms floor18
#print axioms phases18_disjoint
#print axioms floor20
#print axioms phases20_disjoint
#print axioms floor28
#print axioms phases28_disjoint
#print axioms floor31
#print axioms phases31_disjoint
#print axioms floor34
#print axioms phases34_disjoint
end CollatzConjecture.Row314Original54LegacyFloor
