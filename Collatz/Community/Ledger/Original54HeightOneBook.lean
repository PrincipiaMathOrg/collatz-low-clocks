import Collatz.Community.Ledger.Original54HeightOne
namespace CollatzConjecture.Original54HeightOneBook
open Function
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
structure Cell where
  b : ℕ
  bs : ℕ
  d : ℕ
  ds : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  res : ℕ
  bits : ℕ

def cell : Fin 37 → Cell := ![⟨22000322386,154618822656,3915584722,27518828544,25,13,34,22,9324,16⟩,
⟨54615230290,77309411328,9720337618,13759414272,25,13,33,21,23148,15⟩,
⟨112597288786,154618822656,20039898322,27518828544,25,13,34,22,47724,16⟩,
⟨46763493202,154618822656,8322897106,27518828544,25,13,34,22,19820,16⟩,
⟨57635129170,77309411328,10257814738,13759414272,25,13,33,21,24428,15⟩,
⟨76962482002,154618822656,13697668306,27518828544,25,13,34,22,32620,16⟩,
⟨133434591058,154618822656,23748490450,27518828544,25,13,34,22,56556,16⟩,
⟨83908249426,154618822656,14933865682,27518828544,25,13,34,22,35564,16⟩,
⟨5202134866,9663676416,925868242,1719926784,24,12,30,18,2204,12⟩,
⟨41440921426,77309411328,7375593682,13759414272,24,12,33,21,17564,15⟩,
⟨99422979922,154618822656,17695154386,27518828544,24,12,34,22,42140,16⟩,
⟨31777245010,38654705664,5655666898,6879707136,24,12,32,20,13468,14⟩,
⟨17281730386,19327352832,3075776722,3439853568,24,12,31,19,7324,13⟩,
⟨3994175314,154618822656,710877394,27518828544,24,12,34,22,1692,16⟩,
⟨47480719186,154618822656,8450547922,27518828544,24,12,34,22,20124,16⟩,
⟨28153366354,77309411328,5010694354,13759414272,24,12,33,21,11932,15⟩,
⟨37817042770,38654705664,6730621138,6879707136,24,12,32,20,16028,14⟩,
⟨52916537170,77309411328,9418006738,13759414272,24,12,33,21,22428,15⟩,
⟨33589184338,154618822656,5978153170,27518828544,24,12,34,22,14236,16⟩,
⟨104103823186,154618822656,18528243922,27518828544,24,12,34,22,44124,16⟩,
⟨1427261266,19327352832,254021842,3439853568,24,12,31,19,604,13⟩,
⟨44913805138,154618822656,7993692370,27518828544,24,12,34,22,19036,16⟩,
⟨64241157970,77309411328,11433545938,13759414272,24,12,33,21,27228,15⟩,
⟨15922775890,38654705664,2833912018,6879707136,24,12,32,20,6748,14⟩,
⟨42497886034,77309411328,7563710674,13759414272,24,12,33,21,18012,15⟩,
⟨139134650194,154618822656,24762978514,27518828544,24,12,34,22,58972,16⟩,
⟨17734715218,154618822656,3156398290,27518828544,24,12,34,22,7516,16⟩,
⟨134906791762,154618822656,24010510546,27518828544,24,12,34,22,57180,16⟩,
⟨38270027602,77309411328,6811242706,13759414272,24,12,33,21,16220,15⟩,
⟨24680482642,154618822656,4392595666,27518828544,24,12,34,22,10460,16⟩,
⟨207505234,603979776,36931474,107495424,25,13,26,14,87,8⟩,
⟨120097490770,154618822656,21374773138,27518828544,25,13,34,22,50903,16⟩,
⟨28292564818,38654705664,5035468690,6879707136,25,13,32,20,11991,14⟩,
⟨134593005394,154618822656,23954663314,27518828544,25,13,34,22,57047,16⟩,
⟨76610946898,77309411328,13635102610,13759414272,25,13,33,21,32471,15⟩,
⟨18024908626,77309411328,3208046482,13759414272,25,13,33,21,7639,15⟩,
⟨76006967122,154618822656,13527607186,27518828544,25,13,34,22,32215,16⟩]
def B (v : Fin 37) (q : ℕ) := (cell v).b + (cell v).bs*q
def D (v : Fin 37) (q : ℕ) := (cell v).d + (cell v).ds*q

def pair (i j b n bs ns : ℕ) : Prop :=
  2^i*(bs/2^i)=bs ∧ 2^j*(ns/2^j)=ns ∧
  shortcutStep^[i] b=shortcutStep^[j] n ∧ shortcutSlope i b*(bs/2^i)=shortcutSlope j n*(ns/2^j)
instance (i j b n bs ns : ℕ) : Decidable (pair i j b n bs ns) := by unfold pair;infer_instance

private theorem base : ∀ v : Fin 37, let r:=cell v
    pair r.i r.j r.b r.d r.bs r.ds ∧ pair r.k r.l (9*r.b-1) (9*r.d-1) (9*r.bs) (9*r.ds) ∧
    0<r.d ∧ 5*r.d<r.b ∧ 5*r.ds≤r.bs ∧
    r.b%576=82 ∧ r.d%576=82 ∧ r.bs%576=0 ∧ r.ds%576=0 ∧
    r.b=2246482+2359296*r.res ∧ r.bs=2359296*2^r.bits := by decide +kernel

private theorem lift {i j b n bs ns : ℕ} (p : pair i j b n bs ns) (q : ℕ) :
    shortcutStep^[i] (b+bs*q)=shortcutStep^[j] (n+ns*q) := by
  obtain ⟨a,c,e,s⟩:=p
  have left : bs*q=2^i*((bs/2^i)*q) := by rw [←mul_assoc,a]
  have right : ns*q=2^j*((ns/2^j)*q) := by rw [←mul_assoc,c]
  rw [left,right,shortcutIterate_add_pow,shortcutIterate_add_pow,e,←mul_assoc,←mul_assoc,s]

theorem contacts (v : Fin 37) (q : ℕ) :
    shortcutStep^[(cell v).i] (B v q)=shortcutStep^[(cell v).j] (D v q) ∧
    shortcutStep^[(cell v).k] (9*B v q-1)=shortcutStep^[(cell v).l] (9*D v q-1) := by
  let r:=cell v
  obtain ⟨lp,hp,pos,small,_⟩:=base v
  refine ⟨lift lp q,?_⟩
  have u : 0<(cell v).b := by omega
  have e (a c : ℕ) (non : 0<a) : 9*(a+c*q)-1=(9*a-1)+(9*c)*q := by rw [Nat.mul_add,←Nat.mul_assoc];omega
  unfold B D
  rw [e _ _ u,e _ _ pos]
  exact lift hp q

theorem height_size (v : Fin 37) (q : ℕ) :
    (∃ i j : ℕ,B v q=82+576*i ∧ D v q=82+576*j) ∧ 5*D v q<B v q := by
  obtain ⟨_,_,_,small,sl,br,dr,bz,dz,_,_⟩:=base v
  have mb : B v q%576=82 := by simp [B,Nat.add_mod,Nat.mul_mod,br,bz]
  have md : D v q%576=82 := by simp [D,Nat.add_mod,Nat.mul_mod,dr,dz]
  refine ⟨⟨B v q/576,D v q/576,by omega,by omega⟩,?_⟩
  have add:=Nat.mul_le_mul_right q sl
  unfold B D
  rw [Nat.mul_add,←Nat.mul_assoc]
  omega

theorem original_index (v : Fin 37) (q : ℕ) :
    B v q=2246482+2359296*((cell v).res+2^(cell v).bits*q) := by
  have x:=(base v).2.2.2.2.2.2.2.2.2
  unfold B;rw [x.1,x.2];ring

theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (v : Fin 37) (q : ℕ)
    (donor : P (D v q) ↔ P (9*D v q-1)) : P (B v q) ↔ P (9*B v q-1) := by
  obtain ⟨low,high⟩:=contacts v q
  have l:=OriginalGate54Contacts.labels inv (cell v).i (B v q)
  have u:=OriginalGate54Contacts.labels inv (cell v).k (9*B v q-1)
  rw [low] at l
  rw [high] at u
  exact (l.trans (OriginalGate54Contacts.labels inv _ _).symm).trans
    (donor.trans ((OriginalGate54Contacts.labels inv _ _).trans u.symm))

private theorem masks : ∀ i j : Fin 37, i≠j →
    (cell i).res%2^(min (cell i).bits (cell j).bits)≠
    (cell j).res%2^(min (cell i).bits (cell j).bits) := by decide +kernel

theorem disjoint {i j : Fin 37} (ne : i≠j) (q u : ℕ) : B i q≠B j u := by
  intro same
  rw [original_index,original_index] at same
  have inner : (cell i).res+2^(cell i).bits*q=(cell j).res+2^(cell j).bits*u := by omega
  let h:=min (cell i).bits (cell j).bits
  have rem (r k t : ℕ) (le : h≤k) : (r+2^k*t)%2^h=r%2^h := by
    have pow : (2:ℕ)^k=2^h*2^(k-h) := by rw [←pow_add,Nat.add_sub_of_le le]
    rw [pow,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have mod:=congrArg (·%2^h) inner
  exact masks i j ne ((rem _ _ _ (min_le_left ..)).symm.trans
    (mod.trans (rem _ _ _ (min_le_right ..))))

theorem period_count : (∑ i : Fin 37, 2^(16-(cell i).bits) : ℕ)=343 := by decide +kernel

#print axioms disjoint
#print axioms period_count
#print axioms transfer
#print axioms original_index
#print axioms height_size
end CollatzConjecture.Original54HeightOneBook
