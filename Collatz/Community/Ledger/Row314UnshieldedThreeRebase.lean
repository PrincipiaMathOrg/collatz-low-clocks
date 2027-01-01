import Collatz.Community.Ledger.Row314UnshieldedThreeCore
namespace CollatzConjecture.Row314UnshieldedThree
open ThreeHeightSixGateCertificates (Form value)
private theorem align0_0 (t k : ℕ) (hit : value (⟨492454744210,297538935552⟩ : Form) t = value (⟨5645458,9437184⟩ : Form) k) :
      value (⟨150115762,90699264⟩ : Form) t = value (⟨81053859250,371504185344⟩ : Form) (t/4096) := by
  change 492454744210+297538935552*t=5645458+9437184*k at hit
  have eqn : (492454744210:ℤ)+297538935552*(t:ℤ)=5645458+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-892=4096*(747*(k:ℤ)+(-23551685)*(t:ℤ)+(-38979793)) := by linarith only [eqn]
  change 150115762+90699264*t=81053859250+371504185344*(t/4096)
  omega

private theorem align0_1 (t k : ℕ) (hit : value (⟨21625767442,16529940864⟩ : Form) t = value (⟨5645458,9437184⟩ : Form) k) :
      value (⟨13184434,10077696⟩ : Form) t = value (⟨72240031666,82556485632⟩ : Form) (t/8192) := by
  change 21625767442+16529940864*t=5645458+9437184*k at hit
  have eqn : (21625767442:ℤ)+16529940864*(t:ℤ)=5645458+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-7167=8192*(2627*(k:ℤ)+(-4601389)*(t:ℤ)+(-6018328)) := by linarith only [eqn]
  change 13184434+10077696*t=72240031666+82556485632*(t/8192)
  omega

private theorem align0_2 (t k : ℕ) (hit : value (⟨15176431954,8264970432⟩ : Form) t = value (⟨5645458,9437184⟩ : Form) k) :
      value (⟨2056114,1119744⟩ : Form) t = value (⟨2527078834,18345885696⟩ : Form) (t/16384) := by
  change 15176431954+8264970432*t=5645458+9437184*k at hit
  have eqn : (15176431954:ℤ)+8264970432*(t:ℤ)=5645458+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-2255=16384*(10819*(k:ℤ)+(-9475148)*(t:ℤ)+(-17392131)) := by linarith only [eqn]
  change 2056114+1119744*t=2527078834+18345885696*(t/16384)
  omega

private theorem align0_3 (t k : ℕ) (hit : value (⟨6230707858,5509980288⟩ : Form) t = value (⟨5645458,9437184⟩ : Form) k) :
      value (⟨34187698,30233088⟩ : Form) t = value (⟨86500819378,247669456896⟩ : Form) (t/8192) := by
  change 6230707858+5509980288*t=5645458+9437184*k at hit
  have eqn : (6230707858:ℤ)+5509980288*(t:ℤ)=5645458+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-2860=8192*(7881*(k:ℤ)+(-4601389)*(t:ℤ)+(-5198555)) := by linarith only [eqn]
  change 34187698+30233088*t=86500819378+247669456896*(t/8192)
  omega

private theorem align1_0 (t k : ℕ) (hit : value (⟨492454744210,297538935552⟩ : Form) t = value (⟨7668370,9437184⟩ : Form) k) :
      value (⟨150115762,90699264⟩ : Form) t = value (⟨126947686834,371504185344⟩ : Form) (t/4096) := by
  change 492454744210+297538935552*t=7668370+9437184*k at hit
  have eqn : (492454744210:ℤ)+297538935552*(t:ℤ)=7668370+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-1398=4096*(747*(k:ℤ)+(-23551685)*(t:ℤ)+(-38979633)) := by linarith only [eqn]
  change 150115762+90699264*t=126947686834+371504185344*(t/4096)
  omega

private theorem align1_1 (t k : ℕ) (hit : value (⟨21625767442,16529940864⟩ : Form) t = value (⟨7668370,9437184⟩ : Form) k) :
      value (⟨13184434,10077696⟩ : Form) t = value (⟨81471201202,82556485632⟩ : Form) (t/8192) := by
  change 21625767442+16529940864*t=7668370+9437184*k at hit
  have eqn : (21625767442:ℤ)+16529940864*(t:ℤ)=7668370+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-8083=8192*(2627*(k:ℤ)+(-4601389)*(t:ℤ)+(-6017765)) := by linarith only [eqn]
  change 13184434+10077696*t=81471201202+82556485632*(t/8192)
  omega

private theorem align1_2 (t k : ℕ) (hit : value (⟨15176431954,8264970432⟩ : Form) t = value (⟨7668370,9437184⟩ : Form) k) :
      value (⟨2056114,1119744⟩ : Form) t = value (⟨4578449842,18345885696⟩ : Form) (t/16384) := by
  change 15176431954+8264970432*t=7668370+9437184*k at hit
  have eqn : (15176431954:ℤ)+8264970432*(t:ℤ)=7668370+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-4087=16384*(10819*(k:ℤ)+(-9475148)*(t:ℤ)+(-17389812)) := by linarith only [eqn]
  change 2056114+1119744*t=4578449842+18345885696*(t/16384)
  omega

private theorem align1_3 (t k : ℕ) (hit : value (⟨6230707858,5509980288⟩ : Form) t = value (⟨7668370,9437184⟩ : Form) k) :
      value (⟨34187698,30233088⟩ : Form) t = value (⟨169581345202,247669456896⟩ : Form) (t/8192) := by
  change 6230707858+5509980288*t=7668370+9437184*k at hit
  have eqn : (6230707858:ℤ)+5509980288*(t:ℤ)=7668370+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-5608=8192*(7881*(k:ℤ)+(-4601389)*(t:ℤ)+(-5196866)) := by linarith only [eqn]
  change 34187698+30233088*t=169581345202+247669456896*(t/8192)
  omega

private theorem align2_0 (t k : ℕ) (hit : value (⟨492454744210,297538935552⟩ : Form) t = value (⟨8004754,9437184⟩ : Form) k) :
      value (⟨150115762,90699264⟩ : Form) t = value (⟨359681998258,371504185344⟩ : Form) (t/4096) := by
  change 492454744210+297538935552*t=8004754+9437184*k at hit
  have eqn : (492454744210:ℤ)+297538935552*(t:ℤ)=8004754+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-3964=4096*(747*(k:ℤ)+(-23551685)*(t:ℤ)+(-38979607)) := by linarith only [eqn]
  change 150115762+90699264*t=359681998258+371504185344*(t/4096)
  omega

private theorem align2_1 (t k : ℕ) (hit : value (⟨21625767442,16529940864⟩ : Form) t = value (⟨8004754,9437184⟩ : Form) k) :
      value (⟨13184434,10077696⟩ : Form) t = value (⟨51600910258,82556485632⟩ : Form) (t/8192) := by
  change 21625767442+16529940864*t=8004754+9437184*k at hit
  have eqn : (21625767442:ℤ)+16529940864*(t:ℤ)=8004754+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-5119=8192*(2627*(k:ℤ)+(-4601389)*(t:ℤ)+(-6017671)) := by linarith only [eqn]
  change 13184434+10077696*t=51600910258+82556485632*(t/8192)
  omega

private theorem align2_2 (t k : ℕ) (hit : value (⟨15176431954,8264970432⟩ : Form) t = value (⟨8004754,9437184⟩ : Form) k) :
      value (⟨2056114,1119744⟩ : Form) t = value (⟨16286493106,18345885696⟩ : Form) (t/16384) := by
  change 15176431954+8264970432*t=8004754+9437184*k at hit
  have eqn : (15176431954:ℤ)+8264970432*(t:ℤ)=8004754+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-14543=16384*(10819*(k:ℤ)+(-9475148)*(t:ℤ)+(-17389427)) := by linarith only [eqn]
  change 2056114+1119744*t=16286493106+18345885696*(t/16384)
  omega

private theorem align2_3 (t k : ℕ) (hit : value (⟨6230707858,5509980288⟩ : Form) t = value (⟨8004754,9437184⟩ : Form) k) :
      value (⟨34187698,30233088⟩ : Form) t = value (⟨148418183602,247669456896⟩ : Form) (t/8192) := by
  change 6230707858+5509980288*t=8004754+9437184*k at hit
  have eqn : (6230707858:ℤ)+5509980288*(t:ℤ)=8004754+9437184*(k:ℤ) := by exact_mod_cast hit
  have residue : (t:ℤ)-4908=8192*(7881*(k:ℤ)+(-4601389)*(t:ℤ)+(-5196585)) := by linarith only [eqn]
  change 34187698+30233088*t=148418183602+247669456896*(t/8192)
  omega

theorem rebase {f g u : Form} (pair : (f,g)∈pairs) (req : u∈requests) (t j : ℕ)
    (hit : value g t=value u j) : ∃ h∈sources, ∃ k,value f t=value h k := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at pair
  simp only [requests,List.mem_cons,List.not_mem_nil,or_false] at req
  rcases req with rfl|rfl|rfl
  · rcases pair with p|p|p|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨81053859250,371504185344⟩,by decide +kernel,_,align0_0 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨72240031666,82556485632⟩,by decide +kernel,_,align0_1 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨2527078834,18345885696⟩,by decide +kernel,_,align0_2 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨86500819378,247669456896⟩,by decide +kernel,_,align0_3 t j hit⟩
  · rcases pair with p|p|p|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨126947686834,371504185344⟩,by decide +kernel,_,align1_0 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨81471201202,82556485632⟩,by decide +kernel,_,align1_1 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨4578449842,18345885696⟩,by decide +kernel,_,align1_2 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨169581345202,247669456896⟩,by decide +kernel,_,align1_3 t j hit⟩
  · rcases pair with p|p|p|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨359681998258,371504185344⟩,by decide +kernel,_,align2_0 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨51600910258,82556485632⟩,by decide +kernel,_,align2_1 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨16286493106,18345885696⟩,by decide +kernel,_,align2_2 t j hit⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨⟨148418183602,247669456896⟩,by decide +kernel,_,align2_3 t j hit⟩

end CollatzConjecture.Row314UnshieldedThree
